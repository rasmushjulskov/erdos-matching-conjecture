#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <random>
#include <unordered_map>
#include <vector>

using Mask = uint64_t;
using Family = std::vector<unsigned char>;
using Score = int64_t;
using namespace std;

[[noreturn]] void fail(const char *msg) {
    fprintf(stderr, "ls_search: %s\n", msg);
    exit(2);
}

Mask bit(int i) { return Mask(1) << i; }

void layer(vector<Mask>& out, int q, int left, int first = 0, Mask x = 0) {
    if (!left) {
        if (out.size() >= 100000) fail("layer exceeds 100000 sets");
        out.push_back(x);
        return;
    }
    for (int i = first; i <= q - left; ++i)
        layer(out, q, left - 1, i + 1, x | bit(i));
}

struct Candidate {
    Family g;
    Score score = -1;
    int h = 0;
};

struct Search {
    int k, r, q;
    Mask full;
    vector<Mask> sets, low;
    unordered_map<Mask, int> index;
    vector<vector<int>> pred, succ, ending;
    vector<int> completion;
    Family g, star;
    Score weight_g, weight_h, denominator;
    unordered_map<Mask, bool> memo;
    long long count = 0, violations = 0;
    Candidate best;
    vector<Candidate> tight, top;
    FILE *dump;

    Search(int k, int r, FILE *dump) : k(k), r(r), q(k*r-1), full(bit(q)-1), dump(dump) {
        layer(sets, q, r);
        layer(low, q, r-1);
        int n = int(sets.size());
        pred.resize(n);
        succ.resize(n);
        ending.resize(q);
        g.resize(n);
        Mask centers = bit(k-1)-1;
        for (int i = 0; i < n; ++i) {
            Mask x = sets[i];
            index[x] = i;
            star.push_back((x & centers) != 0);
            ending[63 - __builtin_clzll(x)].push_back(i);
            // Lexicographic order is a linear extension of the shift order.
            for (int j = 1; j < q; ++j)
                if ((x & bit(j)) && !(x & bit(j-1))) {
                    int p = index.at(x ^ bit(j) ^ bit(j-1));
                    pred[i].push_back(p);
                    succ[p].push_back(i);
                }
        }
        // V = (|G| * |H_star| + |H| * (n - |G_star|)) / (n * |H_star|).
        weight_g = 0;
        weight_h = count_if(star.begin(), star.end(), [](int v){ return !v; });
        for (Mask y : low) {
            weight_g += (y & centers) != 0;
            // Shiftedness makes the largest possible insertion sufficient.
            completion.push_back(index.at(y | bit(63 - __builtin_clzll(full ^ y))));
        }
        denominator = weight_g * n;
    }

    // |Q minus Y| = (k-1)r. Every matching of the forbidden size must
    // cover the largest remaining point. Reuse subproblems only within G.
    bool partition(Mask rem) {
        if (__builtin_popcountll(rem) == r) return g[index.at(rem)];
        auto found = memo.find(rem);
        if (found != memo.end()) return found->second;
        bool found_partition = false;
        for (int i : ending[63 - __builtin_clzll(rem)]) {
            if (g[i] && !(sets[i] & ~rem) && partition(rem ^ sets[i])) {
                found_partition = true;
                break;
            }
        }
        if (memo.size() < 262144) memo.emplace(rem, found_partition);
        return found_partition;
    }

    bool boundary(int i) const {
        const auto& neighbors = g[i] ? succ[i] : pred[i];
        for (int j : neighbors) if (g[j] == g[i]) return false;
        return true;
    }

    Score visit(int size, bool exhaustive) {
        memo.clear();
        int h = 0;
        if (dump) {
            for (int v : g) fputc('0'+v, dump);
            fputc(' ', dump);
        }
        for (size_t j = 0; j < low.size(); ++j) {
            bool member = g[completion[j]] && !partition(full ^ low[j]);
            h += member;
            if (dump) fputc('0'+member, dump);
        }
        if (dump) fputc('\n', dump);
        Score s = size * weight_g + h * weight_h;
        ++count;
        violations += s > denominator;
        if (s > best.score) best = {g, s, h};
        if (s == denominator && (exhaustive || none_of(tight.begin(), tight.end(),
                [&](const Candidate& c){ return c.g == g; })))
            tight.push_back({g, s, h});
        size_t limit = exhaustive ? 1 : 5;
        if (size != int(g.size()) && g != star && (top.size() < limit || s > top.back().score)) {
            auto pos = top.begin();
            for (; pos != top.end() && pos->score >= s; ++pos)
                if (pos->g == g) return s;
            top.insert(pos, {g, s, h});
            if (top.size() > limit) top.pop_back();
        }
        return s;
    }

    // Each ideal has exactly one path, adding its members in increasing order.
    void exhaust() {
        vector<int> path;
        visit(0, true);
        int i = 0;
        while (true) {
            while (i < int(g.size()) && !boundary(i)) ++i;
            if (i < int(g.size())) {
                g[i] = 1;
                path.push_back(i++);
                visit(int(path.size()), true);
            } else {
                if (path.empty()) break;
                i = path.back();
                path.pop_back();
                g[i++] = 0;
            }
        }
    }

    void hill(int steps, unsigned seed) {
        mt19937 rng(seed);
        // Avoid implementation-specific distribution mappings on libc++ vs libstdc++.
        auto uniform = [&]() { return rng() / 4294967296.0; };
        vector<int> moves;
        int size = 0;
        Score score = 0;
        for (int step = 0; step < steps; ++step) {
            int phase = step % 1000;
            if (!phase) {
                if ((step/1000)%2) g = star;
                else fill(g.begin(), g.end(), 1);
                size = accumulate(g.begin(), g.end(), 0);
                score = visit(size, false);
                continue;
            }
            moves.clear();
            for (int i = 0; i < int(g.size()); ++i)
                if (boundary(i)) moves.push_back(i);
            int i = moves[size_t(uniform() * moves.size())];
            g[i] ^= 1;
            int next = size + (g[i] ? 1 : -1);
            Score trial = visit(next, false);
            double temperature = weight_g * 3.0 * exp(-4.0 * phase / 1000);
            if (trial >= score || uniform() < exp((trial-score)/temperature)) {
                size = next;
                score = trial;
            } else g[i] ^= 1;
        }
    }

    void print(const Candidate& c) const {
        if (c.score < 0) { printf("null"); return; }
        Score d = gcd(c.score, denominator);
        printf("{\"value\":\"%lld/%lld\",\"h_size\":%d,\"family\":[",
               (long long)(c.score/d), (long long)(denominator/d), c.h);
        bool first = true;
        for (size_t i = 0; i < sets.size(); ++i) if (c.g[i]) {
            printf("%s[", first ? "" : ",");
            first = false;
            Mask x = sets[i];
            while (x) {
                printf("%d", __builtin_ctzll(x));
                x &= x-1;
                if (x) putchar(',');
            }
            putchar(']');
        }
        printf("]}");
    }

    void report(const char *mode) const {
        printf("{\"mode\":\"%s\",\"k\":%d,\"r\":%d,\"count\":%lld,\"violations\":%lld,\"best\":",
               mode, k, r, count, violations);
        print(best);
        printf(",\"tight\":[");
        for (size_t i = 0; i < tight.size(); ++i) {
            if (i) putchar(',');
            print(tight[i]);
        }
        printf("],\"best_non_endpoint\":");
        if (top.empty()) printf("null"); else print(top.front());
        if (!strcmp(mode, "hill")) {
            printf(",\"top\":[");
            for (size_t i = 0; i < top.size(); ++i) {
                if (i) putchar(',');
                print(top[i]);
            }
            putchar(']');
        }
        puts("}");
    }
};

int number(const char *arg) {
    char *end;
    long n = strtol(arg, &end, 10);
    if (!*arg || *end || n < 0 || n > 2147483647) fail("expected a nonnegative 32-bit integer");
    return int(n);
}

int main(int argc, char **argv) {
    int k = 0, r = 0, steps = 10000, seed = 0;
    const char *mode = "", *path = nullptr;
    for (int i = 1; i < argc; i += 2) {
        if (i+1 == argc) fail("missing argument");
        const char *key = argv[i], *v = argv[i+1];
        if (!strcmp(key, "--k")) k = number(v);
        else if (!strcmp(key, "--r")) r = number(v);
        else if (!strcmp(key, "--mode")) mode = v;
        else if (!strcmp(key, "--steps")) steps = number(v);
        else if (!strcmp(key, "--seed")) seed = number(v);
        else if (!strcmp(key, "--dump")) path = v;
        else fail("unknown option");
    }
    if (k < 2 || r < 2 || 1LL*k*r > 64 || !steps) fail("need k,r >= 2, kr <= 64, steps >= 1");
    FILE *dump = path ? fopen(path, "w") : nullptr;
    if (path && !dump) fail("cannot open dump");
    Search search(k, r, dump);
    if (!strcmp(mode, "exhaust")) search.exhaust();
    else if (!strcmp(mode, "hill")) search.hill(steps, seed);
    else fail("expected exhaust or hill");
    if (dump && fclose(dump)) fail("dump write failed");
    search.report(mode);
}
