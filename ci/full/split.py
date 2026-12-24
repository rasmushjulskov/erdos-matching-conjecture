"""Divide a module graph into jobs that each fit on one GitHub runner.

  core-1, core-2, ...   the modules that several other parts share, one job after the other
  part-001, ...         independent parts, all in parallel, each over the core only
  join                  the last joins and the theorem

A part is a set of whole subtrees. Each subtree has one top module, and nothing
outside the subtree imports anything else in it. Costs only balance the work.
"""
from __future__ import annotations

import collections


def order(deps):
    """Imports first. Refuses a cycle."""
    result, state = [], {}
    for start in sorted(deps):
        stack = [(start, iter(deps[start]))]
        if start in state:
            continue
        state[start] = 1
        while stack:
            name, rest = stack[-1]
            for d in rest:
                if d not in deps:
                    raise ValueError(f"{name} imports the missing module {d}")
                if state.get(d) == 1:
                    raise ValueError(f"import cycle at {d}")
                if d not in state:
                    state[d] = 1
                    stack.append((d, iter(deps[d])))
                    break
            else:
                state[name] = 2
                result.append(name)
                stack.pop()
    return result


def split(deps, cost, root, *, core_budget, part_budget):
    """Return {module: job}. Budgets are in the unit of `cost`."""
    seq = order(deps)
    users = collections.defaultdict(set)
    for n in seq:
        for d in deps[n]:
            users[d].add(n)
    if [n for n in seq if not users[n]] != [root]:
        raise ValueError("the root must be the only module without a user")
    # Clusters from the top: a module joins its users if all of them are in one cluster and there is room.
    top, weight = {}, collections.Counter()
    for n in reversed(seq):
        owners = {top[u] for u in users[n]}
        if len(owners) == 1 and weight[next(iter(owners))] + cost[n] <= part_budget:
            top[n] = next(iter(owners))
        else:
            top[n] = n
        weight[top[n]] += cost[n]
    above = collections.defaultdict(set)
    for n in seq:
        for d in deps[n]:
            if top[d] != top[n]:
                above[top[d]].add(top[n])
    # Everything shared by two clusters, and everything below it, belongs to the core.
    core, todo = set(), [n for n in seq if top[n] == n and len(above[n]) > 1]
    while todo:
        n = todo.pop()
        if n not in core:
            core.add(n)
            todo += deps[n]
    # The rest is a forest over the core. Take the largest whole subtrees that fit.
    rest = [n for n in seq if n not in core]
    trees, inside = {}, {}
    for n in rest:
        below = {n}
        for d in deps[n]:
            if d not in core and d not in below:
                below |= inside[d]
        inside[n] = below
        trees[n] = sum(cost[x] for x in below)
    whole, taken = [], set()
    for n in reversed(rest):
        outside = any(u not in inside[n] for x in inside[n] - {n} for u in users[x])
        if n != root and n not in taken and trees[n] <= part_budget and not outside and not inside[n] & taken:
            whole.append(n)
            taken |= inside[n]
    bins = []
    for n in sorted(whole, key=lambda n: (-trees[n], n)):
        # Largest first into the first bin with room.
        for b in bins:
            if b[0] + trees[n] <= part_budget:
                b[0] += trees[n]
                b[1].append(n)
                break
        else:
            bins.append([trees[n], [n]])
    job = {}
    for k, (_, tops) in enumerate(bins, 1):
        for n in tops:
            job.update(dict.fromkeys(inside[n], f"part-{k:03}"))
    stage, used = 1, 0
    for n in seq:
        if n in core:
            if used and used + cost[n] > core_budget:
                stage, used = stage + 1, 0
            used += cost[n]
            job[n] = f"core-{stage}"
        elif n not in job:
            job[n] = "join"
    return seq, job
