"""Optional HiGHS search with separation of forbidden partitions."""

import os
import time
import warnings
from itertools import combinations
from math import comb

from emc_exact import b1, evaluate, family_from_json, matching_oracle, predecessors, star_size


def partition_maxima(k, r, outside):
    """Small sets of upper edges forcing a partition by shiftedness."""
    # Partition outside by position modulo k-1. Its last block dominates
    # every other block, so H excludes that single upper variable.
    last = outside[k - 2 :: k - 1]
    yield (last,)
    # Split each column of k-1 points between two chains of lengths
    # u and v. Giving one column's largest u points to the first chain
    # leaves two incomparable maxima. At least one must be absent.
    for u in range(1, k - 1):
        v = k - 1 - u
        for column in range(r):
            first = list(outside[u - 1 :: k - 1])
            second = list(last)
            first[column] = last[column]
            second[column] = outside[column * (k - 1) + v - 1]
            yield tuple(first), tuple(second)


def search(k, r, time_limit):
    for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
        os.environ[var] = "1"
    try:
        import numpy as np
        from scipy.optimize import Bounds, LinearConstraint, milp
        from scipy.sparse import coo_matrix
    except ImportError as exc:
        raise ValueError(
            "ILP requires scipy.optimize.milp (SciPy >= 1.9). The other modes work without SciPy."
        ) from exc

    q = k * r - 1
    if comb(q, r) * r > 200000:
        raise ValueError("ILP model too large for this small-instance search")
    upper = list(combinations(range(q), r))
    lower = list(combinations(range(q), r - 1))
    index = {x: i for i, x in enumerate(upper)}
    n = len(upper)
    m = len(lower)
    rows, cols, values, bounds = [], [], [], []

    def add(terms, bound):
        for i, v in terms:
            rows.append(len(bounds))
            cols.append(i)
            values.append(v)
        bounds.append(bound)

    for x, i in index.items():
        for p in predecessors(x):
            add([(i, 1), (index[p], -1)], 0)
    # B1 is shifted: lowering y preserves insertion, and a partition
    # outside the lowered y would shift back into the original complement.
    low_index = {y: j for j, y in enumerate(lower, n)}
    for j, y in enumerate(lower, n):
        for p in predecessors(y):
            add([(j, 1), (low_index[p], -1)], 0)
        outside = tuple(v for v in range(q) if v not in y)
        # One insertion implies all the rest by left shifts.
        add([(j, 1), (index[tuple(sorted(y + (outside[-1],)))], -1)], 0)
        for maxima in partition_maxima(k, r, outside):
            add([(j, 1)] + [(index[x], 1) for x in maxima], len(maxima))

    objective = [-star_size(q, k, r - 1)] * n + [-comb(q - k + 1, r)] * m
    denominator = comb(q, r) * star_size(q, k, r - 1)
    initial = len(bounds)
    deadline = time.monotonic() + time_limit
    best = None
    status = "time limit"
    iterations = 0
    last_result = None
    while time.monotonic() < deadline:
        matrix = coo_matrix((values, (rows, cols)), shape=(len(bounds), n + m)).tocsc()
        options = dict(threads=1, mip_rel_gap=0, time_limit=max(0.001, deadline - time.monotonic()))
        with warnings.catch_warnings():
            # SciPy forwards the HiGHS thread cap even when not in its own schema.
            warnings.filterwarnings("ignore", message="Unrecognized options detected.*threads")
            result = milp(
                objective,
                integrality=np.ones(n + m),
                bounds=Bounds(0, 1),
                constraints=LinearConstraint(matrix, -np.inf, bounds),
                options=options,
            )
        last_result = result
        iterations += 1
        if result.x is None:
            status = result.message
            break
        if not np.all(np.abs(result.x - np.rint(result.x)) < 1e-5):
            raise ValueError("HiGHS returned a nonintegral incumbent")
        g = family_from_json(k, r, [list(x) for x, v in zip(upper, result.x) if v > 0.5])
        h = b1(k, r, g)
        exact = evaluate(k, r, len(g), len(h))
        if best is None or exact["value"] > best["value"]:
            best = dict(exact, family=sorted(g))
        if exact["violation"]:
            status = "exact violation"
            break
        if not result.success:
            status = result.message
            break

        # A selected y with a partition P in G violates y + sum_{x in P} x <= k-1.
        # Add just these rows, avoiding a factorial-size partition matrix.
        before = len(bounds)
        partition = matching_oracle(g, r)
        for j, y in enumerate(lower, n):
            if result.x[j] > 0.5 and y not in h:
                witness = partition(tuple(v for v in range(q) if v not in y))
                if witness is None:
                    raise ValueError("HiGHS incumbent violates insertion")
                # A present maximal block forces all smaller blocks of P.
                maximal = [
                    x for x in witness if not any(all(a < b for a, b in zip(x, z)) for z in witness)
                ]
                add([(j, 1)] + [(index[x], 1) for x in maximal], len(maximal))
        partition.cache_clear()
        if before == len(bounds):
            status = "optimal (HiGHS)"
            break

    return dict(
        mode="ilp",
        k=k,
        r=r,
        status=status,
        iterations=iterations,
        cuts=len(bounds) - initial,
        denominator=denominator,
        solver_status=None if last_result is None else int(last_result.status),
        solver_objective=None if last_result is None or last_result.fun is None else float(-last_result.fun),
        dual_bound=None if last_result is None or getattr(last_result, "mip_dual_bound", None) is None else float(-last_result.mip_dual_bound),
        mip_gap=None if last_result is None or getattr(last_result, "mip_gap", None) is None else float(last_result.mip_gap),
        best=best,
    )
