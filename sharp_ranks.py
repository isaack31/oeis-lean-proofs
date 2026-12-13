"""Exact top 100 and top 1,000 for A403328 and a paired timing experiment.

Run python3 sharp_ranks.py 100 90 --limit 3 or python3 sharp_ranks.py --bench.
A row is represented by its suffix in ordinary reading order. All methods
return pairs (permanent, suffix), in the same order, with all digits exact.
"""
import argparse
from decimal import Decimal
from heapq import nlargest
from itertools import permutations
from platform import machine, python_version
from statistics import median
from time import perf_counter_ns

from ranks import by_swaps, leading, weights_at

# r -> (length of the suffix, first order with the final ordering)
STABLE = {100: (6, 90), 1000: (8, 611)}


def maximum(n):
    """Permanent of the descending row via its two-term recurrence."""
    if n < 2:
        return 1
    d = n+1
    a, b = n, 2*n*n-1
    for _ in range(3, n+1):
        a, b = b, (3*d-1)*b - 2*d*d*a
    return b


def dot(row, weights):
    return sum(x*w for x, w in zip(row, weights))


def scores(n, k, ranked):
    base = maximum(n)
    factor = (n+1)**(n-k)
    first = ranked[0][0]
    return [(base-(first-score)*factor, row) for score, row in ranked]


def exhaustive(n, r):
    """Baseline with the same prefix reduction, sorting only the best r."""
    k, start = STABLE[r]
    if n < start:
        raise ValueError(f"requires n >= {start}")
    w = weights_at(k, n+1)
    pool = permutations(range(1, k+1))
    ranked = nlargest(r, ((dot(row, w), row) for row in pool))
    return scores(n, k, ranked)


def search(n, r):
    """Search the suffix space afresh with the adjacent-swap heap at this n."""
    k, start = STABLE[r]
    if n < start:
        raise ValueError(f"requires n >= {start}")
    base = maximum(n)
    factor = (n+1)**(n-k)
    return [(base-loss*factor, row) for loss, row in by_swaps(r, weights_at(k, n+1))]


def prepare(r):
    """One-time extraction of the fixed ordering, independent of n."""
    return tuple(suffix for _, suffix in leading(r))


def reuse(n, rows):
    """Use a prepared order but recompute every permanent for this n."""
    k, start = STABLE[len(rows)]
    if n < start:
        raise ValueError(f"requires n >= {start}")
    w = weights_at(k, n+1)
    return scores(n, k, [(dot(row, w), row) for row in rows])


def first_fit(n, rows, accepts):
    """Return rank, permanent, suffix, or None if the shortlist is inconclusive."""
    k, start = STABLE[len(rows)]
    if n < start:
        raise ValueError(f"requires n >= {start}")
    for rank, row in enumerate(rows, 1):
        if accepts(row):
            w = weights_at(k, n+1)
            loss = dot(rows[0], w)-dot(row, w)
            return rank, maximum(n)-loss*(n+1)**(n-k), row
    return None


def search_fit(n, r, accepts):
    """Same query using the heap, stopping as soon as the predicate holds."""
    k, start = STABLE[r]
    if n < start:
        raise ValueError(f"requires n >= {start}")
    for rank, (loss, row) in enumerate(by_swaps(r, weights_at(k, n+1)), 1):
        if accepts(row):
            return rank, maximum(n)-loss*(n+1)**(n-k), row
    return None


def paired(tasks, repeats):
    times = {key: [] for key, _, _ in tasks}
    for trial in range(repeats):
        for name, run, expected in (tasks if trial % 2 == 0 else reversed(tasks)):
            start = perf_counter_ns()
            result = run()
            elapsed = perf_counter_ns() - start
            if result != expected:
                raise ArithmeticError(f"mismatch for {name} in trial {trial+1}")
            times[name].append(elapsed/1e6)
    return [f"{median(x):.3f}" for x in times.values()]


def batch(use_cache):
    """20 sizes with rotating requirements on the last two entries."""
    rows = prepare(1000) if use_cache else None
    results = []
    for i in range(20):
        def accepts(row):
            return row[-1] >= 7 and row[-2] >= 1+i % 3

        n = 611+i
        results.append(first_fit(n, rows, accepts) if use_cache else search_fit(n, 1000, accepts))
    return results


def batch_reference():
    """Compute each reference result by a separate exhaustive suffix scan."""
    return [next((j, v, p) for j, (v, p) in enumerate(exhaustive(611+i, 1000), 1)
                 if p[-1] >= 7 and p[-2] >= 1+i % 3) for i in range(20)]


def benchmark(repeats=11):
    print(f"CPython {python_version()} {machine()} | median of {repeats} paired runs, ms")
    print("r n exhaustive search prepare reuse prepare+reuse same")
    for r, (_, n) in STABLE.items():
        rows = prepare(r)
        expected = exhaustive(n, r)
        tasks = [("exhaustive", lambda: exhaustive(n, r), expected),
                 ("search", lambda: search(n, r), expected),
                 ("prepare", lambda: prepare(r), rows),
                 ("reuse", lambda: reuse(n, rows), expected),
                 ("cold", lambda: reuse(n, prepare(r)), expected)]
        print(r, n, *paired(tasks, repeats), "yes")
    print("r n corner_min rank suffix search_fit first_fit prepare+first_fit same")
    for r, (k, n) in STABLE.items():
        rows = prepare(r)

        def accepts(row):
            return row[-1] >= k-1

        expected = next((i, v, p) for i, (v, p) in enumerate(exhaustive(n, r), 1) if accepts(p))
        tasks = [("search", lambda: search_fit(n, r, accepts), expected),
                 ("reuse", lambda: first_fit(n, rows, accepts), expected),
                 ("cold", lambda: first_fit(n, prepare(r), accepts), expected)]
        print(r, n, k-1, expected[0], "".join(map(str, expected[2])), *paired(tasks, repeats), "yes")

    reference = batch_reference()
    tasks = [("search", lambda: batch(False), reference),
             ("prepared", lambda: batch(True), reference)]
    print("20 queries, n=611..630, search vs one preparation + 20 queries, same")
    print(*paired(tasks, repeats), "yes")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("r", type=int, choices=STABLE, nargs="?")
    parser.add_argument("n", type=int, nargs="?")
    parser.add_argument("--limit", type=int)
    parser.add_argument("--corner-min", type=int, default=1,
                        help="require at least this many options in the top-right cell")
    parser.add_argument("--bench", action="store_true")
    args = parser.parse_args()
    if args.bench:
        benchmark()
        return
    if args.r is None or args.n is None:
        parser.error("specify r and n, or --bench")
    k, start = STABLE[args.r]
    if args.n < start or (args.limit is not None and args.limit < 1):
        parser.error(f"requires n >= {start} and a positive display limit")
    print(f"Subdiagonal {args.n+1}, prefix {args.n} down to {k+1}")
    rows = prepare(args.r)

    def accepts(row):
        return row[-1] >= args.corner_min

    if args.limit == 1:
        hit = first_fit(args.n, rows, accepts)
        candidates = [] if hit is None else [hit]
    else:
        candidates = [(i, v, row) for i, (v, row) in enumerate(reuse(args.n, rows), 1)
                      if accepts(row)]
    if not candidates:
        print(f"No match within the first {args.r}. The constrained optimum is undetermined.")
    for i, value, row in candidates[:args.limit]:
        print(i, "".join(map(str, row)), Decimal(value))


if __name__ == "__main__":
    main()
