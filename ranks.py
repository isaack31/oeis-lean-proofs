"""Compute the eventual first r suffixes for OEIS A403328 using exact integers.

The Lean proofs certify the key, cutoff, order and completeness of the
mathematical reduction. This independent Python enumerator uses a min-heap.
Run python3 ranks.py 100 --limit 10 to print just the first ten rows.
"""
import argparse
from heapq import heappop, heappush


def blocks(weights):
    """Recurrence coefficients and their self-convolution, starting at 0."""
    q = [1]
    for j in range(len(weights)):
        q.append(sum(weights[i]*q[j-i] for i in range(j+1)))
    return [sum(q[i]*q[j-i] for i in range(j+1)) for j in range(len(q))]


def bounds(r):
    """Return m, L, certified lower bound on d=n+1, previous draft bound."""
    if r < 1:
        raise ValueError("the number of ranks must be positive")
    m, count = 2, 2
    while count < r:
        m += 1
        count *= m
    old = m + (2*m-1).bit_length()
    length = max(m, 4)
    while (length+4)*2**(length-3) <= (m-1)*(m+1)*2**(m-2):
        length += 1
    major = blocks(range(2, length+2))
    budget = (length-1)*sum(major[:length])
    cutoff = max(2*length+10, 2*budget+1, budget+major[length]+major[length-1]+1)
    return m, length, cutoff, old**2 * 4**old


def weights_at(length, d):
    """Integer weights of the suffix in the normal left-to-right order."""
    h = blocks([d**i * (d-i-1) for i in range(length-1)])
    return tuple(d**i * h[length-1-i] for i in range(length))


def leading(r):
    """Yield the r smallest keys and suffixes, in order, at the proved cutoff.

    Every permutation can be reached from the descending row by adjacent
    swaps of descending pairs. Each move increases the loss strictly, so
    the least unvisited loss must belong to the current frontier. A suffix
    has a path-independent key and may be marked on its first insertion.
    """
    _, length, cutoff, _ = bounds(r)
    weights = weights_at(length, cutoff)
    if any(x <= y for x, y in zip(weights, weights[1:])):
        raise ArithmeticError("expected strictly decreasing weights")
    start = tuple(range(length, 0, -1))
    seen = {start}
    heap = [(0, start)]
    for _ in range(r):
        key, row = heappop(heap)
        yield key, row
        for i, (x, y) in enumerate(zip(row, row[1:])):
            if x <= y:
                continue
            other = row[:i] + (y, x) + row[i+2:]
            if other not in seen:
                seen.add(other)
                delta = (x-y)*(weights[i]-weights[i+1])
                heappush(heap, (key+delta, other))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("r", type=int, help="length of the stable ranking")
    parser.add_argument("--limit", type=int, help="print only the first LIMIT rows")
    args = parser.parse_args()
    if args.r < 1 or (args.limit is not None and args.limit < 1):
        parser.error("r and --limit must be positive")
    m, length, d, old = bounds(args.r)
    print(f"r={args.r}  m={m}  L={length}  sufficient n>={d-1}  previous n>={old-1}")
    if args.r <= 10:
        print("The separate sharp ten-rank theorem already gives this order from n=9.")
    print(f"Subdiagonal n+1. Prepend the descending entries from n through {length+1}.")
    for i, (_, suffix) in enumerate(leading(args.r), 1):
        print(f"{i:>5}  " + " ".join(map(str, suffix)))
        if args.limit is not None and i >= args.limit:
            break


if __name__ == "__main__":
    main()
