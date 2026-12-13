"""Cross-check the Lean theorems with Python 3.10+ and the standard library."""
from collections import Counter
from heapq import nlargest
from itertools import permutations, product
from math import factorial, prod
from pathlib import Path
import re
from xml.etree import ElementTree as ET

from ranks import blocks, bounds, capacity, leading, weights_at

ROOT = Path(__file__).resolve().parent
P = ("...###.###...########", ".###.###...########..", "###....######...####.")
Q = ("...########...###.###", ".########...###.###..", "####...######....###.")


def cells(rows):
    assert all(len(row) == 21 for row in rows)
    return {(x, y) for y, row in enumerate(rows) for x, c in enumerate(row) if c == "#"}


def check_shape(name, shape):
    source = (ROOT / "Conjectures" / "Polyomino.lean").read_text()
    block = source.split(f"def {name} : List Point := [", 1)[1].split("]", 1)[0]
    points = [(int(x), int(y)) for x, y in re.findall(r"\((\d+),\s*(\d+)\)", block)]
    assert len(points) == len(shape) == 41 and set(points) == shape
    seen = {min(shape)}
    todo = list(seen)
    while todo:
        x, y = todo.pop()
        for p in ((x+1, y), (x-1, y), (x, y+1), (x, y-1)):
            if p in shape and p not in seen:
                seen.add(p)
                todo.append(p)
    assert seen == shape


def normalized(s):
    left, top = (min(a) for a in zip(*s))
    return {(x-left, y-top) for x, y in s}


def overlap(s, dx, dy):
    return len(s & {(x+dx, y+dy) for x, y in s})


def multiply(f, h):
    # Sparse product in Z[x,y] with h in Z[x]. Keep negative coefficients.
    c = Counter()
    for (x, y), v in f.items():
        for i, t in h.items():
            c[x+i, y] += v*t
    return {p: v for p, v in c.items() if v != 0}


def check_polyominoes():
    p, q = cells(P), cells(Q)
    check_shape("P", p)
    check_shape("Q", q)
    drawing = ET.parse(ROOT / "notes" / "41.svg")
    for shape, color, y0 in ((p, "#12665f", 34), (q, "#ae422c", 191)):
        positions = [(int(r.attrib["x"]), int(r.attrib["y"]))
                     for r in drawing.iter("{http://www.w3.org/2000/svg}rect")
                     if r.attrib.get("fill") == color]
        assert len(positions) == 41
        assert set(positions) == {(105+40*x, y0+40*y) for x, y in shape}
    for swap, sx, sy in product((False, True), (-1, 1), (-1, 1)):
        image = {(sx*y, sy*x) if swap else (sx*x, sy*y) for x, y in p}
        assert normalized(image) != normalized(q)
    values = []
    for dx, dy in product(range(-20, 21), range(-2, 3)):
        v = overlap(p, dx, dy)
        assert v == overlap(q, dx, dy)
        values.append(v)
    assert sum(values) == 41**2 and sum(bool(v) for v in values) == 189
    assert not any(41 % d == 0 for d in range(2, 7))
    f = Counter((i, 2) for i in range(13))
    for x, y in ((3, 0), (1, 1)):
        f.update((x+i, y) for i in range(11))
        f.update((x+i, y) for i in range(4, 7))
    assert multiply(f, {0: 1, 3: -1, 7: 1}) == Counter(p)
    assert multiply(f, {0: 1, 4: -1, 7: 1}) == Counter(q)
    print("A402915 | 41 + 41 cells, 8 symmetries excluded, 205 shifts, "
          "189 nonzero overlaps, 1681 pairs per shape, both products verified")


def nonzero_terms(n):
    # Index 0 is the subdiagonal. Discard permutations using a zero entry.
    for cols in permutations(range(n)):
        diagonals = tuple(j-i+1 for i, j in enumerate(cols))
        if min(diagonals) >= 0:
            yield diagonals


def by_recurrence(order):
    b, *row = order
    values = [1]
    for k in range(len(row)):
        values.append(sum(b**i * row[i] * values[k-i] for i in range(k+1)))
    return values[-1]


def candidates(n):
    return (n+1, *range(n, 0, -1)), (n, n+1, *range(n-1, 0, -1))


def second_order(n):
    a, b = candidates(n)
    if n == 3:
        return (2, 4, 3, 1)
    if n == 7:
        return b
    base = a if n >= 8 else b
    return (*base[:-2], 1, 2)


def third_order(n):
    assert n >= 8
    return (*candidates(n)[0][:-3], 2, 3, 1)


def check_comparisons(n, direct, second):
    """Check all 2n-1 bound rows against the permutation sum and the paper."""
    a, b = candidates(n)
    decreasing = [(d, *(x for x in a if x != d)) for d in range(1, n)]
    transfers = []
    for k in range(1, n):
        row = list(b)
        row[k] -= 1
        row[k+1] += 1
        transfers.append(tuple(row))
    rows = [a, *decreasing, *transfers]
    assert len(set(rows)) == 2*n-1
    assert all(by_recurrence(row) == direct(row) for row in rows)
    assert [row for row in rows if direct(row) >= second] == [second_order(n)]
    # The complete comparison table in article/second.tex, in display order.
    expected = {
        3: (91, 90, 116, 90, 106),
        4: (1726, 973, 1417, 1876, 1600, 1833, 1957),
        5: (42665, 13056, 20568, 30483, 41152, 37500, 42211, 44781, 46106),
        6: (1293244, 209304, 349869, 554887, 831369, 1140849, 1093824,
            1220161, 1288231, 1320775, 1336975),
    }
    assert tuple(map(direct, rows)) == expected[n]


def check_ten():
    # Order 8 is unrestricted. At order 9 the proof excludes b < 10.
    stable = ["54321", "54312", "54231", "54213", "53421",
              "54132", "53412", "54123", "53241", "45321"]
    assert ["".join(map(str, row[-5:])) for _, row in leading(10)] == stable
    scores = {
        8: [1911086344, 1907366257, 1900811818, 1893371644, 1890209242,
            1886817205, 1886489155, 1883097118, 1870069888, 1869660190],
        9: [89231521149, 89151521149, 89008521149, 88848521149, 88770921149,
            88705521149, 88690921149, 88625521149, 88324921149, 88299471149],
    }
    for n in (8, 9):
        pool = permutations(range(1, 10))
        rows = pool if n == 8 else ((10, *row) for row in pool)
        top = nlargest(11, ((by_recurrence(row), row) for row in rows))
        assert all(x[0] > y[0] for x, y in zip(top, top[1:]))
        order = stable if n == 9 else stable[:8] + stable[8:][::-1]
        terms = list(nonzero_terms(n))
        for (score, row), suffix, expected in zip(top, order, scores[n]):
            assert row == (*range(n+1, 5, -1), *map(int, suffix))
            assert score == expected == sum(prod(row[j] for j in term) for term in terms)
        print(f"n={n} | {factorial(9)} assignments | "
              f"{'all b' if n == 8 else 'b=10'} | ten unique, 9-10 gap={top[8][0]-top[9][0]}")
    for n in range(9, 81):
        t = n-9
        vals = [by_recurrence((*range(n+1, 5, -1), *map(int, s))) for s in stable]
        assert all(x > y for x, y in zip(vals, vals[1:]))
        assert vals[2]-vals[3] == 2*(n-1)*(n+1)**(n-2)
        assert vals[8]-vals[9] == (2545+3144*t+849*t**2+86*t**3+3*t**4)*(n+1)**(n-5)
    print("A403328 | ten witnesses and exact 3-4 and 9-10 gaps n=9..80")


def check_capacity():
    # Compute the leading weights by convolution, without the closed form.
    # Enumerate all words, with no pruning and neither early exit.
    for length, expected in [(4, 9), (5, 30), (6, 104), (7, 412), (8, 1870)]:
        h = blocks([1]*length)
        boundary = h[length]-h[length-1]
        base = tuple(range(1, length+1))
        count = sum(sum((x-y)*w for x, y, w in zip(base, row, h))+2 <= boundary
                    for row in permutations(base))
        assert count == capacity(length) == expected
        assert bounds(count)[1] == length
        assert bounds(count+1)[1] == length+1
        print(f"A403328 | L={length} certified count={count} among {factorial(length)}")


def check_stable_keys():
    check_capacity()
    # The corresponding Lean lemma key_examples reads each row from the right.
    examples = {
        10: (113448982061953, (4, 5, 3, 2, 1)),
        100: (2749567391938147945443, (5, 4, 6, 1, 2, 3)),
        1000: (1255735964044466225747652921397421602911, (8, 5, 7, 2, 6, 3, 4, 1)),
    }
    # Keep the previous d and key as independent regression vectors.
    previous = {
        10: (6, 18523685661181275161281),
        100: (8, 43627844352452407191493192254975358266475),
        1000: (10, 4568377575774395735221848271201145850065308357919830089571576059),
    }
    for r, params in [(10, (4, 5, 1633, 16321)), (100, (5, 6, 8161, 344345)),
                      (1000, (7, 8, 172173, 6329953))]:
        assert bounds(r) == params
        _, length, d, old = params
        ranked = list(leading(r))
        assert ranked[-1] == examples[r]
        assert len(ranked) == len(set(row for _, row in ranked)) == r
        assert all(x[0] < y[0] for x, y in zip(ranked, ranked[1:]))
        base = tuple(range(length, 0, -1))
        weights = weights_at(length, d)
        def key(row):
            return sum((x-y)*w for x, y, w in zip(base, row, weights))
        assert all(score == key(row) and sorted(row, reverse=True) == list(base)
                   for score, row in ranked)
        assert ranked == sorted((key(row), row) for row in permutations(base))[:r]
        old_length, old_key = previous[r]
        old_weights = weights_at(old_length, old)[-length:]
        assert old_key == sum((x-y)*w for x, y, w in zip(base, ranked[-1][1], old_weights))
        assert 2*(d-1) <= old-1
        # Check the heap result against the true leading-block recurrence
        # on smaller, concrete matrices without relying on the heap update.
        n = 2*length+1
        factor = (n+1)**(n-length)
        short = weights_at(length, n+1)
        full = by_recurrence(candidates(n)[0])
        for _, row in ranked:
            delta = sum((x-y)*w for x, y, w in zip(base, row, short))
            assert full-by_recurrence((*range(n+1, length, -1), *row)) == factor*delta
        print(f"A403328 | r={r} L={length} cutoff d={d} (previous {old})")


def check_permanents():
    for n in range(2, 8):
        terms = list(nonzero_terms(n))
        def direct(order):
            return sum(prod(order[j] for j in term) for term in terms)
        a, b = candidates(n)
        scores = Counter()
        for order in permutations(range(1, n+2)):
            scores[direct(order)] += 1
        winner = max(scores)
        second = max(p for p in scores if p < winner)
        assert scores[second] == (4 if n == 2 else 1)
        if n == 2:
            assert second == 7
        else:
            assert direct(second_order(n)) == second
            if n <= 6:
                check_comparisons(n, direct, second)
        assert scores[winner] == (2 if n == 2 else 1)
        assert (direct(a), direct(b)) == (by_recurrence(a), by_recurrence(b))
        assert winner == max(direct(a), direct(b))
        assert (direct(a) == winner) == (n == 7)
        assert (direct(b) == winner) == (n <= 6)
        print(f"n={n} | {factorial(n+1):>5} assignments | "
              f"A={direct(a)} B={direct(b)} max={winner} second={second} multiplicity={scores[second]}")
    check_ten()
    check_stable_keys()
    for n in range(7, 20):
        a, b = candidates(n)
        assert by_recurrence(a) > by_recurrence(b)
        if n >= 8:
            first = by_recurrence(a)
            second = by_recurrence(second_order(n))
            third = by_recurrence(third_order(n))
            assert first - second == (n-1)*(n+1)**(n-2)
            assert second - third == (2*n*n-2*n-1)*(n+1)**(n-3)
            assert first - third == (3*n*n-2*n-2)*(n+1)**(n-3)
            assert first > second > third > by_recurrence(b)
    print("A403328 | maximum comparison n=7..19 and both exact gaps n=8..19 passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O so that all assertions are enabled.")
    check_polyominoes()
    check_permanents()
