"""Cross-check the Lean theorems with Python 3.10+ and the standard library."""
from collections import Counter
from itertools import permutations, product
from math import factorial, prod
from pathlib import Path
import re
from xml.etree import ElementTree as ET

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
    # Check the transition at 8 against all 9! assignments by recurrence.
    n = 8
    top = candidates(n)[0], second_order(n), third_order(n)
    first, second, third = map(by_recurrence, top)
    assert (first, second, third) == (1911086344, 1907366257, 1900811818)
    assert all(by_recurrence(order) < third
               for order in permutations(range(1, n+2)) if order not in top)
    # Check the three leading values independently from the matrix definition.
    terms = list(nonzero_terms(n))
    for order, expected in zip(top, (first, second, third)):
        assert sum(prod(order[j] for j in term) for term in terms) == expected
    print(f"n=8 | {factorial(9)} assignments | max={first} second={second} "
          f"third={third} separation={second-third} all three unique")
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
