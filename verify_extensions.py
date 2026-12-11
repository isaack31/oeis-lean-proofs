"""Cross-check the explicit Lean witnesses without their radix or growth proofs."""
from collections import Counter
from itertools import product
from pathlib import Path
import re

from verify import by_recurrence, candidates

ROOT = Path(__file__).parent / "Conjectures"


def read(module):
    source = (ROOT / f"{module}.lean").read_text()
    pairs = {}
    for side, n, data in re.findall(r"def ([pq])(\d+) : Cells := \[([^\]]+)\]", source):
        points = re.findall(r"\((-?\d+),\s*(-?\d+)\)", data)
        cells = {(int(x), int(y)) for x, y in points}
        assert len(cells) == len(points) == int(n)
        pairs.setdefault(int(n), {})[side] = cells
    return {n: (v["p"], v["q"]) for n, v in pairs.items()}


def connected(s):
    todo = [min(s)]
    seen = set(todo)
    for x, y in todo:
        for p in ((x+1, y), (x-1, y), (x, y+1), (x, y-1)):
            if p in s and p not in seen:
                todo.append(p)
                seen.add(p)
    return seen == s


def normalize(s):
    left, low = map(min, zip(*s))
    return frozenset((x-left, y-low) for x, y in s)


def images(s):
    for swap, a, b in product((False, True), (1, -1), (1, -1)):
        yield normalize({(a*y, b*x) if swap else (a*x, b*y) for x, y in s})


def cov(s):
    return Counter((x-u, y-v) for x, y in s for u, v in s)


def check(n, p, q, *, strong):
    assert len(p) == len(q) == n and connected(p) and connected(q)
    assert cov(p) == cov(q)
    assert normalize(p) != normalize(q)
    assert normalize({(-x, -y) for x, y in p}) != normalize(q)
    if strong:
        assert normalize(q) not in images(p)


BANDS = [{(x, 0) for x in range(14) if x < a or x >= 7+a} for a in (3, 4)]


def extend(pair, e):
    return tuple(band | {(x+e, y+1) for x, y in s} for band, s in zip(BANDS, pair))


def multiply_2d(f, g):
    result = Counter()
    for (x, y), c in f.items():
        for (u, v), d in g.items():
            result[x+u, y+v] += c*d
    return {p: c for p, c in result.items() if c}


def families():
    small, seeds = read("Small"), read("Seeds")
    assert set(small) == set(range(20, 41)) - {23, 29, 31}
    assert set(seeds) == {34, 35, 36, 44, 45, 46, 47}
    for n, pair in small.items():
        check(n, *pair, strong=True)
    # Directly expand the two short products from the 22-cell drawing.
    f = {(4, 0): 1, (5, 0): 1}
    f.update({(3-y+i, y): 1 for y in range(1, 4) for i in range(3)})
    h = {(4, 0): 1, (0, 1): 1, (1, 1): -1, (0, 2): 1}
    g = {(4-x, 2-y): c for (x, y), c in h.items()}
    for shape, factor in zip(small[22], (h, g)):
        assert multiply_2d(f, factor) == Counter(shape)
    for n in (22, 26, 34, 37, 38):
        assert not any(n % d == 0 and n//d >= 3 for d in range(3, n))
    print("A402915 | 18 small pairs checked against all eight symmetries")
    initial = {}
    for n, pair in sorted(seeds.items()):
        check(n, *pair, strong=False)
        for s, band in zip(pair, BANDS):
            assert {(x, y) for x, y in s if y == 0} == band
        if n < 41:
            pair = extend(pair, 2)
            n += 7
        initial[n] = pair
    tested = 0
    for start, seed in sorted(initial.items()):
        for k in range(4):
            shapes = set()
            for code in product(range(-2, 3), repeat=k):
                pair = seed
                for e in code:
                    pair = extend(pair, e)
                check(start+7*k, *pair, strong=True)
                for shape in pair:
                    canonical = min(tuple(sorted(q)) for q in images(shape))
                    assert canonical not in shapes
                    shapes.add(canonical)
                tested += 1
            assert len(shapes) == 2*5**k
    assert tested == 1092
    for n in range(41, 151):
        k, r = divmod(n-41, 7)
        pair = initial[41+r]
        for _ in range(k):
            pair = extend(pair, 2)
        check(n, *pair, strong=True)
    print(f"A402915 | {tested} pairs, 2184 distinct free shapes, all 8 symmetries excluded "
          "for the designated pair at each area 41..150")


def polynomial(k):
    n = k+9
    return sum((n-i)**2 * ((n+1)**i-n**i) * (2*n)**(5-i)
               for i in range(1, 6)) - 32*n**6


def bonus_certificate():
    # The leading terms cancel. Seven values determine this polynomial of degree ≤ 6.
    coeff = [505654, 1563330, 801169, 176369, 19738, 1110, 25]
    for k in range(7):
        assert polynomial(k) == sum(c*k**i for i, c in enumerate(coeff))
    margin = [186124, 41815812, 24090466, 5529986, 632212, 36012, 818]
    for k in range(7):
        assert 34*polynomial(k)-32*(k+9)**6 == sum(c*k**i for i, c in enumerate(margin))
    print("A403328 | both polynomials of degree 6 checked at 7 distinct integers")


def margin_certificate():
    # The reference weights are not an admissible assignment. They give
    # a lower bound for both normalized recurrences when n is at least 11.
    ref = [by_recurrence((11, *range(11, 11-k, -1))) for k in range(11)]
    assert min(ref[i]*ref[10-i] for i in range(11)) >= 171*11**10
    for n in range(8, 41):
        a, b = map(by_recurrence, candidates(n))
        assert (a-b)*8**8 >= 59547135*n**n
        assert ((a-b)*8**8 == 59547135*n**n) == (n == 8)
        if n >= 9:
            assert a-b > 5*n**n
    print("A403328 | exact margin for n=8..40 and all 11 reference products")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O so that all assertions run.")
    families()
    bonus_certificate()
    margin_certificate()
