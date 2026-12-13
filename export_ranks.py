"""Reproduce the exact, ordered suffixes in the Zenodo v4 data table.

Each group of r rows works at every n >= min_n. Append suffix to the first
row n,...,L+1, and use subdiagonal d=n+1. The loss from the largest permanent
is d**(n-L) * sum(c_i*d**i for i in range(8)). Use --write to regenerate.
"""
import argparse
import csv
from io import StringIO
from pathlib import Path

from generate_sharp import columns, numeral
from ranks import weights_at
from sharp_ranks import STABLE, dot, prepare

TABLE = Path(__file__).parent / "data" / "A403328-ranked-suffixes.csv"


def render():
    buf = StringIO()
    writer = csv.writer(buf, lineterminator="\n")
    writer.writerow(["r", "min_n", "L", "rank", "suffix", *(f"c{i}" for i in range(8))])
    earlier = ()
    for r, (k, n) in {10: (5, 9), **STABLE}.items():
        rows = prepare(r)
        if len(set(rows)) != r or rows[0] != tuple(range(k, 0, -1)):
            raise ValueError(f"invalid group {r}")
        for first, second in zip(earlier, rows):
            if second != tuple(range(k, len(first), -1)) + first:
                raise ValueError("the rankings disagree after padding")
        earlier = rows
        coeffs = columns(k, 0)
        # Compare each polynomial of degree < k at k distinct integers with
        # the numeric block recurrence evaluated at these same points.
        samples = [(d, weights_at(k, d)) for d in range(n+1, n+1+k)]
        previous = None
        for rank, row in enumerate(rows, 1):
            if sorted(row) != list(range(1, k+1)):
                raise ValueError(f"invalid suffix at {r}/{rank}")
            loss = [dot(rows[0], w)-dot(row, w) for w in coeffs]
            for d, w in samples:
                value = sum(c*d**i for i, c in enumerate(loss))
                if value != dot(rows[0], w)-dot(row, w):
                    raise ArithmeticError(f"wrong loss polynomial at {r}/{rank}")
            at_start = sum(c*(n+1)**i for i, c in enumerate(loss))
            if previous is not None and previous >= at_start:
                raise ArithmeticError(f"ranking failure at {r}/{rank}")
            previous = at_start
            writer.writerow([r, n, k, rank, numeral(row), *loss, *([0]*(8-k))])
    return buf.getvalue().encode("ascii")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the tracked CSV")
    content = render()
    if parser.parse_args().write:
        TABLE.parent.mkdir(exist_ok=True)
        TABLE.write_bytes(content)
    if TABLE.read_bytes() != content:
        raise ValueError(f"unexpected CSV contents in {TABLE}")
    print(f"A403328 | {len(content.splitlines())-1} ranked suffixes and loss polynomials checked")


if __name__ == "__main__":
    main()
