# Homometric polyominoes and extremal permanents

English · [Français](README.fr.md)

**[Zenodo v4](https://doi.org/10.5281/zenodo.25155059)** · [Stabilization of the Largest Permanents of Hessenberg–Toeplitz Matrices (8 pages)](article/stabilization.pdf) · [Exact rankings (CSV)](data/A403328-ranked-suffixes.csv)

For any fixed number of ranks, one ordered list of suffixes gives the leading matrices from an explicit order onward. The least orders are 9, 90 and 611 for the first 10, 100 and 1,000 ranks. Corollary 4 derives the asymptotic minimum suffix length and a subpolynomial bound on the threshold on paper. Lean verifies the finite bounds, all three sharp thresholds and the two constrained examples.

**Emile BUNEL HORRIERE** · [English paper, 10 pages](article/oeis-en.pdf) · [French original](article/oeis-2.0.0.pdf) · [Supplement, 5 pages](article/second.pdf) · [Zenodo v3.0.0](https://doi.org/10.5281/zenodo.25151150)

[Fixed ranks and the first ten permanents (PDF, in French)](article/stability.pdf) · [Lean proof](Conjectures/Stability.lean) · [Exact ten-rank threshold](Conjectures/Ten.lean) · [Sharp thresholds and application (PDF)](article/thresholds.pdf)

This repository contains a counterexample to one OEIS conjecture and a proof of another, together with extensions verified in Lean 4.

| Problem | Result | Proof |
|---|---|---|
| [A402915](https://oeis.org/A402915) · Polyominoes | A 22-cell counterexample and noncongruent pairs at every area from 32 onwards | [Construction](notes/en/families.md) · [Existence in Lean](Conjectures/Family.lean) · [Counting in Lean](Conjectures/FreeBound.lean) |
| [A403328](https://oeis.org/A403328) · Maximum permanent | The maximizing matrix is unique from order 3 onwards and changes at order 7 | [Argument](notes/en/permanent.md) · [Uniqueness in Lean](Conjectures/Unique.lean) · [Sharp bound in Lean](Conjectures/Margin.lean) |
| [A403328](https://oeis.org/A403328) · Unrestricted ranks | Second place for every order from 2 onwards, and all three leading matrices with exact gaps for $n\ge8$ | [Supplement](article/second.pdf) · [Second rank](Conjectures/SecondSmall.lean) · [Top three in Lean](Conjectures/Third.lean) |
| [A403328](https://oeis.org/A403328) · Stabilization | First ten from order 8, stable from order 9 and a theorem for every fixed rank | [Note](article/stability.pdf) · [First ten](Conjectures/Ten.lean) · [Fixed ranks](Conjectures/Stability.lean) |

## How many polyominoes admit a partner?

Two polyominoes are homometric if their overlap counts agree at every lattice displacement. The construction gives at least

$$
2\cdot5^{\lfloor(n-41)/7\rfloor}
$$

free polyominoes with a partner for every $n\ge41$. At 62 cells this gives at least 250 distinct shapes up to translations, rotations and reflections. Each has a noncongruent partner. Different pairs may have different covariograms.

![The original 41-cell example. Each shape has rows of 14, 14 and 13 cells.](notes/41.svg)

The [original 41-cell example](notes/en/first-pair.md) shown above has a separate certificate. The [new family](notes/en/families.md) rules out all eight symmetries in Lean and gives counterexamples at every prime area $p\ge37$. Neither 22 nor 32 is claimed to be minimal.

## Which matrix maximizes the permanent?

For $n\ge7$, put $n+1$ on the subdiagonal and $n,n-1,\ldots,1$ in the first row of the upper Hessenberg–Toeplitz matrix. For $n\ge8$, choosing a subdiagonal value $b\le n$ costs at least

$$
\frac{59\,547\,135}{16\,777\,216}\,n^n
$$

in the permanent. Equality holds for exactly one matrix of order 8. This bound does not apply to rearrangements that keep $b=n+1$.

[Malcolm McBratney](https://doi.org/10.5281/zenodo.25092096) proved the maximum formula and tabulated the order-8 gap before [version 1](https://doi.org/10.5281/zenodo.25106912) of this work. Version 2 classifies the equality cases and gives the optimal uniform bound under the stated subdiagonal constraint.

## Which matrices give the three largest permanents?

The [supplement of 13 December 2026](article/second.pdf) ranks **all** assignments. For $n\ge8$ the three leading matrices each have subdiagonal $n+1$ and first row beginning with $n,n-1,\ldots,4$. Their final three entries determine the rank.

| Rank | Suffix | Loss from the preceding rank | Permanent at $n=8$ |
|---|---|---|---:|
| First | $3,2,1$ | — | 1,911,086,344 |
| Second | $3,1,2$ | $(n-1)(n+1)^{n-2}$ | 1,907,366,257 |
| Third | $2,3,1$ | $(2n^2-2n-1)(n+1)^{n-3}$ | 1,900,811,818 |

Theorem [HT.threeHighest](Conjectures/Third.lean) proves uniqueness, both gaps and a strict bound for every other admissible matrix. The proof uses [McBratney's Lemma 4](https://doi.org/10.5281/zenodo.25110793) to control the growth of leading permanents even when the row is unsorted. The exact second-to-third gap strengthens the bound in [HT.sharpSecond](Conjectures/Second.lean).

At order 7 the second matrix exchanges the main diagonal and the subdiagonal of the maximum. At order 2 four matrices share the second value. The [small-order proof](Conjectures/SecondSmall.lean) uses 32 comparison rows across orders 3 through 6. The third rank below order 8 is outside the theorem. See the [literature check](notes/en/second-sources.md).

## When do the leading ranks stabilize?

The [six-page note in French](article/stability.pdf) extends the [archived Zenodo v3](https://doi.org/10.5281/zenodo.25151150). [HT.tenHighest](Conjectures/Ten.lean) ranks the ten largest distinct permanents over **all** assignments for each $n\ge8$. Each value has a unique witness with subdiagonal $n+1$ and first row beginning $n,n-1,\ldots,6$. For $n\ge9$ the final five entries, read from left to right, give the following ranking.

| Rank | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|---|
| Suffix | 54321 | 54312 | 54231 | 54213 | 53421 | 54132 | 53412 | 54123 | 53241 | 45321 |

At order 8 only the last two places switch. Thus [HT.sharpTen](Conjectures/Ten.lean) gives the **exact stabilization threshold of 9**. The gap between ranks 9 and 10 is 409,698 at order 8 and 25,450,000 at order 9. The [prefix lemma](Conjectures/Barrier.lean) reduces the comparison from order 9 onward to 24 permutations and one adjacent transposition.

For every fixed $r$, [HT.Stable.fixedRanks](Conjectures/Stability.lean) produces one ordered list of $r$ suffixes of length $L$ giving the unique witnesses of the first $r$ ranks for **all** $n+1\ge D(L)$. The [loss polynomials](Conjectures/RankPoly.lean) give integer keys that need sorting only once.

Two changes reduce the bound. [Subtracting the loss polynomials before bounding them](Conjectures/Cutoff.lean) halves the bound on $n$ at each fixed length, rounding down. [HT.Stable.capacity_eq](Conjectures/Capacity.lean) then counts suffixes whose constant loss term beats that of the best outer swap by at least two units. A shorter length suffices whenever that count reaches $r$. For every $r$, [HT.Stable.halves](Conjectures/Stability.lean) proves that the new sufficient order is at most half the [preceding one](https://github.com/isaack31/oeis-lean-proofs/blob/0f7ef2f8f98317ab5e91f9f65a95ff647ac75048/article/stability.pdf).

| Ranks $r$ | Length before → after | Suffixes with the required margin | Previous bound on $n$ | New bound on $n$ |
|---:|---:|---:|---:|---:|
| 10 | 6 → 5 | 30 | 16,320 | 1,632 |
| 100 | 8 → 6 | 104 | 344,344 | 8,160 |
| 1,000 | 10 → 8 | 1,870 | 6,329,952 | 172,172 |

These bounds are sufficient. For ten ranks the direct comparison gives the sharp threshold of 9. [HT.Stable.fixedRanksTen](Conjectures/StableTen.lean) identifies the first ten suffixes in the general theorem for each $r\ge10$. For example, the first 100 ranks require only six entries. Each of the first ten suffixes starts with 6 followed by its five entries from the table.

Run `python3 ranks.py 100 --limit 10` to display the first ten suffixes of the 100-rank calculation. Omit `--limit 10` for the full list. The [Python program](ranks.py) uses a priority queue of adjacent swaps. Lean certifies the sorting criterion and the exact ten-rank result. The Python implementation is tested separately.

### Sharp thresholds and constrained designs

The [three-page supplement in French](article/thresholds.pdf) establishes two sharp thresholds for **ordered** lists. The subdiagonal is $n+1$, the first row starts with $n,\ldots,L+1$ and the suffix has length $L$. Each rank has exactly one witness among all admissible matrices.

| Ranks | $L$ | General bound on $n$ | Least order | Crossing at the preceding order |
|---:|---:|---:|---:|---|
| [100](Conjectures/Threshold100.lean) | 6 | 8,160 | **90** | ranks 31 and 32 at 89 |
| [1,000](Conjectures/Threshold1000.lean) | 8 | 172,172 | **611** | ranks 416 and 417 at 610 |

[The proof](Conjectures/SharpMain.lean) checks adjacent inequalities and completeness by [counting permutations](Conjectures/SharpCount.lean) for each translated polynomial coefficient. It rules out every smaller threshold, even if a different suffix length is allowed. Stabilization of the unordered set is a separate question.

Under an additional constraint, [the first feasible matrix in the list](Conjectures/SharpChoice.lean) is optimal. Requiring at least seven choices in the top-right cell gives [rank 799](Conjectures/Sharp.lean), ending in `86543217`, as the unique optimum for all $n\ge611$. If the list contains no feasible matrix, the program reports that the optimum remains undetermined.

```sh
python3 sharp_ranks.py 1000 611 --corner-min 7 --limit 1
python3 sharp_ranks.py --bench
python3 generate_sharp.py
```

The [benchmark](sharp_ranks.py) compares a fresh heap search with reusing one prepared list. On 20 simulated queries of orders 611 through 630, median total time over 11 paired trials was 106.2 ms versus 22.5 ms including preparation, with identical ranks, matrices and exact permanents. Fresh search was faster for a single cold query. The timings are specific to A403328 on an arm64 Mac with CPython 3.14.5. [The checker](generate_sharp.py) enumerates the suffixes, verifies selected witnesses by direct recurrence and compares the generated Lean data with the tracked files. Use `--write` only to regenerate them.

In the [ranking table](data/A403328-ranked-suffixes.csv), select the group `r` and an order $n$ at least `min_n`. Set the subdiagonal to $d=n+1$ and append `suffix` from left to right to $n,\ldots,L+1$. Columns `c0` through `c7` give the exact loss from the maximum as $d^{n-L}\sum_{j=0}^7 c_jd^j$. The three nested lists contain 10, 100 and 1,000 rows. The command `python3 export_ranks.py` checks the CSV and `--write` regenerates it.

## Reproduce the checks

Install [Elan](https://lean-lang.org/install/) and Python 3.10 or later. Run the following commands at the repository root. The first run downloads the pinned Mathlib dependencies.

```sh
lake exe cache get Mathlib.LinearAlgebra.Matrix.Permanent Mathlib.GroupTheory.Perm.Fin Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.BigOperators.NatAntidiagonal Mathlib.Algebra.BigOperators.Intervals Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Tactic.GCongr Mathlib.Tactic.NormNum Mathlib.Tactic.IntervalCases Mathlib.Data.Fintype.Prod Mathlib.Data.Nat.Prime.Infinite Mathlib.Data.List.FinRange Mathlib.Algebra.Polynomial.Eval.Defs Mathlib.Algebra.Polynomial.Degree.Support Mathlib.Algebra.Polynomial.Degree.Lemmas Mathlib.Data.Fintype.Perm Mathlib.Data.Finset.Sort
./verify.sh
```

The project pins Lean and Mathlib to 4.24.0. [Audit.lean](Audit.lean) checks the transitive axioms of 91 declarations and permits only `propext`, `Quot.sound` and `Classical.choice`. The finite certificates use kernel reduction. Large multiset calculations can take several minutes.

[verify.py](verify.py) checks the original drawing against the Lean coordinates and enumerates every assignment for the top two scores at orders 2 through 7 directly and for the top ten at order 8 by recurrence. At order 9 it enumerates all rows for subdiagonal 10 since the proof excludes smaller subdiagonals. It checks the 32 comparison rows, the top ten scores at both orders by direct summation and the third-to-fourth and ninth-to-tenth gaps through order 80. Exhaustive enumeration checks the counts for lengths 4 through 8 and the integer-key order at lengths 5, 6 and 8. [verify_extensions.py](verify_extensions.py) checks 18 small pairs, 2,184 distinct free shapes, two polynomial identities and the numerical gap certificates. Both scripts use only the Python standard library. The proofs of the universal statements are in Lean.

After compilation, run `lake env python3 benchmark_ten.py` in a checkout containing commit `0f7ef2f` to compare the six proofs for [order 8](Conjectures/TenSmall.lean) with that baseline. The [benchmark](benchmark_ten.py) starts two fresh single-threaded Lean processes using the same imports. Rejecting repeated digits early reduced the total measured by `#count_heartbeats` from 50,710 to 9,343. This measures Lean's work on those six declarations only. It does not measure total project build time.

## Build the paper

In [article](article), build the v4 paper with `tectonic -X compile stabilization.tex`. Run `tectonic -X compile oeis-en.tex` for the English translation or `tectonic -X compile article.tex` for the French original. Both use the same vector figures. With ReportLab installed, `python3 draw.py` regenerates the figures from the certified coordinates. Run `tectonic -X compile second.tex` for the v3 supplement and `tectonic -X compile stability.tex` and `tectonic -X compile thresholds.tex` for the subsequent notes. The ranking table is included and can be rebuilt with `python3 draw_ranks.py` and ReportLab.

The [v2.0.0 release](https://github.com/isaack31/oeis-lean-proofs/releases/tag/v2.0.0) preserves the French paper and the source archive deposited on [Zenodo v2](https://doi.org/10.5281/zenodo.25107722). The English translation was prepared on 12 December 2026.

## Sources and scope

The questions follow the [OEIS snapshot of 11 December 2026](https://github.com/oeis/oeisdata/commit/4b879c092d1032513473cedff0fd13570e1b8241). [Cinna Davis's repository](https://github.com/1337isnot1337/solved-conjectures) inspired the presentation.

OpenAI Codex assisted with the search for examples, mathematical arguments, formalization, writing and translation. Several agents cross-checked the results. The formal verification covers the precise statements in the Lean files. No claim of priority or independent human peer review is made.

This work is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). External dependencies retain their respective licenses.
