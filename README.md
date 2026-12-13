# Homometric polyominoes and extremal permanents

English · [Français](README.fr.md)

**Emile BUNEL HORRIERE** · [English paper, 10 pages](article/oeis-en.pdf) · [French original](article/oeis-2.0.0.pdf) · [Zenodo · DOI 10.5281/zenodo.25107722](https://doi.org/10.5281/zenodo.25107722)

This repository contains a counterexample to one OEIS conjecture and a proof of another, together with extensions verified in Lean 4.

| Problem | Result | Proof |
|---|---|---|
| [A402915](https://oeis.org/A402915) · Polyominoes | A 22-cell counterexample and noncongruent pairs at every area from 32 onwards | [Construction](notes/en/families.md) · [Existence in Lean](Conjectures/Family.lean) · [Counting in Lean](Conjectures/FreeBound.lean) |
| [A403328](https://oeis.org/A403328) · Maximum permanent | The maximizing matrix is unique from order 3 onwards and changes at order 7 | [Argument](notes/en/permanent.md) · [Uniqueness in Lean](Conjectures/Unique.lean) · [Sharp bound in Lean](Conjectures/Margin.lean) |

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

## What is the second largest distinct permanent?

The [supplement of 13 December 2026](article/second.pdf) treats all admissible permutations. For $n\ge8$, keep $b=n+1$ and exchange the last two entries of the maximizing row. This is the unique second matrix, and its permanent is

$$
\mathrm{A403328}(n)-(n-1)(n+1)^{n-2}.
$$

For $n\ge8$, every remaining matrix scores at least $(n+1)^{n-3}$ below the second value. This is a lower bound. At order 8 it guarantees 59,049, while enumeration gives 6,554,439. The theorem `HT.sharpSecond` in [Second.lean](Conjectures/Second.lean) combines the witnesses, exact gap and separation for matrices built from permutations.

At order 7 the second matrix instead exchanges the main diagonal and the subdiagonal. At order 2 four matrices share the second value. The [small-order proof](Conjectures/SecondSmall.lean) uses 32 comparison rows besides the winners across orders 3 through 6. This supplement is separate from the archived Zenodo v2. See the [scope of the literature check](notes/en/second-sources.md).

## Reproduce the checks

Install [Elan](https://lean-lang.org/install/) and Python 3.10 or later. Run the following commands at the repository root. The first run downloads the pinned Mathlib dependencies.

```sh
lake exe cache get Mathlib.LinearAlgebra.Matrix.Permanent Mathlib.GroupTheory.Perm.Fin Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.BigOperators.NatAntidiagonal Mathlib.Algebra.BigOperators.Intervals Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Tactic.GCongr Mathlib.Tactic.NormNum Mathlib.Tactic.IntervalCases Mathlib.Data.Fintype.Prod Mathlib.Data.Nat.Prime.Infinite Mathlib.Data.List.FinRange
./verify.sh
```

The project pins Lean and Mathlib to 4.24.0. [Audit.lean](Audit.lean) checks the transitive axioms of 32 declarations and permits only `propext`, `Quot.sound` and `Classical.choice`. The finite certificates use kernel reduction. Large multiset calculations can take several minutes.

[verify.py](verify.py) checks the original drawing against the Lean coordinates and checks the top two distinct scores by enumerating every assignment at orders 2 through 7 directly and at order 8 by recurrence. It also checks the comparison rows and the separation at order 8. [verify_extensions.py](verify_extensions.py) checks 18 small pairs, 2,184 distinct free shapes, two polynomial identities and the numerical gap certificates. Both scripts use only the Python standard library. The proofs of the universal statements are in Lean.

## Build the paper

In [article](article), run `tectonic -X compile oeis-en.tex` for the English translation or `tectonic -X compile article.tex` for the French original. Both use the same vector figures. Run `tectonic -X compile second.tex` for the supplement. With ReportLab installed, `python3 draw.py` regenerates them from the certified coordinates.

The [archived release](https://github.com/isaack31/oeis-lean-proofs/releases/tag/v2.0.0) preserves the French paper and the source archive deposited on Zenodo. The English translation was prepared on 12 December 2026.

## Sources and scope

The questions follow the [OEIS snapshot of 11 December 2026](https://github.com/oeis/oeisdata/commit/4b879c092d1032513473cedff0fd13570e1b8241). [Cinna Davis's repository](https://github.com/1337isnot1337/solved-conjectures) inspired the presentation.

OpenAI Codex assisted with the search for examples, mathematical arguments, formalization, writing and translation. Several agents cross-checked the results. The formal verification covers the precise statements in the Lean files. No claim of priority or independent human peer review is made.

This work is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). External dependencies retain their respective licenses.
