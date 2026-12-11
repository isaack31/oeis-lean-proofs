# The original 41-cell counterexample

[Version 1 on Zenodo](https://doi.org/10.5281/zenodo.25106912) · [Français](../polyominos.md) · [The general construction](families.md)

The prime area 41 disproves the necessity of the proposed factorization in [OEIS A402915](https://oeis.org/A402915). This three-row example is distinct from the four-row starting pair of the same area used in version 2.

![Two polyominoes with 41 cells each](../41.svg)

Number the columns from 0 to 20 and the rows downwards from 0 to 2. Intervals include both endpoints.

| Row | Columns of $P$ | Columns of $Q$ |
|---|---|---|
| 0 | 3–5, 7–9, 13–20 | 3–10, 14–16, 18–20 |
| 1 | 1–3, 5–7, 11–18 | 1–8, 12–14, 16–18 |
| 2 | 0–2, 7–12, 16–19 | 0–3, 7–12, 17–19 |

Each shape has 14, 14 and 13 cells in the three rows. Consecutive rows connect wherever their intervals share a column. The common bounding rectangle fixes any possible translation. The unequal top and bottom row lengths exclude a half-turn followed by a translation.

Put $S_m=1+x+\cdots+x^{m-1}$ and

$$
F=(x^3+xy)(S_{11}+x^4 S_3)+y^2S_{13},\qquad h=1-x^3+x^7.
$$

With $G^*(x,y)=G(x^{-1},y^{-1})$, the two generating polynomials are $P=Fh$ and $Q=Fx^7h^*$. Expanding gives the displayed rows, with all coefficients zero or one. The signed factor has $h(1)=1$. Thus the area can be prime. The two covariograms agree because

$$
QQ^*=(Fx^7h^*)(F^*x^{-7}h)=FF^*hh^*=PP^*.
$$

The [Lean certificate](../../Conjectures/Polyomino.lean) verifies connectivity, absence of duplicates and exclusion of translations and translated half-turns. It checks all $41^2$ ordered differences with multiplicity. The [Python check](../../verify.py) independently compares the drawing with the Lean coordinates, tests the 205 displacements in the difference rectangle and checks all eight square symmetries.

Factor reversal is classical. See [Rosenblatt and Seymour](https://doi.org/10.1137/0603035) and [Benassi, Bianchi and D'Ercole](https://arxiv.org/abs/1003.4122). This certificate neither counts all qualifying shapes at area 41 nor establishes a minimum area.
