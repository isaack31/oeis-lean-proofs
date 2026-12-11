# Maximizing an upper Hessenberg–Toeplitz permanent

[English paper, pp. 5–8](../../article/oeis-en.pdf) · [Français](../permanent.md) · [Lean classification](../../Conjectures/Unique.lean)

Stefano Spezia defined [A403328](https://oeis.org/A403328) and [A403267](https://oeis.org/A403267). After [computations through order 15](https://github.com/FatihSik/oeis/tree/main/A403325-hessenberg-toeplitz), Fatih Sik conjectured their equality from order seven onwards. [Malcolm McBratney](https://doi.org/10.5281/zenodo.25092096) proved the maximum formula before [version 1](https://doi.org/10.5281/zenodo.25106912) of this work. His table also gives the gap at order eight.

## The two candidates

Assign the integers $1,\ldots,n+1$ without repetition to the subdiagonal $b$ and the first row $a_0,\ldots,a_{n-1}$. Each diagonal is constant. Entries below the subdiagonal are zero.

| Matrix | Subdiagonal | First row | When it wins |
|---|---:|---|---|
| $A$ | $n+1$ | $n,n-1,\ldots,1$ | $n\ge7$ |
| $B$ | $n$ | $n+1,n-1,\ldots,1$ | $3\le n\le6$ |

The maximizing matrix is unique for $n\ge3$. At order two the permanent is $a_0^2+ba_1$. Both assignments with $a_0=3$ attain the maximum 11.

## The comparison

Let $P_m$ be the permanent of the leading block of order $m$. If the first row selects column $i$, counting from zero, the next $i$ rows must select subdiagonal entries. The [matrix proof](../../Conjectures/Matrix.lean) starts from Mathlib's permutation sum and establishes

$$
P_0=1,\qquad P_{m+1}=\sum_{i=0}^m u_iP_{m-i},\qquad u_i=b^ia_i.
$$

For another assignment with weights $v_i$ and permanents $Q_m$, let $H_m=\sum_{j=0}^m P_jQ_{m-j}$. Expanding the convolution at its two ends gives

$$
Q_n-P_n=\sum_{i=0}^{n-1}(v_i-u_i)H_{n-1-i}.
$$

With $b=n+1$, comparison with $A$ amounts to bounding the prefix sums of the first row by the sums of the largest available entries. With $b\le n$, compare $(na_0,ba_1,\ldots,ba_{n-1})$ with $n$ times the first row of $B$. The same summation by parts applies after this rescaling. For $n\ge3$, strict drops in the weights determine every prefix in an equality case. Pages 5–6 give the details.

For $P$ corresponding to $B$ and $Q$ to $A$, the term of index zero costs $H_{n-1}$. The other terms are positive. The [comparison proof](../../Conjectures/Permanent.lean) bounds the ratios of consecutive convolution terms. Five gains suffice for $n\ge9$, giving $34(\operatorname{per}A-\operatorname{per}B)>H_{n-1}$. Direct evaluation of the recurrence gives the change of winner.

| $n$ | Permanent of $A$ | Permanent of $B$ |
|---:|---:|---:|
| 6 | 1,293,244 | 1,347,343 |
| 7 | 46,313,751 | 46,306,233 |
| 8 | 1,911,086,344 | 1,851,539,209 |

## The sharp uniform gap

For every admissible matrix $M$ with $b\le n$ and $n\ge8$,

$$
\frac{\operatorname{per}A-\operatorname{per}M}{n^n}
\ge \frac{59\,547\,135}{16\,777\,216}.
$$

The equality case is precisely $n=8$ and $M=B$. The proof compares the normalized recurrences at orders $n\ge11$ against one auxiliary recurrence at order 11. The remaining orders are computed directly. See [Margin.lean](../../Conjectures/Margin.lean) and page 8 of the paper. The result does not identify the global runner-up because rearrangements retaining $b=n+1$ are outside the comparison.
