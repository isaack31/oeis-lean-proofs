# Homometric polyominoes at every area from 32 onwards

[English paper, pp. 2–4 and 9](../../article/oeis-en.pdf) · [Français](../famille.md) · [Lean statements](../../Conjectures/Family.lean)

[Pietro Tiaraju Giavarina dos Santos](https://github.com/oeis/oeisdata/blob/4b879c092d1032513473cedff0fd13570e1b8241/seq/A402/A402915.seq) asked whether a free polyomino counted by [A402915](https://oeis.org/A402915) exists exactly when its area is a product of two integers at least three. The entry excludes translations and half-turns followed by translations. Our examples exclude every symmetry of the square followed by a translation.

## A counterexample at area 22

Each hash denotes one cell. Coordinates start at the upper left.

```text
P             Q
........##    ........##
....#..##.    ......#.##
..#.####..    ....#####.
.######...    ..######..
###.......    .##...#...
###.......    ###.......
```

Both shapes are edge-connected. The rectangular bounding box, the unequal top and bottom row lengths, and the two cells at the top right fix both coordinate directions. The second rows differ.

Write $X^iY^j$ for the cell $(i,j)$, and $D^*=D(X^{-1},Y^{-1})$. Direct multiplication gives the two shapes as $P=Fh$ and $Q=Fg$ with

$$
\begin{aligned}
F&=X^4(1+X)+Y(X^2+XY+Y^2)(1+X+X^2),\\
h&=X^4+(1-X)Y+Y^2,\\
g&=X^4+(X^4-X^3)Y+Y^2=X^4Y^2h^*.
\end{aligned}
$$

The coefficient of a displacement in $PP^*$ counts ordered pairs with that difference. Since $PP^*=QQ^*$, the covariograms agree. Yet $22=2\cdot11$ has no factorization of the proposed kind.

## Extending the construction

Use the new factors $h=1-X^3+X^7$ and $g=1-X^4+X^7=X^7h^*$. Their value at one is one, so they preserve area. The table on page 3 of the paper gives the seven starting pairs of areas 41 through 47. For any one of these pairs, write $P=Fh$ and $Q=Fg$. Put $S_7=1+X+\cdots+X^6$. Each substitution

$$
F\longmapsto S_7+X^eYF,\qquad e\in\{-2,-1,0,1,2\}
$$

adds seven cells. In the new top row the occupied columns are $[0,2]\cup[10,13]$ for the first shape and $[0,3]\cup[11,13]$ for the second. Every block has at least three cells, so the offset preserves contact with both blocks below it. The reversed factors preserve homometry.

At area $n=r+7k$, with $41\le r\le47$, each side has $5^k$ words of offsets. Read each word backwards by locating the leftmost cell of the next row, deleting the current top row and translating back. The two sides have different top rows.

For congruences preserving the axes, the longer bottom row fixes the vertical direction. A horizontal reflection would have to exchange the endpoints of the top row. Removing the added rows would then force the same reflection on the initial pair, contradicting the common endpoints of the bottom rows. An axis interchange would require three aligned top strips and a cell in their common gap, by the [two local adjacency properties](../../Conjectures/Regular.lean). Page 4 gives the full argument.

Thus at least $2\cdot5^{\lfloor(n-41)/7\rfloor}$ free classes admit a partner for every $n\ge41$. The [counting theorem](../../Conjectures/FreeBound.lean) states this for any family of representatives covering the qualifying classes.

## Small areas

The [finite certificates](../../Conjectures/Small.lean) cover 20, 21, 22, 24, 25, 26, 27, 28, 30 and every area from 32 through 40. They give 18 pairs in total. The cases 22, 26, 34, 37 and 38 each contradict the proposed factorization. The construction provides no exclusion for missing areas and makes no claim of minimality.
