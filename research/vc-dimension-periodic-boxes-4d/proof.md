# Sixteen points shattered by four periodic intervals

**Theorem.** There is a set of 16 points in $\mathbb T^4$ shattered by axis-parallel periodic boxes. In particular
```math
\operatorname{VC}(\mathcal B_{\rm per}^{4})\ge 16.
```

We use [Gillibert, Lachmann and Müllner, §2.1](https://arxiv.org/pdf/2004.13861#page=3). Represent the circle $\mathbb T$ by $[0,1)$ with endpoints of the unit interval identified. A closed arc from $a$ to $b$ for $`0<a,b<1`$, $a\ne b$, contains $x$ if and only if
```math
(a<b\ \land\ a\le x\le b)
\quad\lor\quad
(b<a\ \land\ (x\ge a\ \lor\ x\le b)).
```
These arcs suffice. A box is the Cartesian product of four arcs with endpoints chosen independently.

## The sample

Use the permutation in the supplied shortlist, item 6 (unpublished note), indexed from zero,
```math
p=(1,8,2,5,3,12,6,7,9,10,11,0,13,4,15,14).
```
In coordinate $`j\in\{0,1,2,3\}`$, the label at rank $r$ is $p_r+4j\bmod16$.
For each $`i\in U=\{0,\ldots,15\}`$ define
```math
r_j(i)=p^{-1}((i-4j)\bmod16),\qquad
X_i=(x_{ij}/64)_{j=0}^3,\qquad x_{ij}=4r_j(i)+2.
```
The first coordinates distinguish the 16 points. This placement translates the shortlist's rank grid by $1/32$ on every circle, keeping all points away from the seam.

## Reduction to a finite calculation

Work in numerator units, with circumference 64. Use the following set of cuts
```math
D=\{4k+1:0\le k\le 15\}\cup\{63\}.
```
All cuts lie strictly between 0 and 64 and avoid all sample numerators. In particular the ordinary arc $(a,b)=(1,63)$ includes every sample value and the wrapping arc $(63,1)$ includes none. Here a pair specifies **endpoints of a closed arc**. There is no need for equal endpoints, a zero-length interval or an entire circle as a factor.

Write $T_j(a,b)$ for the labels whose $`j`$th coordinates pass the closed-arc comparison above, using numerator units. Define
```math
F_0=\{U\},\qquad
F_{j+1}=\{S\cap T_j(a,b):S\in F_j,\ a,b\in D,\ a\ne b\}.
```
Inductively $F_j$ is exactly the family of traces of the first $j$ factors with these cuts. The base case imposes no conditions. At the next step each allowed pair imposes precisely the displayed intersection, and every earlier choice can be extended by every such pair. In particular every member of $F_4$ is realized by a box of the required kind.

The exact calculation gives the following sizes.

| Number of factors | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| Distinct traces | 1 | 242 | 5,598 | 38,506 | 65,536 |

Here is the calculation in full as pseudocode. [check_order.py](check_order.py) executes it with subsets represented by integers, one bit per label.

~~~text
F = {U}
for j in 0,1,2,3:
    A = empty family
    for a in D:
        for b in D other than a:
            if a < b: T = {i in U : a <= x[i,j] <= b}
            if b < a: T = {i in U : x[i,j] >= a or x[i,j] <= b}
            insert T into A
    F = {S intersect T for S in F, T in A}
    report size(F)
check F equals the set of all masks 0 through 65535
~~~

Since $|F_4|=2^{16}$ and $F_4\subseteq\mathcal P(U)$, each subset is a trace. This proves shattering.

For completeness, the largest finite size in the paper's definition exists here. On any $n\ge2$ points, break ties in each coordinate order arbitrarily. An arc selects a cyclically consecutive run since equal values are always selected together. The empty and full runs and at most $n$ starts for each length $1,\ldots,n-1$ give at most $n(n-1)+2\le n^2$ traces. Products have at most $n^8$ traces. At $n=64$ this is at most $`2^{48}<2^{64}`$. Any larger shattered set would shatter each of its 64-point subsets by restriction. Thus the supremum of finite shattered sizes is a maximum, at least 16. This coarse finiteness argument gives no sharp upper bound.

## Direct witnesses and an independent verification

[cert/boxes.hex](cert/boxes.hex) gives an alternative to computing $F_j$. Row $m$ (starting with row 0) consists of eight hexadecimal bytes in the order $a_0,b_0,\ldots,a_3,b_3$. Each byte denotes the numerator of a cut with denominator 64. Bit $i$ of $m$, starting with the least significant bit, is 1 for a retained point $X_i$.

To construct the rows, [make_boxes.py](make_boxes.py) enumerates excluded cyclic runs. A run starting at rank $s$ of length $`1\le t<16`$ is excluded by the retained closed arc
```math
a=4((s+t)\bmod16)+1,\qquad b=4s+1.
```
Indeed the cut at $4s+1$ precedes the first excluded rank, and the cut at $a$ follows the last excluded rank cyclically. The two constant traces use the special pairs above. The generator keeps one witness per union of exclusions after each axis and indexes the resulting boxes by the complementary mask.

The independent [check_boxes.py](check_boxes.py) uses the inverse permutation directly. It checks the format, number of rows and validity of the cuts. For every $m,i$ it verifies that the conjunction over all $j$ of
```math
((x_{ij}-a_j)\bmod64)\ \le\ ((b_j-a_j)\bmod64)
```
equals bit $i$ of $m$. The residues are in $[0,64)$. They are the forward distances along the circle to the point and to the end of the arc, so this test is exactly closed-arc membership. This check verifies shattering without relying on how the witnesses were found or the intermediate counts.

Finally [the Lean proof](lean/Boxes.lean) checks the witnesses using the original two-case inequalities in parallel over rows. It proves both shattering of a 16-element set and the numerical lower bound. See [faithfulness.md](lean/faithfulness.md) for the correspondence.
