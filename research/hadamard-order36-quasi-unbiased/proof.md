# Eight mutually quasi-unbiased Hadamard matrices of order 36

Let $f_{\max}$ denote the maximum size of a family for order $36$ and
$(\ell,a)=(9,144)$ in the sense of
[Araya, Harada and Suda, §2.1](https://arxiv.org/pdf/1504.01236#page=4).
A Hadamard here has entries in $\{1,-1\}$ and satisfies
$HH^{\mathsf T}=36I$. For every two distinct members $H,K$ we
require $W=HK^{\mathsf T}/12$ to have entries in $\{0,1,-1\}$
and $WW^{\mathsf T}=9I$. Equivalence of individual matrices by
signed row and column permutations is allowed. The family members
themselves must be distinct.

**Theorem 1.** The eight consecutive blocks in [family.txt](family.txt)
form such a family. In particular the first two solve the requested
existence problem.

**Theorem 2.** Among families containing the first block, the maximum
size is eight.

**Theorem 3.** Without prescribing a block, $8\le f_{\max}\le17$.

Theorem 1 is independent of the two upper-bound arguments.

## 1. Direct certificate for existence

Each line gives one row of 36 signs in column order. Read 36 lines per
matrix. A plus means $+1$ and a minus means $-1$.

For a concise finite proof, the following are the complete tests needed on
these data. Number the blocks from 0 through 7 and the rows from 0 through
35. Let $d$ count coordinates at which two rows differ.

| Rows compared | Test |
|---|---|
| Each pair of different rows in one block | $d=18$ |
| Each row of block $i$ against each row of block $j$, $i<j$ | $d\in\{12,18,24\}$ |

All tests hold. [Main.lean](lean/Main.lean) proves this by kernel
reduction on [the binary transcription](lean/Data.lean) and proves
the implication to the matrix statement. [check.py](check.py) gives
a standalone second verification using integer dot products on the
original signs, also testing the rescaled matrices directly.
[RESULT.md](RESULT.md) gives the replay and transcription checks.

Indeed $u\cdot v=36-2d(u,v)$. Each row has squared length 36, so
the first test gives $HH^{\mathsf T}=36I$. It follows that
$H^{\mathsf T}H=36I$ too, since $H^{\mathsf T}/36$ is a right
inverse of a square matrix. The second test gives cross entries
$12,0,-12$ as the permitted values, excluding any common row up to
sign. Thus $W$ has the required entries, and
$$
 WW^{\mathsf T}=\frac{H(K^{\mathsf T}K)H^{\mathsf T}}{144}
              =\frac{36^2}{144}I=9I .
$$
Interchanging the matrices gives the transpose statement. Every row
and column of the cross product therefore has nine entries of magnitude
12 and 27 zeros. This proves Theorem 1.

### Finding the certificate

[Tonchev, §2, especially Theorem 2.4](https://arxiv.org/pdf/2109.05514#page=7)
suggests looking for disjoint orthogonal bases in the Pless symmetry
code. We use the following construction independently of that classification.
Index an 18 by 18 matrix $P$ by $\infty,0,1,\ldots,16$.
Use a zero diagonal, ones at off-diagonal positions involving infinity,
and the quadratic character of the difference modulo 17 elsewhere.
For each sign vector $x$ of length 18 beginning with $+1$, try
$(x,Px\bmod 3)$, writing residues 1 and 2 as $+1,-1$. Discard
zeros and vectors with an odd number of negative entries. Use a graph
on the remaining vectors with edges for orthogonality. A clique of
size 36 gives the first block.

In both halves of its columns, keep infinity fixed and move finite
coordinate $z$ to $az+b\bmod17$. The following pairs $(a,b)$
in order give the eight blocks.
$$
 (1,0),\ (16,12),\ (9,16),\ (9,1),\ (4,7),\ (4,5),\ (2,13),\ (1,8).
$$
[construct.py](construct.py) finds the seed and the packing by greedy
coloring and branching. Its choices do not need to be exhaustive for
Theorem 1. The independent sign tests are sufficient.

## 2. Exact maximum with the first block fixed

Write $H_0$ for the first block and $C_0$ for its row span modulo
3. The finite computations below are performed by [fixed.cpp](fixed.cpp)
directly from the sign file. The checker first verifies the exhibited
family, including even parity of every row.

**Reduction.** Over $\mathbb F_3$, $C_0$ is self-orthogonal since
$H_0H_0^{\mathsf T}=36I$. Ordinary row reduction gives 18 pivots in
the first 18 columns and zero remaining rows. Thus $C_0=C_0^\perp$,
and the nonzero reduced rows give a generator $[I\mid M]$.
Any member of a family containing $H_0$ has every row orthogonal
modulo 3 to the rows of $H_0$, hence belongs row by row to $C_0$.
The distance from a fixed row of $H_0$ to any row of any other member
is even by the allowed cross entries. Therefore every row has even
parity, counting negative signs. Negation preserves parity in length
36. Give each sign line the unique orientation starting with $+1$.

**Exhaustive calculation.** The following table gives the results and
the scope of each check.

| Operation in the checker | Result |
|---|---|
| Enumerate all $2^{17}$ possible first halves $u$ starting with $+1$, append $uM$ over $\mathbb F_3$, and keep full support and even parity | 408 lines |
| Compute every dot product between different lines | All in $\{0,12,-12\}$ |
| Enumerate 36-cliques in the orthogonality graph, ignoring order | 272 distinct bases |
| Join two bases if disjoint and test for a 9-clique | None |

The pivot positions prove that the first enumeration covers every
possibility exactly once. Each basis is an unordered set of lines.
Any two family members must use disjoint sets, since a common line
would give a cross entry of magnitude 36. Conversely disjoint bases
from this graph satisfy the cross restriction by the second check.

Here are the reasons the graph searches suffice.

* In `frames`, the pool consists of possible additions to the current
  clique after earlier branches have been excluded. An independent set
  in this graph contributes at most one vertex. The routine `possible`
  removes independent sets one at a time, each time forbidding neighbors
  from joining the set being formed. If fewer sets than the required
  number of additions cover the pool, or the pool is too small, no
  completion exists.
* For a pivot $p$ in the pool, a size-36 completion must contain a
  member of the pool outside the open neighborhood of $p$, possibly
  $p$ itself. Otherwise $p$ could be added to give 37 nonzero
  pairwise orthogonal vectors in dimension 36. Branch on the first such
  member of the completion in the routine's order, excluding earlier
  ones and intersecting with the chosen member's neighbors. This covers
  all completions without repetition. The bit sets have capacity 512,
  and the sizes of the two vertex sets are checked before indexing them.
* In `packing` the recursion chooses the first remaining member of a
  potential packing, then passes only later neighbors to the next level.
  It stops unsuccessfully if too few remain. This tests every possibility
  for nine. Any larger packing would include nine.

This gives an upper bound of eight for the prescribed matrix even if the
other seven exhibited blocks are all replaced. Theorem 1 attains it.

### Second calculation for the fixed matrix

[The symmetry replay](symmetry.py) uses the conference construction.
The span of $(x,Px)$ has dimension 18 by its first projection.
All first-block rows are in it by construction, so the rank check
identifies this space with $C_0$. Signed permutations act on sign
lines by reorienting after each application. The script checks that
closing one line under its generators produces exactly the entire
408-line set. The generators are signed coordinate permutations, hence
preserve orthogonality. Since the set is finite, closure gives permutations
of it and the action is transitive.

The replay counts 24 bases through a single line by greedily coloring the
candidate graph at each step and choosing the last vertex of the extension
in color order. A prefix colored with fewer colors than the number of
vertices needed cannot contain that extension. Incidence counting gives
$408\cdot24/36=272$ bases. The script obtains that many distinct
bases by applying all finite affine maps with nonzero slope to $H_0$.
For nonsquare slopes it also negates the finite positions of the first
half and the infinity position of the second half. These signs commute
with all the permutations and compose according to the quadratic
character, so these maps form a group. The replay checks that their
images lie in the line set. They exhaust the bases by the count and act
transitively on them. Therefore one may fix the identity image for the
packing search. The color-based search finds seven further disjoint bases
and excludes eight further ones. The primary C++ check uses neither
transitivity reduction.

## 3. A universal upper bound

Let $f\ge1$ be the size of any family. Take all its rows and their
negatives in a set $S$. Within a block the lines are orthogonal, and
between blocks no two coincide. Thus $|S|=72f$. Distinct elements of
$S$ have distance at least 12, including the antipodal pairs.

### A ternary code containing the rows

Reduce modulo 3. All mutual dot products including self-products vanish
modulo 3. The span $U$ of $S$ is self-orthogonal. For completeness,
take $D$ to be the direct sum on nine blocks of the length-four space
spanned by $(1,1,1,0)$ and $(1,-1,0,1)$. These two independent
vectors are mutually and individually orthogonal modulo 3. Hence $D$
is self-dual of dimension 18. Put
$$
 C=U+(D\cap U^\perp).
$$
It is self-orthogonal. The pairing of $U$ with $D$ has rank
$\dim U-\dim(U\cap D)$, since $D^\perp=D$. Taking its kernel
on the $D$ side gives
$\dim(D\cap U^\perp)=18-\dim U+\dim(U\cap D)$.
The intersection of the two summands of $C$ is $U\cap D$.
Thus $C$ has dimension 18 and is self-dual.

Let $A_w$ count words of weight $w$ in $C$. Self-orthogonality
forces weights divisible by 3. For a weight-three word $t$, lift its
nonzero entries to signs. For every member $H$, the entries of $Ht$
are odd multiples of 3 of magnitude at most 3, hence all have magnitude
3. This contradicts
$\|Ht\|^2=36\|t\|^2=108$, since $36\cdot9=324$.
So $A_3=0$.

### The full-weight coefficient

We give the arithmetic to avoid needing any classification or invariant
theory. Count pairs of a word and a $j$-set of coordinates where it
vanishes. For $0\le j\le8$,
$$
 \sum_w A_w {36-w\choose j}
 =3^{18-j}\sum_{w\le j} A_w {36-w\choose j-w}.                 \tag{1}
$$
Indeed for a fixed set $J$ of $j$ positions let the projection of
$C$ onto $J$ have rank $r$. The kernel has size $3^{18-r}$.
The dual of that projection consists of the restrictions of words
of $C^\perp=C$ supported within $J$, by extension by zero. There
are $3^{j-r}$ such words, proving (1) after summing over $J$.

Multiply (1) by $c_j/59049$ and add, using in order
$$
 (c_0,\ldots,c_8)=(59049,-37544,21473,-10836,4698,-1683,468,-90,9).
$$
For easy hand verification the polynomial
$\sum_j c_j {z\choose j}/59049$ equals
$\prod_{k=1}^8(3k-z)/(3^8\,8!)$, by expansion or evaluation
at $z=0,\ldots,8$. Thus on the left the coefficients at
$w=0,6,9,36$ are $165,9,1,1$ and those for
$w=12,15,\ldots,33$ vanish. On the right only $w=0,6$
contribute, with coefficients
$\sum_{j=0}^8 c_j 3^{8-j}{36\choose j}=1053$ and
$9\cdot468-3\cdot90\cdot30+9{30\choose2}=27$.
Using $A_0=1$ gives
$$
 A_{36}=888+18A_6-A_9.                                        \tag{2}
$$
[check_moments.py](check_moments.py) checks the combined coefficients
directly on every possible weight using [moments.txt](moments.txt).

### Neighbors at distance six

Lift each word of weight six to a vector $t$ of zeros and signs,
identifying $t$ with $-t$ for this count. For every $H$,
all entries of $Ht$ are even multiples of 3 with magnitude at most 6.
Since their squares sum to $36\cdot6$, exactly six have magnitude 6.
These correspond precisely to rows agreeing with $t$ or $-t$ on
its support. Including both orientations gives 12 such elements of
$S$ per block per line $\{t,-t\}$.

For each incidence with $x\in S$, negate the six signs of $x$ on the
support, obtaining $y$. Its reduction belongs to $C$, since $y-x$
is a multiple of $t$. It has full weight and is outside $S$ by the
minimum distance. Given $x,y$, their disagreement set and the signs
of $x$ on it recover the line of $t$. For fixed $y$, the six-sets
of disagreement for distinct $x$ must be disjoint. Otherwise those
two elements of $S$ would have distance less than 12. Thus at most
six incidences give any one $y$. Counting oriented words throughout,
$$
 12 f (A_6/2)\ \le\ 6(A_{36}-72 f).
$$
By (2),
$$
 (72+A_6)f \le 888+18A_6-A_9
             =18(72+A_6)-408-A_9 <18(72+A_6).
$$
Consequently $f\le17$. This argument applies to every family, regardless
of its ternary rank or its first block. Together with Theorem 1 it proves
Theorem 3.
