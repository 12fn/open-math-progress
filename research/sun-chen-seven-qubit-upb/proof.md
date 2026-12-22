# An eleven-state seven-qubit UPB with a sharp direction of communication

The array is [Sun and Chen, arXiv:2102.11553v1, p. 3, Eq. (3)](https://arxiv.org/pdf/2102.11553#page=3). See [README.md](README.md) for the source question and the quantifiers.

## Theorem

There exists a single faithful choice of the qubit bases in (3) for which, **on every bipartition**, perfect one-way discrimination is possible exactly in the direction from the larger block to the smaller. On $`1234\to567`$ the minimum message alphabet has size 18. Both the simultaneous positive and simultaneous negative direction statements hold throughout a nonempty open set. The smaller-sender impossibility alone holds generically.

For a different faithful choice, neither direction of one-way communication suffices on $`1234\mid567`$. This also persists on a nonempty open set.

For **every** faithful choice, on $`2346\mid157`$ there is an orthogonality-preserving projective measurement on $`2346`$ with a possible outcome leaving only labels from $`\{1,2,3,4\}`$, which can then be read perfectly on $`157`$. The claim about this particular measurement concerns a conclusive branch.

## 1. Conventions and data

Rows are numbered 1 through 11. A string of site numbers specifies a block. Each block is a single laboratory, with arbitrary joint operations, local ancillas and no entanglement shared across the cut. The input is one unknown member of the list. In a one-way protocol the sender sends a classical message and the receiver determines the label with certainty. There is no return message. All constructions here are finite. The impossibilities even allow general outcome spaces, as explained in §3.

In the following transcription the column $`c`$ supplies the second subscript. Thus $`-k`$ denotes $`a'_{k,c}`$ and $`k>0`$ denotes $`a_{k,c}`$.

```text
          1   2   3   4   5   6   7
     1    1   1   1   1   1   1   1
     2    1   2   2   2  -1   2   2
     3   -1   2   1   3   3   3   3
     4   -1   1   2   4   4   4  -3
     5    4  -1   5  -2   5  -3   5
     6    4  -1   1  -3   6  -2  -5
     7   -4   7  -2   7  -3  -1   7
     8   -4  -7  -2  -3   6   8  -1
     9    9  -7  -1  -4  -5  -8  -2
    10    9   7  -1  -7  -4  -2  -5
    11   -9  -2  -5  -1  -6  -4  -7
```

A faithful realization uses an orthonormal pair for each base symbol, with distinct unordered bases within each column. No accidental proportionalities or orthogonalities are then possible there. For our two examples the unordered bases are even distinct across columns and different from the computational basis. Store a vector $`u=(x,y)\ne0`$ for the positive symbol, and use $`u^\perp=(-\bar y,\bar x)`$ for its prime. Divide each vector by its norm for the physical state. All checks can use the unnormalized vectors. Neither zero patterns of outcomes nor exact decoding depend on rescaling individual inputs by nonzero numbers.

The first assignment is given below. Each entry lists the first subscript and the two coordinates. The same data and all scaling vectors are in [certificate.json](certificate.json).

| Site | Unprimed vectors |
|---|---|
|1| $`1\mapsto(2,7),\ 4\mapsto(2,3),\ 9\mapsto(1,8)`$ |
|2| $`1\mapsto(1,3),\ 2\mapsto(1,10),\ 7\mapsto(1,-1)`$ |
|3| $`1\mapsto(2,1),\ 2\mapsto(5,8),\ 5\mapsto(9,-10)`$ |
|4| $`1\mapsto(2,9),\ 2\mapsto(6,-1),\ 3\mapsto(5,1),\ 4\mapsto(1,5),\ 7\mapsto(7,-10)`$ |
|5| $`1\mapsto(1,-10),\ 3\mapsto(4,-1),\ 4\mapsto(9,4),\ 5\mapsto(9,-4),\ 6\mapsto(4,1)`$ |
|6| $`1\mapsto(6,-5),\ 2\mapsto(4,-5),\ 3\mapsto(7,3),\ 4\mapsto(3,2),\ 8\mapsto(7,-8)`$ |
|7| $`1\mapsto(8,1),\ 2\mapsto(3,-5),\ 3\mapsto(7,5),\ 5\mapsto(9,1),\ 7\mapsto(7,2)`$ |

The second assignment is specified in [obstruction.json](obstruction.json), in the same format. The entries and scaling factors in these files are exact integers. The axis list is in site order and keys are positive first subscripts. Each cut key lists the sender sites in increasing order.

### UPB verification

All rows are products. Every pair has exactly one column of opposite entries. For each real assignment, pairwise nonzero determinants and dot products of distinct base representatives certify faithfulness. For unextendibility consider any nonzero product of seven qubit vectors, including complex vectors. Each factor's orthogonal complement is a line. Thus a site can kill at most one signed-symbol class, and it can kill any chosen class. The global product is orthogonal to all rows exactly when the chosen classes cover the rows.

Here is the entire finite test. Start with the family containing only the empty set. At each site replace the family by all $`U\cup D`$ where $`U`$ is in the old family and $`D`$ is empty or one class at that site. Induction gives exactly the attainable unions, and the maximum final cardinality is 10. [check.py](check.py) forms the classes by testing perpendiculars against the actual vectors. [Basis.lean](lean/Basis.lean) instead branches on which site kills the first remaining row, deleting that site and class. Its soundness proof only needs that a site kills at most one class. This establishes the UPB property for the original seven parties and, by invariance of the classes, for every faithful assignment. No unextendibility after merging parties is needed.

## 2. The protocol

Let $`a_i,b_i`$ be the unnormalized products on the two sides, with sender first. Inner products are conjugate-linear in the first variable. For each four-site sender $`S`$ use the positive integers $`w_i`$ at `weights[S]` in the first certificate. Define
```math
G_{ij}=w_i w_j\langle a_i,a_j\rangle,\qquad
B_{ij}=\langle b_i,b_j\rangle,\qquad
d_i=G_{ii}-\sum_{j\ne i}|G_{ij}|.
```
The finite assertion is $`d_i>0`$ for every row on all 35 choices. Also $`G_{ij} B_{ij}=0`$ for $`i\ne j`$. The checker expands tensors in the computational basis, computes the Gram entries, debits the two incident diagonals for each pair, and reconstructs the whole matrix from the outcomes below. [Verify.lean](lean/Verify.lean) multiplies local overlaps and checks the inequalities directly.

For example, for $`1234`$ the weights are
$`(1,1,1,1,2,19,3,5,15,7,1)`$. The first diagonal is $`225250`$. The only nonzero off-diagonals in that row, at labels $`2,7,8`$, are $`88722,-40128,-75680`$, leaving $`20720`$. Even this one label can trigger several messages.

Make a matrix $`Y`$ with eleven columns. Include a singleton row $`\sqrt{d_i}\,e_i^T`$ for each $`i`$. For each $`i<j`$ with $`G_{ij}\ne0`$ include the row
```math
\sqrt{|G_{ij}|}\left(e_i^T+\frac{G_{ij}}{|G_{ij}|}e_j^T\right).
```
The off-diagonals of $`Y^*Y`$ agree with $`G`$ by the corresponding pair row, and the diagonal sums agree by construction. Thus $`Y^*Y=G`$. This is an application of the overlapping-clique Gram criterion of [Kribs, Mintah, Nathanson and Pereira, Corollary 1](https://arxiv.org/pdf/2305.10153#page=6). Here is the implementation argument in full.

Write $`y_i`$ for column $`i`$ of $`Y`$. On the sender input span $`H_0`$ set
```math
V\left(\sum_i z_i w_i a_i\right)=\sum_i z_i y_i .
```
Both squared norms equal $`z^*Gz`$, so relations go to zero, the map is well-defined, and it is a linear isometry. If $`P`$ projects onto $`H_0`$, the effects $`(VP)^*|\omega\rangle\langle\omega|(VP)`$ sum to $`P`$. Add $`I-P`$, which has probability zero on the promise. The input $`a_i/\|a_i\|`$ gives coordinate amplitudes $`y_i/(w_i\|a_i\|)`$. In particular no label-dependent preprocessing or probabilistic filtering by the weights is needed.

A singleton names the answer. A pair leaves two orthogonal receiver vectors by $`G_{ij}B_{ij}=0`$. After receiving the outcome the receiver can measure the two normalized ray projections and the orthogonal remainder. Outcomes outside the promised support may be assigned arbitrary answers. This proves exact, deterministic one-way discrimination.

For any five- or six-site sender first apply this measurement to any four of its sites. For a surviving pair, the unique separating site lies among the other three. If that site is now held by the sender, the sender measures the orthogonal pair there and sends the label. Otherwise the sender sends the pair as before. The sender can finish all of its operations before communicating. This proves the positive direction on all $`35+21+7=63`$ cuts, using one assignment. Each cut has its own protocol.

The strict inequalities persist on an open neighborhood of the assignment, simultaneously for the finite list of cuts. The displayed pair formula works for complex perturbations. Faithfulness is open as well.

## 3. Necessary conditions for a one-way protocol

For any cut, a one-way protocol on product inputs reduces to a sender POVM $`(E_t)`$ and a receiver decision conditional on $`t`$. Local operations before or after the message can be composed on their respective sides, since the sender obtains no feedback. Independent local ancillas can be absorbed into the effects. Shared randomness cannot help with zero error on a finite set, since almost every random seed must then work for all labels.

Write $`A_{ij}=\langle a_i,a_j\rangle`$ without weights. A message has active set
```math
T_t=\{i:\langle a_i,E_t a_i\rangle>0\}.
```
Positivity implies $`E_t a_j=0`$ for every inactive $`j`$, by taking the positive square root. Active labels must be pairwise orthogonal on the receiver. Indeed the receiver retains $`b_i`$ up to normalization since the input is a product. The decision effect for label $`i`$ has eigenvalue one on its normalized vector and zero on each other active vector, as follows by positivity of the effect and its complement. These eigenspaces are orthogonal.

The same reduction suffices for an arbitrary measurable message space. Dominate the sender POVM by its finite trace measure, and take the scalar Radon–Nikodym derivatives of its matrix entries. This gives a positive matrix density almost everywhere, since positivity can be tested on a countable dense set, and the integral is identity. The conditional error probability times the label's density is nonnegative with integral zero for each label. Outside one null set, all labels with positive density therefore require perfect conditional decoding. Partition by their active subset and integrate the POVM over each part. This gives finitely many effects with pairwise receiver-orthogonal active sets, sufficient for the same task. This argument uses only finite-dimensional input spaces. All lower bounds below already apply after this reduction.

### An exact message count and the partition issue

Put an edge between $`i,j`$ when $`i\ne j`$ and $`A_{ij}\ne0`$. Because exactly one site separates each pair, the edges are exactly the pairs orthogonal on the receiver. Hence each active set is a clique. Each edge must occur together in some message since
```math
A_{ij}=\sum_t \langle a_i,E_t a_j\rangle.
```
On $`1234\to567`$ the graph is triangle-free with 18 edges. Thus any message covers at most one edge, so at least 18 are necessary. For the first assignment use one message per pair row of §2. Merge each singleton into any incident edge, possible by connectedness. The extra null outcome can also be merged arbitrarily. The receiver still sees only an orthogonal pair. Thus 18 messages suffice. In particular a single projective measurement of the bare 16-dimensional sender, followed by classical processing of its outcome, cannot do this job. Each nonzero projector consumes at least one dimension and any random choice of a message after a given projector must allow decoding all labels active on that projector.

For every $`3\mid4`$ and $`2\mid5`$ cut, the graphs of **nonorthogonality** on both blocks are connected. The check starts from row 1 and repeatedly adds all its current set's neighbors. A disjoint nonempty partition with local orthogonality across it would disconnect the corresponding graph. This verifies the absence of such a partition for every faithful assignment, because the zero patterns are fixed. The inference immediately after (B1) in [Sun–Chen Appendix B](https://arxiv.org/pdf/2102.11553#page=13), and likewise the partition step in the graph proof, need not hold for ordinary LOCC. Label sets for different messages can overlap. The successful assignment on all $`2\mid5`$ cuts is therefore also a counterexample to Theorem 3 as a general LOCC assertion about (3).

## 4. Why the smaller block cannot send first in a one-way protocol

Fix a smaller sender $`S`$ of size 1, 2 or 3, let $`D=2^{|S|}`$, and use the unscaled $`a_i\in\mathbb C^D`$. Fix an anchor label $`r`$. Call $`T`$ allowed if it contains $`r`$ and all its distinct pairs are orthogonal on the receiver. For each inclusion-maximal allowed $`T`$ put
```math
L_T=\{x\in\mathbb C^D:\langle a_j,x\rangle=0\text{ for every }j\notin T\}.
```
A necessary condition is
```math
a_r\in\sum_T L_T.\qquad\text{(1)}
```
Indeed $`a_r=\sum_t E_t a_r`$. Terms with $`r`$ inactive vanish. For every other term extend the active set to a maximal allowed $`T`$. If $`j\notin T`$, then $`\langle a_j,E_t a_r\rangle=\langle E_t a_j,a_r\rangle=0`$. Grouping terms proves (1).

### Direct exact refutation

[direction.json](direction.json) gives, for each of the 63 smaller senders, a one-based $`r`$ and an integer vector $`v`$ in lexicographic computational order. The checked properties are
```math
\langle a_r,v\rangle\ne0,\qquad
v\in\mathrm{span}\,\{a_j:j\notin T\}
\quad\text{for every allowed }T .
```
These put $`v`$ perpendicular to the right-hand side of (1), a contradiction. The checker enumerates all subsets of labels receiver-orthogonal to $`r`$, adjoins $`r`$, and keeps precisely those with pairwise orthogonality. It tests membership by orthogonalizing the excluded vectors over the integers. Each step on $`x`$ with nonzero orthogonal direction $`u`$ uses
$`\langle u,u\rangle x-\langle u,x\rangle u`$, removing a common integer divisor if present. This is a nonzero scalar times orthogonal projection onto $`u^\perp`$. A zero residual is therefore a valid span certificate. All vectors in this calculation are real and the resulting relations also hold over $`\mathbb C`$.

### Generic version

In (1) write one variable $`x_T`$ of length $`D`$ per maximal allowed set. Form the homogeneous system
```math
\sum_T x_T+\lambda a_r=0,\qquad
a_j^*x_T=0\quad(j\notin T).
\qquad\text{(2)}
```
The columns include the column of $`\lambda`$. Full column rank excludes (1) since a solution to (1) gives a solution of (2) with $`\lambda=-1`$.

For each smaller sender the indicated anchor gives full column rank at the first assignment. The Python check constructs the columns in (2) and reduces them in sequence modulo $`1000003`$, removing the earlier pivot coordinates and selecting a fresh unit pivot. A full set of pivots gives a nonzero maximal minor modulo that integer, hence also in characteristic zero. Independently, [Direction.lean](lean/Direction.lean) checks primality and works over that field by computing a basis for each $`L_T`$ and testing their concatenation together with $`a_r`$ for independence. To intersect the current space with a linear equation $`f=0`$, keep the basis if $`f`$ vanishes on it. Otherwise choose a pivot $`p`$ with $`f(p)\ne0`$, drop it, keep $`q`$ if $`f(q)=0`$ and replace each other $`q`$ by $`f(p)q-f(q)p`$. The resulting vectors are independent by their respective old $`q`$ coordinates, and the dimension drops by exactly one. This proves correctness both for extracting the bases and for testing independence by the number of independent equations. Independence of the concatenation is exactly trivial kernel in (2).

For clarity, the parameter space takes one freely variable nonzero vector in $`\mathbb C^2`$ per base symbol, with priming as in §1, restricted to faithful choices. This is a real open set. Its allowed sets are fixed. The matrices in (2) have polynomial entries in real and imaginary coordinates. For each cut take a full minor nonzero at the first assignment. The product over cuts of their squared moduli is a real polynomial nonzero there. Outside its zero set, every cut still excludes the smaller sender. A nonzero real polynomial vanishes on no open ball, as one sees by applying the univariate root bound successively on a box, so this gives a dense open subset. The exceptional set also has Lebesgue measure zero by induction on the number of variables, slicing in one variable away from the common zero set of its coefficients and using Fubini. These are the meanings of generic used here. Normalizing the input representatives or changing their phases leaves the spaces and the rank criterion invariant. In particular the generic exclusion and the simultaneous positive protocol hold together in an open neighborhood of the first assignment.

## 5. An obstruction in both directions on one fixed cut

Take the second assignment. For either proposed sender put
$`p_i(t)=\sqrt{\langle a_i,E_t a_i\rangle}`$ using unnormalized vectors. Then
```math
\sum_t p_i(t)^2=A_{ii},\qquad
|A_{ij}|\le\sum_t p_i(t)p_j(t)
```
by completeness, triangle inequality and Cauchy–Schwarz for the positive square root of each effect. For $`B_{ij}\ne0`$ with $`i\ne j`$, $`p_i(t)p_j(t)=0`$.

Consider four distinct labels $`a,b,c,d`$ such that $`B_{ad}`$ and $`B_{bc}`$ are nonzero. Suppressing $`t`$, we have
```math
2(p_a p_b+p_a p_c+p_b p_d+p_c p_d)
\le p_a^2+p_b^2+p_c^2+p_d^2 .
```
Indeed $`2(p_a+p_d)(p_b+p_c)\le(p_a+p_d)^2+(p_b+p_c)^2`$, and the two within-pair products vanish. Summing gives the necessary inequality
```math
2(|A_{ab}|+|A_{ac}|+|A_{bd}|+|A_{cd}|)
\le A_{aa}+A_{bb}+A_{cc}+A_{dd}.\qquad\text{(3)}
```

| Sender | Receiver | Ordered labels $`(a,b,c,d)`$ |
|---|---|---|
|1234|567|$`(1,2,8,9)`$|
|567|1234|$`(1,3,4,8)`$|

On each line the two required receiver overlaps are nonzero and the reverse **strict** inequality holds. [Obstruction.lean](lean/Obstruction.lean) verifies (3) from the probability conditions and checks these violations. Independently the Python checker finds a four-cycle of nonzero sender overlaps on the indicated labels, checks the two receiver conditions and the strict trace inequality, and also verifies $`4|A_{ij}|^2>A_{ii}A_{jj}`$ for each cycle edge. Thus even separately normalizing each sender vector would give a strict violation. The conditions persist under small perturbations. This proves actual dependence of one-way feasibility on the choice of rays, on the same cut with the same orthogonality pattern. It gives no two-way lower bound.

## 6. What holds without choosing the bases

On $`2346`$, the eight row restrictions in the following order are always independent for faithful choices.
```math
(1,4),\ (9,10),\ (6,8),\ (2,3).
```
To see this, in a list of products $`u_j\otimes z_j`$ suppose the first pair shares one ray of $`u`$, which none of the remaining rows shares. If the two first tails are independent and the remaining tails are independent among themselves, the whole list is independent. Apply a covector killing precisely that ray in the first qubit to a relation. All the later coefficients vanish, then so do the first two.

Use the following pivots in order, deleting the pivot column and its two rows on descending to the next step.

| Rows | Pivot column | Shared entry | Column where the tails differ |
|---|---|---|---|
|1,4|2|$`1`$|3|
|9,10|3|$`-1`$|4|
|6,8|4|$`-3`$|6|
|2,3|base case| |6|

In the last column the final pair has distinct rays. In each pivot step the shared entry occurs only on the indicated pair among the remaining eight-list rows. Differing factor rays imply nonproportional nonzero product tails, as follows for instance by applying a covector killing only one of the two factors. Thus induction gives the asserted rank lower bound. [rank.json](rank.json) records the order and pivot data.

The sender vectors with labels 5 through 11 span a space $`W`$ of dimension at most seven. For $`P`$ the projection onto $`W^\perp`$, $`P a_i\ne0`$ for some $`i`$ by the rank bound. The outcome $`P`$ of $`\{P,I-P\}`$ leaves at most labels 1 through 4. Their receiver factors on $`157`$ are pairwise orthogonal. Column 1 separates $`\{1,2\}`$ from $`\{3,4\}`$, column 5 separates 1 from 2, and column 7 separates 3 from 4. Hence that outcome preserves orthogonality and the receiver can finish. The complementary outcome also preserves orthogonality because its cross terms are the original cross terms minus those of $`P`$. If elimination on a possible branch suffices for local reducibility, this already excludes strong nonlocality for every faithful assignment under that convention. There is no assertion that $`I-P`$ eliminates a label. The perfect protocol in §2 has no dependence on this convention.

