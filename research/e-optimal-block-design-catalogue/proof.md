# The realization spectrum for eight settings in Morgan's catalogue

## Statement

Use the model and normalization of [Morgan, §§1–2, 5 and Appendix B](https://webspace.maths.qmul.ac.uk/l.h.soicher/designtheory.org/library/preprints/T05-476.pdf). Treatments are numbered from 0. An information class identifies matrices by simultaneous permutation of treatment rows and columns. Write $G_i$ for the discrepancy specified by ID $i$ in the [graph file](https://webspace.maths.qmul.ac.uk/l.h.soicher/designtheory.org/database/v-q-graph/) for that $v,q$, after any prescribed complementation. Throughout, $v\mid bk$, $r=bk/v$ and
```math
r(k-1)=\lambda(v-1)+q,\qquad 0\le q<v-1.
```
The verified CSV index gives the first-count certificate for each class. A fragment after a compressed filename identifies the XML record. Pair histograms use count × frequency. The following classification counts information classes, allowing repeated blocks. Every base realization given here has distinct blocks.

**Theorem 1.** For $v=10,q=6,k=5$, the possible positive $b$ are $12+18j$, $j\ge0$. The complete lists of E-optimal information classes are cumulative.

| First b | IDs added | Total |
|---:|---|---:|
|12|1, 2, 5, 6, 24, 27, 31, 37|8|
|30|all remaining IDs from 1 through 89 except 38–44, 52, 63|80|
|48|40, 41, 42, 43, 44, 52, 63|87|
|66|39|88|
|84|38|89|

All 89 persist thereafter. At 30 there are simple representatives of **all 80**, including the 67 classes previously represented.

**Theorem 2.** At each following row, the indicated list is complete for every $b=b_0+pj$, $j\ge0$. These are exactly the admissible counts where an E-best discrepancy is realizable.

| v | q | k | first $b_0$ | period $p$ | IDs | base $r$ | base $\lambda$ | base pair count × frequency |
|---:|---:|---:|---:|---:|---|---:|---:|---|
|12|2|5|120|132|1|50|18|18 × 54, 19 × 12|
|12|2|5|120|132|2|50|18|17 × 2, 18 × 50, 19 × 14|
|13|4|5|65|39|1|25|8|7 × 14, 8 × 24, 9 × 40|
|14|3|5|84|182|1|30|9|8 × 27, 9 × 16, 10 × 48|
|14|3|6|56|91|1|24|9|8 × 27, 9 × 16, 10 × 48|
|14|3|7|40|26|1|20|9|8 × 27, 9 × 16, 10 × 48|
|14|5|6|63|91|1|27|10|9 × 10, 10 × 36, 11 × 45|
|14|5|7|58|26|1|29|13|12 × 10, 13 × 36, 14 × 45|

The two 12-treatment lines describe the same setting. At smaller admissible counts we exclude attainment of the spectral bound only. Throughout both theorems the optimal least contrast eigenvalue at attainment is
```math
(v\lambda+q-e)/k,\quad e=\sqrt3\ \text{for }(12,2),\quad e=1\ \text{otherwise}.
```

## Reduction to a finite graph problem

Let $N$ count occurrences of each treatment in each block, $r_i$ its row sums, and $C=\operatorname{diag}(r_i)-NN^t/k$. Under the additive fixed block model this is the information matrix after eliminating block effects. E maximizes the minimum Rayleigh quotient on $\mathbf1^\perp$, with disconnected designs scoring zero. The row sums of $C$ vanish.

In a binary equireplicate design define $D$ to have diagonal zero and $D_{ij}=(NN^t)_{ij}-\lambda$ off the diagonal. Its row sums are $q$, and
```math
kC=(v\lambda+q)I-\lambda J-D.
```
Hence classes correspond bijectively to realized discrepancies modulo permutations. The graph problem minimizes the largest contrast eigenvalue of $D$ over **all** hollow symmetric integer matrices of row sum $q$, even those without a design. Call a minimizer E-best.

Unequal replication gives a row with $r_i\le r-1$, so $kC_{ii}\le(r-1)(k-1)$. With equal replication but nonbinary entries, some row has sum of squares at least $r+2$, so $kC_{ii}\le r(k-1)-2$. Since $k\ge3$, the latter bound covers both. Test with $e_i-\mathbf1/v$ to bound the competitor's score times $k$ by $v(r(k-1)-2)/(v-1)$. The difference from the proposed optimum times $k$, in favor of the optimum, is
```math
(2v-q)/(v-1)-e>0
```
in all cases, even replacing $\sqrt3$ by $26/15$. Thus when any E-best discrepancy is realized, all optimal designs are binary and equireplicate and realize E-best discrepancies. This proves the needed strict version of the comparison in Morgan's Appendix B for every extension too.

## Exact re-enumeration of the graphs

The following finite proof uses `spectrum.py` and the spectral part of `check.py`. This rechecks the relevant entries of Morgan's Table 1. The archive supplies labels and comparison matrices, which are stored in `targets.json`. No pruning depends on a catalogue count, guessed entry range or numerical eigensolver.

Take $t=a/d=26/15$ for 12 treatments and $1/1$ elsewhere. The test for largest contrast eigenvalue at most $t$ is
```math
M=vaI-vdD+(dq-a)J\succeq0.
```
Indeed it vanishes on the constant vector and has the required restriction. Put $c=dq-a$. Its diagonal is $va+c$, so two-point minors give
```math
-\lfloor a/d\rfloor\le D_{ij}\le\lfloor(va+2c)/(vd)\rfloor.
```
This finite interval in particular allows negative discrepancies.

Build the strict upper triangle in row order, reflecting each entry. For the remaining indices keep the Schur complement as a positive scalar multiple of
$uM_{\rm remaining}+F$, initially $u=1,F=0$. Its diagonal is known. Reject a negative diagonal. With first diagonal $P$, each off-diagonal in its row has form $uc+F_{0j}-uvdD_{h,h+j}$ in local coordinates starting at index $h$. Its absolute value must be at most $\lfloor\sqrt{P(u(va+c)+F_{jj})}\rfloor$. Intersect this constraint with the initial interval. Try every integer, requiring the remaining row sum to lie between sums of remaining lower and upper bounds and equality at row end. For a positive pivot and actual off-diagonal vector $p$, update
```math
u'=Pu,\qquad F'=P F_{\rm tail}-pp^t.
```
A common positive gcd may be cancelled. This is precisely elimination by completing a square. If $P=0$ all those off-diagonals are forced zero by the same bounds, so delete the pivot without changing the tail. Thus every leaf passes an exact PSD test.

It suffices to retain at least one labeling in each orbit. Consider the lexicographically first upper triangle in an orbit.

* Future vertices with identical columns on the completed rows must appear in nondecreasing order of current entries. Swapping a violating pair would improve this word. The nested group keys record precisely these prefixes.
* After completing row $h$, compare each $`i<h`$ for which rows $i,h$ agree before column $i$. Transposing them preserves all earlier rows. In row $i$, column $h$ is unchanged. On the other columns after $i$, the old entries must be lexicographically at most the corresponding row $h$ entries. The checker rejects exactly such strict improvements.

For comparison, `canonical` independently computes a minimal word. Keep ordered cells of remaining vertices tied on all fixed rows, initially one cell. Branch on each choice from the first cell, then split each cell in increasing order by its entry to the chosen vertex. This is necessary for minimality by the same swap argument, and induction gives the minimum among all labelings. Identical branches related by swapping two vertices having equal entries to every other vertex may be dropped. A prefix worse than the best already attained may also be dropped. Equality of the resulting words is equivalent to isomorphism since each word encodes a relabeling of the entire matrix.

| $v,q$ | leaves | distinct words | catalogue IDs |
|---|---:|---:|---|
|10,6|284|89|1–89|
|12,2|16|2|1, 2|
|13,4|2|1|1|
|14,3|2|1|1|
|14,5|2|1|1|

The checker requires set equality and distinct catalogue words. The stored matrices were made from the graph files as follows, and `check.py --source` repeats this. XML edges are size-two blocks with multiplicity. If the individual note specifies an $m$-complement, the off-diagonal is $m$ minus that multiplicity, otherwise it is the multiplicity. This includes the 1-complements for both signed 14-treatment G1s. Later records outside the E-best portion of a file are unnecessary because the search is independent.

To check equality at the threshold, remove the factor $x-q$ for the constant vector from each characteristic polynomial. At $t=1$ the remainder always has factor $x-1$. For 12 treatments it has factor $(x^2-3)^2$, and after division the monic quotient has all coefficients nonnegative under $x=y+17/10$. Thus it has no root above $`17/10<\sqrt3<26/15`$. The checker uses the exact Faddeev–LeVerrier recurrence. Indeed in $\det(I-zD)=\sum c_j z^j$, logarithmic differentiation using the eigenvalues gives $j c_j=-\sum_{i=1}^j c_{j-i}\operatorname{tr}(D^i)$, with $c_0=1$. The matrices accumulated after adding $c_jI$ are $\sum_{i=0}^j c_{j-i}D^i$. These coefficients in descending order give $\det(xI-D)$. Integer polynomial division and the binomial theorem suffice for the remaining tests. Every survivor therefore has precisely the claimed score and every omitted matrix is worse.

## Realizations

All constructive data are finite lists of subsets. In the certificate collection each filename gives $v,q,k,b$ and G number, or the BIBD parameters $v,k$. Each JSON value is the list of blocks. The eight realizations at 12 blocks for ten treatments are taken directly from the corresponding DTRS XML. Their incidence rows are in `lean/Designs.lean`, and the verifier reads them from there. The independent verifier reads the target matrices, then sets bit $h$ of treatment row $i$ exactly when block $h$ contains $i$. It checks the number and sizes of blocks, range, binarity, distinctness, row weights, and every row intersection against $\lambda+D_{ij}$. Distinctness is waived only in rechecking the original 67-design archive, which needs the downloaded files and the option `--source`. Its set of IDs is verified to be the complement of the 13 questions and nine exclusions. The resulting $NN^t$ proves the assertions entry by entry. The frequencies in Theorem 2 summarize these checks. In particular the three $q=3$ layouts have the same labeled off-diagonal counts, even though their diagonal counts differ.

An initial computer search found the seven G1 lists in Theorem 2 and the 13 witnesses for the outstanding ten-treatment graphs. All 20 were checked directly. We separately generated the entire ten-treatment list from 30 on, 12-treatment G2, and the balanced increments. For reproducibility the ten-treatment discovery variables $x_T,y_T$ select $`\{0\}\cup T`$ and its complement respectively for four-subsets $T$ of the other nine treatments. They are independent bits. Each orientation sums to $r=b/2$, and the sums of each orientation over sets containing $i$ both equal $\lambda+D_{0i}$, by replication and concurrence with 0. For $i,j\ne0$ distinct, inclusion-exclusion on the second orientation gives
```math
\sum_{T\supseteq\{i,j\}}(x_T+y_T)
=3\lambda-r+D_{0i}+D_{0j}+D_{ij}.
```
These are discovery aids only. The certificate verification neither uses the transformed system nor depends on a solver status.

## Obstructions

For a treatment subset $S$ of size $s$, let $x_h$ count its members in block $h$. For any nonnegative integer $a$,
```math
\sum_{\{i,j\}\subset S}(\lambda+D_{ij})=\sum_h {x_h\choose 2}
\ \ge\ a r s-b{a+1\choose 2}. \tag{1}
```
This is the subset-counting method of Morgan's Appendix B. Indeed the difference per block from $a x_h-\binom{a+1}2$ is $(x_h-a)(x_h-a-1)/2\ge0$, and $\sum x_h=rs$. This argument allows repeated blocks.

At $b=30$ take $s=5,a=2$. The lower bound is 60. Here are independently checkable obstructions using the original labels.

| ID | S | pair sum |
|---:|---|---:|
|38|0 1 2 3 4|50|
|39|0 6 7 8 9|54|
|40|0 1 7 8 9|58|
|41|0 1 7 8 9|58|
|42|0 3 4 5 6|57|
|43|0 1 7 8 9|58|
|44|0 1 7 8 9|56|
|52|0 6 7 8 9|58|
|63|0 2 5 6 7|59|

Increasing $b$ by 18 adds 40 to the left side and 36 to the right for these subsets. Thus G38 and G39 still fail at 48, and G38 still fails at 66. The positive certificates take care of every other case at these counts after extension.

At $b=12$, test (1) for every subset of sizes 2 through 5 with $a=\lfloor s/2\rfloor$. This excludes 75 matrices. Beyond the eight archived successes, just G3, G4, G21, G30, G32 and G33 survive. The standalone exhaustive test in `small.py` rules out these six as follows.

Each of the ten treatment rows must be a weight-six binary word of length 12. Index all $\binom{12}6=924$ possibilities. Recursively choose rows in treatment order, retaining for every later row exactly those possibilities whose dot products with rows already chosen are $2+D_{ij}$. This uses a bit per possible word. We may sort the columns in descending lexicographic order from treatment 0 downwards. Within any run of columns equal on earlier rows, the next row must have all its ones first. Using low bit for column zero, the possible starts of runs are initially just bit zero. For row word $y$, every one with a preceding zero must be at a run start. These positions are the set bits of $y$ AND the bitwise complement of $2y$. After the choice, add all positions where $y$ differs from $2y$ to the start set, ignoring bits above column 11. This exactly splits runs at adjacent changes. No valid design is lost, since its sorted column permutation is admitted. None of the six reaches depth ten. Even ignoring the final column-size condition therefore suffices.

The smaller admissible counts in Theorem 2 also fail (1). Use the initial $s$ labels beginning at 0 and $a=\lfloor rs/b\rfloor$.

| v | q | k | b | s | pair sum | required |
|---:|---:|---:|---:|---:|---:|---:|
|13|4|5|26|5|20|24|
|14|3|7|14|6|30|42|
|14|5|7|6|5|0|12|
|14|5|7|32|5|60|64|

## Why the infinite lists follow

Differences $h$ of admissible block counts at fixed $v,k,q$ satisfy $v\mid hk$ and $(v-1)\mid (hk/v)(k-1)$. Conversely adding such an $h$ preserves the conditions whenever the resulting count is positive. The differences form the subgroup $p\mathbb Z$, with
```math
p=\frac{v}{\gcd(v,k)}\,
\frac{v-1}{\gcd(v-1,(k/\gcd(v,k))(k-1))}.
```
This follows by first writing $h$ as a multiple of $v/\gcd(v,k)$ and imposing the second divisibility on the multiplier. The resulting progressions give the earlier cases just listed and no others. In particular Morgan's reference to 65 at 13 treatments is interpreted as the first count attaining the E-best target, since 26 already satisfies the arithmetic conditions.

| v | k | p | added replication | added pair count |
|---:|---:|---:|---:|---:|
|10|5|18|9|4|
|12|5|132|55|20|
|13|5|39|15|5|
|14|5|182|65|20|
|14|6|91|39|15|
|14|7|26|13|6|

For each line the certificate is a BIBD with precisely these increments. Concatenating $j$ copies to a base design adds $j$ times each increment, so the discrepancy is unchanged. By the strict comparison above, the resulting design is optimal in the full class. This proves the extension here directly and implements [Morgan's Lemma 6](https://webspace.maths.qmul.ac.uk/l.h.soicher/designtheory.org/library/preprints/T05-476.pdf#page=11). Repeated blocks are allowed in this argument. Once a class appears it persists, while the spectral enumeration prevents unlisted classes. This completes both proofs.
