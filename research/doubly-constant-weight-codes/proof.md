# Optimal two-pair codes of odd lengths

**Theorem.** Let $`v,s`$ be positive odd integers with $`v\le s\le 2v-1`$. Then
```math
T(2,v;2,s;6)=
\begin{cases}
6 & (v,s)=(5,7),\\
\lfloor s(v-1)/4\rfloor & \text{otherwise}.
\end{cases}
```

The direct finite proof in Section 2 covers the 16 first lengths listed in [Wang, Wei, Shangguan and Ge, arXiv:1512.08220v1, Theorem 6.13](https://arxiv.org/pdf/1512.08220v1#page=15), together with 61 and 63, which that paper does not prove. The induction in Sections 4 and 5 covers every length, including 167, which no lemma there covers. The README explains these gaps. In particular the induction does not assume that the case list or the auxiliary tables in that article are correct.

## 1. Supports and upper bound

Use the [definitions in §II](https://arxiv.org/pdf/1512.08220v1#page=2). The coordinates are the disjoint union of $`V`$ and $`S`$, of sizes $`v,s`$. A word is the binary indicator of a support $`\{a,b;i,j\}`$ with two distinct elements in each part. We number each part starting at zero. A code is a set of words with all distinct words at Hamming distance at least six. The maximum cardinality is $`T`$.

For two supports the number of unequal coordinates is eight minus twice their intersection size. Thus the condition on a list is exactly that no unordered coordinate pair occurs twice, counting the two internal pairs and four cross pairs in each support. This also excludes duplicate words. The same criterion describes a monogamous four-cycle packing in the complete bipartite graph, with the two internal pairs as diagonals.

Fix $`i\in S`$. Words using $`i`$ have disjoint two-element subsets in $`V`$, since a common element would repeat a cross pair. Thus their number $`d_i`$ is at most $`(v-1)/2`$. For $`M`$ words,
```math
2M=\sum_{i\in S} d_i\le s(v-1)/2.
```
Taking the integer part proves the bound of Lemma 6.1. At equality in the rounded bound the sum of the deficiencies from $`(v-1)/2`$ is zero for $`v\equiv1\pmod4`$ and one for $`v\equiv3\pmod4`$. These are exactly the row-plus-column requirements of SAS and SAS* in Propositions 6.2–6.3, after choosing either orientation for each cell.

## 2. Developing the finite witnesses

A file named by $`v,s`$ in the **bases** collection starts with three integers $`g,w,t`$. The first $`v-w=gp`$ coordinates of $`V`$ are split into consecutive layers of length $`g`$. The first $`s-t=gq`$ coordinates of $`S`$ are split likewise. The same generator adds one modulo $`g`$ within every layer and fixes all remaining coordinates. The two tails form a hole of sizes $`w,t`$. Each subsequent line is one support, called a base word. Take all $`g`$ simultaneous translates of each line. On the tails alone add the recursively decoded code of lengths $`w,t`$, offsetting its two parts by $`gp,gq`$. If $`t(w-1)<4`$, add nothing. This includes the empty hole $`(0,0)`$. For $`g=1`$ the instructions simply give the input supports when the hole is empty.

Here are sufficient conditions, with $`b`$ base words.

1. Each base word has the prescribed weights and at most one tail coordinate.
2. Across all the translates of the base words no pair occurs twice.
3. The hole code satisfies the pair condition and has $`\lfloor t(w-1)/4\rfloor`$ words, and
   ```math
   gb+\lfloor t(w-1)/4\rfloor=\lfloor s(v-1)/4\rfloor .
   ```

Indeed no translated word has an entirely internal hole pair. The union therefore obeys the pair criterion and has the claimed size. All nonempty recursive calls decrease the first length. Empty codes used here have target zero. This proves the construction by induction.

For example the header for $`(23,23)`$ is $`(5,3,3)`$. Its first line $`(16,21;17,1)`$ shifts once to $`(17,21;18,2)`$. There are 25 base words and one word in the hole, giving $`5\cdot25+1=126`$.

**Difference check.** There is also a way to prove condition 2 without expanding. Take both directions of each internal pair and direct every cross pair from $`V`$ to $`S`$. Keep the type VV, SS or VS. For two moving coordinates keep their ordered layers and the second phase minus the first modulo $`g`$. For exactly one moving coordinate keep its layer, which endpoint it is, and the other coordinate. If these records are all distinct among all the directed base pairs, two equal translated directed pairs must have arisen from the very same directed base pair, by invariance. Then the moving endpoint forces the shifts equal modulo $`g`$. This proves the assertion, including the possible obstruction of a half-turn reversing an internal pair. The Lean proof uses this test with arithmetic encodings of the records. Only invariance is needed for soundness.

**Finite verification.** The independent raw checker `audit.py` constructs the actual permutation, tracks all six unordered pairs under its powers, checks the counts and the availability of the smaller codes, and checks exact parameter coverage. The separate `check.py` works directly on expanded supports. In particular, after offsetting the second part by $`v`$, it inserts the six two-subsets of each sorted line into a fresh set per parameter, failing on any duplicate. It checks the two ranges, unequal endpoints and the two inequalities defining the floor. Neither verifier calls the search engine.

The finite input consists of every odd $`3\le v\le79`$ and admissible odd $`s`$, other than $`(5,7)`$, plus the three rows $`165,175,191`$. The count is $`\sum_{j=2}^{40}j-1=818`$, plus $`83+88+96=267`$. The check succeeds. At $`v=1`$ the empty code suffices. In particular, all 638 cases with first length in $`\{23,27,31,35,39,45,47,53,55,57,59,61,63,65,67,165,175,191\}`$ have nontrivial top-level development, with four or eight moving layers in the first part. The Lean theorem covers these 638 cases independently of the recursion below.

## 3. The genuine exception

The value six is known from [Lemma 6.7 and Table I](https://arxiv.org/pdf/1512.08220v1#page=13), crediting Agrell, Vardy and Zeger for the upper bound. The six lines in `five-seven.txt` are Table I with the second coordinates reduced by five. They pass the same pair test.

Suppose there were seven words. Each of the seven second coordinates occurs twice by the incidence bound. The seven different first pairs form a simple graph on five vertices. Each vertex has degree at most three, since the incident words need disjoint second pairs. The degree sum is 14, hence the degrees are $`3,3,3,3,2`$. Its complement has edges $`oa,ob,cd`$ after relabeling. On the seven first pairs form an auxiliary graph by joining the two words using each second coordinate. It is simple by uniqueness of second pairs, is 2-regular and joins only disjoint first pairs. But $`ab`$ has only the possible neighbors $`oc,od`$, $`ac`$ only $`od,bd`$, and $`bc`$ only $`od,ad`$. These force three neighbors of $`od`$, a contradiction. The checker also enumerates the seven-edge subsets and tests this forced-degree obstruction.

## 4. Frame ingredients for a uniform induction

We use the weighting and filling ideas of [Constructions 6.4 and 6.6](https://arxiv.org/pdf/1512.08220v1#page=12). The proof is included to specify exactly how one deficiency is handled.

A local frame on $`k`$ labels assigns two V coordinates and either two or four S coordinates to each label. Its words obey the pair criterion. No pair in a word has the same label at both endpoints. Every cross pair of different labels occurs exactly once. These conditions give the paper's skew frame-resolvable square after orienting cells arbitrarily.

For $`5\le k\le10`$ and $`0\le a\le k`$, the file `frames/k-a` gives such a frame, with the first $`a`$ labels getting four S coordinates. Within each part the coordinates are numbered consecutively by label. The standalone frame check in `audit.py` checks the endpoints, forbidden internal pairs, all pair multiplicities, and the exact cross-pair set. It passes for all $`6+7+8+9+10+11=51`$ inputs. Each has $`(k+a)(k-1)`$ words by cross-pair counting.

For sizes 5 through 9 we use the data in Lemmas 8.8–8.12 with one replacement. In [arXiv v1, p. 30](https://arxiv.org/pdf/1512.08220v1#page=30), the list headed $`a=8`$ for $`k=9`$ has 128 entries instead of 136. It is a correct frame for $`a=7`$, different from the one printed under $`a=7`$, so it seems to have been printed under the wrong heading. We supply a new frame for $`a=8`$. We also supply the eleven size-ten inputs. This observation concerns the v1 table, not the existence assertion.

### Combining frames

Put $`v=2n+1`$ and $`s=2n+1+2h`$, where $`0\le h\le n`$. Suppose an $`n`$-point set is partitioned into groups of sizes $`m_i`$ and has blocks of sizes 5 through 10, each meeting any group at most once, with every pair from different groups in exactly one block. Call $`h`$ of the points heavy. Give each point two V coordinates and either four S coordinates if heavy or two otherwise. Let $`h_i`$ count the heavy points of group $`i`$, and put
```math
V_i=2m_i,\qquad S_i=2m_i+2h_i.
```
Use the frame on each block after ordering its heavy labels first. Every coordinate pair used this way comes from different groups, and its underlying pair of points determines the block. Thus there are no repetitions. Exactly the cross pairs from different groups are covered among the two parts. The number of words so far is
```math
F=\tfrac14\sum_i S_i(2n-V_i).
```

Adjoin one common coordinate to each part. In group $`i`$, including the two common coordinates, place a code meeting the rounded bound at $`(V_i+1,S_i+1)`$. Relabel it so the common S coordinate misses the common V coordinate. This is always possible because its incident V pairs are disjoint and the local first length is odd. The group codes can now share no coordinate pair, and all their pairs are excluded from the block frames. The only possible loss in the count comes from rounding. Assume at most one group size is odd. Then at most one of $`(S_i+1)V_i/4`$ is nonintegral, so the size is exactly
```math
F+\sum_i\left\lfloor\frac{(S_i+1)V_i}{4}\right\rfloor
=\left\lfloor\frac{\sum_i(2nS_i+V_i)}4\right\rfloor
=\left\lfloor\frac{s(v-1)}4\right\rfloor .
```
This uses only one common coordinate per part, even for $`v\equiv3\pmod4`$.

In every application all groups except possibly the last have the same even size at least eight. Take $`h_{\rm last}=\min(h,m_{\rm last})`$ and distribute the rest arbitrarily within the other capacities. If $`m_{\rm last}=2`$ and this choice gives one, use zero there and put that single heavy point elsewhere. Consequently no local problem is $`(5,7)`$. Every required length lies in its local range because $`0\le h_i\le m_i`$.

## 5. Covering every order

Induct strongly on $`n`$. Section 2 and the exception handle $`n<40`$. We construct the groups and blocks for all $`n\ge40`$.

* For $`40\le n\le72`$ use $`q=8`$.
* For $`n\ge80`$ take the largest power of two $`q\le n/5`$. Then $`q\ge16`$ and $`5q\le n<10q`$.

In either case take $`\lfloor n/q\rfloor`$ groups of size $`q`$ and, if necessary, one last group of size $`n\bmod q`$. Their number is at most nine when $`q=8`$, and at most ten otherwise. Index groups by distinct elements of $`\mathbb F_q\cup\{\infty\}`$. Label the points of each full group by the field and those of the last partial group by an arbitrary subset of the required size. For every $`x,y\in\mathbb F_q`$ take the block whose entry at $`c`$ is $`x+cy`$, and at infinity is $`y`$, omitting any unavailable entry. Two prescribed entries in distinct groups determine $`x,y`$ uniquely by subtraction and division, including the immediate case at infinity. There are at least five full groups, so the block sizes lie in the required interval.

For the remaining $`73\le n\le79`$, take the nonzero vectors of $`\mathbb F_9^2`$, grouped by their one-dimensional subspaces. There are ten groups of eight. Keep nine whole groups and $`n-72`$ points of the last one. Take the retained portions of the affine lines $`ax+by=1`$ for $`(a,b)\ne(0,0)`$. Each line misses one direction and meets every other direction once, so its retained size is eight or nine. Two points of different directions are independent, hence determine a unique such equation. This is also the truncated group design used in the paper's proof of Lemma 6.10.

For completeness the fields used here exist because in a splitting field of $`X^{p^d}-X`$ over the prime field its derivative is $`-1`$, hence there are $`p^d`$ distinct roots. The roots contain zero and one and are closed under addition, subtraction, multiplication and nonzero inversion by the Frobenius identity, giving the field. One obtains a splitting field by successive adjunctions of roots via irreducible polynomial quotients.

In each construction every group has size strictly less than $`n`$, and only the last can be odd. The group codes therefore exist by induction with the heavy-point choice above. Section 4 finishes the step and proves the theorem.

For a second direct realization at $`165,167,175,191`$, take five full groups of size 16, and further group sizes $`2`$, $`3`$, $`7`$, or $`7,8`$, respectively. The same field construction allows two truncated groups because five groups stay full. Use the special rule for size two, or allocate greedily to the remaining groups. Only sizes 5, 6, 7 of frames and first lengths 5, 7, 15, 17, 33 of group codes are needed. Thus the four large lengths are accessible using the paper's existing ingredients. In fact Lemma 6.12 already states the case $`2t+1=83,\ 4t+1=165`$.
