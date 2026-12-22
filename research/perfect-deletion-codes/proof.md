# Perfect deletion codes with two surviving letters

## 1. Statements and provenance

Let $S_n(q)=\mathrm{Spec}(q,n,n-2)$, the set of cardinalities of perfect codes of length $n$ correcting $n-2$ deletions on $q$ letters. All intervals below are integer intervals. Put

```math
L_n(q)=\left\lceil\frac qn\left\lceil\frac{2q}{n-1}\right\rceil\right\rceil,
\qquad U_n(q)=q+\left\lfloor\frac qn\left\lfloor\frac{2(q-1)}{n-1}\right\rfloor\right\rfloor .
```

These are $DL,DU$ of Chee, Ge and Ling [CGL, §5](https://arxiv.org/pdf/1008.1343#page=9). Their Theorem 2.1 attributes the upper bound to Bours. Their Proposition 5.1 gives the inclusion in this interval. Their [Theorem 2.3](https://arxiv.org/pdf/1008.1343#page=3) reports [Wang's perfect maximum constructions](https://doi.org/10.1007/s10623-008-9212-8), including the one-unit reductions at length four for 9 and at length five for residues 7 and 9 modulo 10. For length five the cited existence statement has possible exceptions 13, 15, 19, 27, 34. All small and infinite maximum constructions below outside that list have prior art. In particular this includes 7 at five symbols, 8 at six, and the maxima for powers of five.

**Theorem A (completion).** For every positive $q$,
```math
S_4(q)=
\begin{cases}
[4,6]&q=4,\\
\{6\}\cup[8,10]&q=6,\\
[15,19]&q=9,\\
[L_4(q),U_4(q)]&\text{otherwise}.
\end{cases}
```

**Theorem B (length five).** Define
```math
A(q)=L_5(q)+[q\bmod10\in\{4,6\}],\qquad
B(q)=U_5(q)-[q\bmod10\in\{7,9\}],
```
where brackets on predicates are indicators.

1. $S_5(q)\subseteq[A(q),B(q)]$ for every positive $q$. Equality holds for **all sufficiently large integers** $q$. This is an existence theorem with no numerical threshold asserted.
2. For $1\le q\le9$ the spectra in order are
```math
\{1\},\ [1,2],\ [2,3],\ [3,4],\ [4,7],\ [5,8],\ [7,10],\ [8,12],\ [9,15].
```
3. Equality in part 1 holds for every $q=45\cdot5^a7^b9^c$, $a,b,c\ge0$. For every $q=5^j$, $j\ge1$,
```math
[q(q+3)/10,\ q(q+9)/10]\subseteq S_5(q).
```
The latter inclusion alone does not assert minimality of the left endpoint.

## 2. What must be checked

In [Wei and Ge, §1 and Theorem 1.4](https://www.academia.edu/101470011/Spectrum_of_sizes_for_perfect_2_deletion_correcting_codes_of_length_4) and [CGL, p. 34](https://arxiv.org/pdf/1008.1343#page=2), a code is a set of words. The descendants of $w$ are all words obtained by deleting exactly $t$ coordinates, preserving order. Distinct codewords must have disjoint descendant sets. Perfection means these sets partition the entire received space. With two survivors, the set is
```math
D(w)=\{(w_i,w_j):i<j\}.
```
Each equal-letter pair is required. A repeated embedding contributes just one element of $D(w)$.

The [Wei–Ge abstract](https://doi.org/10.1007/s10623-013-9848-x) ends, with math typeset here, “leaving the existence of $(4, 2)_{19}$-DCC of size 62 and $(4, 2)_{34}$-DCC of size 196 in doubt.” Theorem 1.4 parts 4–5 include every size from $L_4+1$ to $U_4$ at these alphabets. Its main clause and parts 1–3 settle everything else. [CGL, Lemma 7.2 and Theorem 7.28](https://arxiv.org/pdf/1008.1343#page=21) already give the answers at 4 and 6 and the interval outside those and 19 possible exceptions. Wei and Ge resolve the other cases including 9 and reduce 19 and 34 to the indicated minima. The [arXiv source](https://arxiv.org/abs/1008.1343) is CGL, a different paper.

For the two word lists in **cert/** the following counts result. The last four columns count words by $|D(w)|$.

| $q$ | $L_4$ | $U_4$ | distinct pairs | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|
|19|62|76|361|0|0|11|51|
|34|196|221|1156|1|0|17|178|

Indeed the independent deletion checker starts with the ordered square, rejects any word with a descendant outside the remaining set, subtracts the whole set of descendants, and ends with the empty set. It verifies the range, length and cardinality separately. The Lean proofs check the lists again by subsequences. These are the two new inputs to Theorem A. The lists came from an earlier automated search in this project, including the ten-point component credited to CGL Lemma 7.3 in the 34-letter construction. No search assumption enters the verification.

## 3. Bounds for five letters per word

Call a word with five different letters ordinary. Each ordinary word uses ten nonloop arcs. At most $q$ words are nonordinary since each owns a loop. Each vertex occurs in at most $\lfloor(q-1)/2\rfloor$ ordinary words by counting its $2(q-1)$ incident arcs, four per occurrence. This proves $U_5$. For $q\equiv7,9\pmod {10}$ the sum of these ordinary incidence capacities is $1\pmod5$. Equality in $U_5$ would leave exactly one unused incidence, hence all but one vertex saturated. No nonloop arc can be left since each has two ends, contradicting the four unused arcs incident with the remaining vertex. This proves the stated upper adjustment independently.

Let $m$ be the number of words, $p_x$ the total number of positions occupied by $x$. For a word with $r>0$ occurrences of $x$ give $x$ the deficit
```math
4r-2[r\ge2]-\#\{\text{distinct nonloop arcs incident with }x\text{ in this word}\}.
```
Absent letters have deficit zero. It is nonnegative, since a singleton covers at most four and a repeated letter at most $2(5-r)$. Each letter repeats in exactly one word, its loop owner. Thus its total deficit is $4p_x-2q$. This gives $p_x\ge\lceil q/2\rceil$, hence $m\ge L_5$.

Suppose $q$ is even and $5m-q^2/2=2$. The deficits over all letters sum to eight and each total is divisible by four. At most two letters have any positive deficit. We classify the words that are still possible.

* A letter occurring at least four times alone gives deficit at least twelve. Three occurrences give the word total deficit at least eight, with equality only if the other two positions are distinct singletons. Then three letters have positive deficit, which is impossible.
* With two doubled letters and one singleton the two doubled letters each have deficit at least two. The singleton must have zero, so it lies between both copies of each doubled letter. Both directions between the doubled letters also occur. The two deficits are exactly two each.
* With one doubled letter and three singletons each singleton outside the two copies contributes one, and the doubled letter contributes their number. Thus at most one singleton is outside, giving either zero deficits or two ones.
* Ordinary words have zero deficits.

Every contributing word therefore has the **same two** positive letters and uses the loop of at least one of them. A word contributing two each uses both loops and cannot coexist with any other contributing word. Otherwise at most two words contribute one each. Neither way gives eight. Since $5L_5-q^2/2=2$ at residues 4 and 6 modulo 10, this proves the stronger lower bound.

## 4. Small spectra

Every positive entry in Theorem B part 2 has a separate list, checked as in §2. For clarity, here is the full exhaustion argument for the remaining exclusions. The pairs $(q,m)$ tested are $(4,2),(5,3),(6,4),(7,6),(8,7)$, the only sizes between $L_5$ and the displayed minima, including the two also excluded by §3.

Enumerate all $q^5$ words and keep their distinct descendant masks. Replacing words with the same mask by one representative preserves exact covers because no mask is empty. As $`m<q`$, some word owns two loops. It uses at most one further letter. Rename the doubled letters 0 and 1 and the further one, if present, 2. Try every such mask. From a remaining square subset $R$ with $s$ slots left, branch on every contained mask covering a fixed remaining pair (prefer a loop), remove the mask and recurse with $s-1$. Accept exactly at $s=0,R=\varnothing$. Every cover survives a branch at each stage.

Prune empty sets with positive slots, more than $2s$ loops or more than $10s$ pairs. Write $d_i$ for the remaining nonloop incident arc count and $b_i$ for the indicator that loop $ii$ remains. The remaining positions required are at least
```math
\sum_i\left(2b_i+\left\lceil\frac{\max(0,d_i-6b_i)}4\right\rceil\right).
```
The loop owner needs two positions and can cover at most six such arcs. Other words need one position per at most four. Prune when this sum exceeds $5s$. This proves the soundness and completeness of the standalone exhaustion in **exclude.cpp**. Its five negative runs visit respectively 20, 93, 597, 26395821 and 29683678 calls after choosing the initial mask. It also accepts positive controls at four, five and six letters. No negative conclusion is drawn from a search timeout.

## 5. Explicit infinite families

Use the filling principle of [CGL, Proposition 5.2](https://arxiv.org/pdf/1008.1343#page=10). Partition the letters into groups. Suppose ordinary words using distinct groups cover each cross-group ordered pair once. Filling each group by a perfect code covers all other pairs once. Thus sizes add independently, with a fixed contribution $(q^2-\sum_i g_i^2)/10$ from the cross words for group sizes $g_i$. Sums of integer intervals give the entire interval of sums, by distributing unit increments up to each individual capacity.

Here is a useful way to expand an ordered list of five groups of equal size $s$. Suppose $s$ is a product of prime powers each at least four. Label the points within a group by tuples of field elements in fields of those orders. In each field evaluate all affine functions $a+bt$ at four distinct arguments and take $b$ in the fifth position. Any two evaluations determine the function uniquely, including when one is $b$. Take products coordinatewise. The $s^2$ lists cover every pair of points in two prescribed positions exactly once. Thus a single ordered block expands to cover all corresponding ordered cross pairs, and with its reversal covers both directions. The same procedure inflates every point of any such group design by a factor $s$, preserving the groups with sizes multiplied by $s$.

For $q=5^j$, use the affine lines of $\mathbb F_5^j$. Reserve one parallel class as the groups. List the points of every other line in any order and in reverse. Each distinct pair determines a unique affine line by its difference direction. Fill the $q/5$ groups with sizes 4 through 7. The fixed contribution is $q(q-5)/10$, giving part 3's power-of-five interval.

For $u=7,9$ take the following lists in $\mathbb Z_{5u}$ and use all translates. Groups are the residue classes modulo $u$.

| $u$ | base lists |
|---|---|
|7| $(0,1,5,11,13)$, $(0,30,33,22,18)$, $(0,17,32,26,16)$ |
|9| $(0,1,5,11,13)$, $(0,17,40,24,43)$, $(0,14,42,34,30)$, $(0,35,22,21,15)$ |

The forward differences over each row enumerate the residues outside the multiples of $u$ once. Translating the first endpoint to any desired point therefore works uniquely. **check.py** checks the developed pairs directly.

On 45 letters take either five groups of nine with the affine-function construction and reversals, or nine groups of five by this table. The respective intervals are $162+5[9,15]=[207,237]$ and $180+9[4,7]=[216,243]$, covering both bounds and everything between. Here multiples of intervals mean sums of independent choices.

If the full interval holds for $g=45\cdot5^a7^b9^c$, pass to $ug$ for $u=5,7,9$. For five groups use the affine functions with reversals. For seven or nine inflate the table by $g/5$, a product of 9, 5 and 7 factors. The cross contribution is $u(u-1)g^2/10$. Adding $u$ copies of the interval $[g(g+1)/10,g(g+9)/10]$ gives exactly the same formula with $ug$ substituted. This proves the explicit families without any asymptotic theorem.

## 6. Completion of a bounded-degree leave

We use one external graph theorem for the eventual result. [Barber, Kühn, Lo and Osthus, *Edge-decompositions of graphs with high minimum degree*, Theorem 1.2](https://arxiv.org/pdf/1410.5750#page=2) implies that for a constant $\eta>0$ every sufficiently large simple graph of minimum degree at least $(1-\eta)q$ on $q$ vertices, with all degrees divisible by four and edge count divisible by ten, decomposes into copies of $K_5$. These are precisely the $K_5$ divisibility hypotheses. In their theorem the size threshold depends only on $K_5$ and $\varepsilon$, which gives the uniform threshold used in section 8. Take their $\varepsilon=1/(2t)$ for their fixed $t$ at $F=K_5$.

**Lemma.** For any fixed $M$, if a simple graph $G$ on sufficiently many vertices has minimum degree at least $q-1-M$, all degrees even and edge count divisible by five, then both directions of all its edges can be partitioned into descendant sets of ordinary words.

To correct degrees modulo four we use cliques of order 11. Each covers both directions of all its edges by translating $(0,1,6,3,10)$ modulo 11, since the forward differences are $1,6,3,10,5,2,9,8,4,7$. Removing its edges subtracts 55 edges and toggles the degree modulo four between 0 and 2 at each vertex.

Here is a bounded construction toggling only one chosen vertex $v$. On labels 0 through 12 take the complete graph minus edges $01,02$ and the five disjoint pairs $`\{3,4\},\ldots,\{11,12\}`$ of consecutive labels starting at odd integers. Its degrees are 10 at 0 and 11 elsewhere. Associate a distinct auxiliary vertex to each of its 71 edges. At each label use the clique of its incident auxiliary vertices, adjoining $v$ at label 0. These thirteen cliques of order 11 share at most one vertex pairwise, so their edge sets are disjoint. Each auxiliary vertex occurs twice and only $v$ occurs once.

Apply this to each vertex originally of degree 2 modulo four, once. At each step choose the 71 auxiliary vertices so that together with $v$ they form a clique in the remaining graph. To see availability, never choose as auxiliary a vertex already used 142 times as auxiliary. At most $q/2$ vertices are thus barred because there are at most $71q$ such uses. Each vertex has lost at most $20\cdot142+10$ neighbors beyond the initial $M$ missing ones, even counting its possible use as target. Greedily avoiding the chosen vertices and all their missing neighbors excludes only a further constant, so the choice succeeds uniformly for large $q$.

The resulting graph has degree multiples of four and edge count still divisible by five. Its degree sum makes its edge count even, hence divisible by ten. Its minimum degree is $q-O_M(1)$, so the cited theorem applies. Use both orders of a listing on each resulting $K_5$ and the specified translates on the removed cliques. This proves the lemma.

## 7. Preparing the loops

Fix the parity of the final $q$. Use partial collections covering exactly one loop at each of $h$ specified letters and both directions on a simple graph $H$ of $e$ edges, all with multiplicity one and no other pairs. There can be additional letters without loops. For $m$ words put
```math
d=5m-e-\alpha h,\qquad
\alpha=\begin{cases}1&q\text{ odd},\\1/2&q\text{ even}.\end{cases}
```
This quantity adds over collections with disjoint loops and edges. For a full code it is $5m-Q$, where $Q=q\lceil q/2\rceil$. Suppose all loops have been assigned, $H$ has bounded maximum degree and all its degrees have the parity of $q-1$. If $d\equiv-Q\pmod5$, then $\binom q2-e=Q+d-5m$ is a multiple of five. The lemma applies to $K_q-H$. Its completion preserves $d$, with five undirected edges' worth of arcs per ordinary word in aggregate. The final size is $(Q+d)/5$.

We now give the ingredients. All vertex labels in different components are disjoint unless an identification is specified.

### Odd final order

* Every sufficiently large number $r$ of letters can have its loops assigned with $d=0$ and even degrees. For odd $r$ set aside nine points with the size-nine perfect code, which has $d=45-36-9=0$. Pair the remaining letters as $(x_i,y_i)$ cyclically in at least three pairs. Use $x_i y_i x_{i+1} x_i y_i$ for each pair. It covers the two loops and both directions on a triangle, giving zero contribution. Different triangles share no edge and vertex degrees are bounded by four there.
* One singleton constant word has $d=4$. For $d=2$ use the following ten words on ten symbols. The graph is $K_{10}$ minus $01,02,03,14,15,67,89$, with even degrees throughout. All loops occur, so $d=50-38-10=2$.

~~~
2 6 9 3 9     1 9 6 1 2
2 4 5 8 2     0 4 7 9 4
3 5 4 3 6     3 7 2 7 1
8 1 7 3 8     5 9 7 5 0
0 0 6 8 5     8 6 6 4 0
~~~

* A five-point perfect group contributes any of $5,10,15,20$.

### Even final order

* Every sufficiently large even number $2r$ of letters can have its loops assigned with $d=0$ and odd degrees. Index pairs $(x_i,y_i)$ modulo $r>16$. With $(a,b,c)=(x_{i+5},x_{i+6},x_{i+8})$ use
```math
x_i a b c x_i,\qquad y_i c b a y_i .
```
They cover two loops and both directions on nine edges, giving $10-9-1=0$. Edges from centers to leaves have cyclic distances $5,6,8$ and are unique by the indicated positive offsets. Edges among leaves have distances $1,2,3$, each from a unique pair of offsets. All indices are read modulo $r$ and these distances are less than $r/2$. Each vertex has degree three as a center and gains four for each use as a leaf, at most three such uses.
* Two-point perfect groups contribute 3 or 8. A four-point group of size three contributes 7.
* For $d=5$, take $(0,1,5,2,0)$ and $(1,10,1,13,9)$ and translate both by $0,4,8,12,16$ modulo 20. The ten loop letters are the residues 0 and 1 modulo 4. The graph has 40 edges and degrees $3,9,4,0$ respectively by residue modulo 4. Thus $d=50-40-5=5$. The ten remaining letters receive their loops in the zero-contribution construction. Specifically, for at most two copies choose distinct points of that construction for all such remaining letters. Every edge of the 20-point collection has an end in residue 0 or 1 modulo 4, and those points are not in the zero construction, so no edge is repeated. The added degrees there are even. No loop or edge is repeated.

The finite collections and the degree correction are checked in **ingredients.py**, which reads them from **cert/**. The ten-word table printed above is the same as **cert/odd**.

## 8. Interpolation and proof of eventual equality

Write $d_0=5A(q)-Q$. For odd $q$ this is $0,4,2,4,0$ according as $q\bmod5=0,1,2,3,4$. For even $q$ it is $0,3,7,7,3$ according as $q\bmod10=0,2,4,6,8$. Start with the indicated constant-size ingredient of §7, using nothing for zero. All required values of $d$ differ from $d_0$ by multiples of five.

For odd $q$, put in $k$ five-point groups for any $0\le k\le\lfloor q/10\rfloor$. Their contributions divided by five give all integers in $[k,4k]$, including zero for $k=0$. These intervals join consecutively. Fill the remaining letters by the zero construction. Thus one reaches all admissible $d$ through $d_0+20\lfloor q/10\rfloor$.

For even $q$, take $5k$ two-point groups for $1\le k\le\lfloor q/20\rfloor$. Their contributions divided by five give all of $[3k,8k]$. These intervals join consecutively starting at three. Use zero, one or two copies of the $d=5$ ingredient instead for increments $0,5,10$. Again use the zero construction on the balance, reaching through $d_0+40\lfloor q/20\rfloor$. In either parity at least $q/2-O(1)$ letters remain for the zero construction, so all size requirements hold uniformly.

For the upper range let $s=q\bmod10$ and start afresh. Use a perfect code of maximum size on $s$ letters from §4 (empty for zero). Its contribution is $d_s=5B(s)-s\lceil s/2\rceil$ for $s>0$, and zero for $s=0$. All degrees in this group have the required parity. On the remaining $R=q-s$ letters take five-point groups for odd $q$ and two-point groups for even $q$. Their contributions range in steps of five from $R$ or $3R/2$, respectively, through $4R$. The maximum $d_s+4R$ equals $5B(q)-Q$. Indeed subtracting $Q$ from $5U_5$ gives $4q$ less the residue modulo five of $q\lfloor(q-1)/2\rfloor$, and the possible further correction of five depends only on $s$. This also verifies the required congruence throughout the upper range.

The two ranges overlap for all sufficiently large $q$ since the lower construction reaches $2q-O(1)$ while the upper starts at most at $3q/2+O(1)$. Every partial graph has uniformly bounded maximum degree, so a single sufficiently large threshold works for every size. Applying §6 proves Theorem B.

The proof uses no assumption that the open finite cases in Wang's quoted theorem hold. It leaves intermediate alphabet sizes outside the explicitly treated families unclassified in general.

## 9. A limitation at the next alphabet size

One more small obstruction follows without a search. At $q=10$, ten words would use exactly ten pairs each. Thus every position pair produces a different descendant within a word. Any repeat must be at the two ends, since an earlier or later outside position would give a duplicate. Each loop needs its own word and there are just ten words. All are of the form $xabcx$ with the middle three letters distinct and different from $x$.

By §3 every letter occupies five positions, hence occurs in three middle triples. Join two letters when they occur together in a middle triple. Their opposite arc must also come from a triple, since a center would supply both arcs. Thus each edge is in exactly two triples counted with multiplicity. This makes the graph cubic. At a vertex its three triples form three edges among its three neighbors, each neighbor of multiplicity two. Those edges must form a triangle, since a repeated edge would saturate two neighbors and strand the third. Thus each component is a complete graph on four vertices, impossible on ten vertices. In particular the eventual lower formula need not hold immediately after nine. No full spectrum at ten is asserted.
