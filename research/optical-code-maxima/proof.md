# Twelve exact maxima for unequal-correlation optical orthogonal codes

**Theorem.** Let $`M(v,k,2,1)`$ be the maximum in Definition 1 of [Baicheva and Topalova (2023), p. 2](https://doi.org/10.3390/math11112457), with the limits in equations (1) and (2). Then
```math
\begin{aligned}
M(v,6,2,1)&=9 &&(173\le v\le179),\\
M(v,7,2,1)&=6 &&(163\le v\le167).
\end{aligned}
```
Both ranges are over integers. The proof uses explicit witnesses and a certified finite exclusion for individual words. Section 5 gives a second, independent way to do the exclusion. The upper bounds in Tables 5 and 6 agree with our result and are not needed as hypotheses.

## 1. A packing bound

Work in $`\mathbb Z/v\mathbb Z`$. A word $`A`$ is a set of $`k`$ residues. For any words $`A,B`$, the map $`(a,b)\mapsto a`$ gives a bijection
```math
\{(a,b)\in A\times B:a-b=t\}\ \longrightarrow\ A\cap(B+t).
```
Indeed the inverse takes $`a`$ to $`(a,a-t)`$. An admissible word has at most two representations of each nonzero directed difference. This condition includes any nonzero shift fixing the word.

For an unordered pair in a word define its distance as $`\min(d,v-d)`$, where $`d`$ is the representative in $`1,\ldots,v-1`$ of either directed difference. Let $`D(A)`$ be the set of these distances, called the folded support here. Write $`T(A)`$ for the number of distinct nonzero **directed** differences. A distance other than $`v/2`$ contributes two to $`T(A)`$. A distance $`v/2`$, possible only for even $`v`$, contributes one. Thus
```math
T(A)=2|D(A)|-\mathbf1_{\{v\ {\rm even},\ v/2\in D(A)\}}.
```
At most two unordered pairs in an admissible word have any one distance. The distance $`v/2`$ is used at most once, since both orientations of that pair already contribute to the same directed difference.

The cross-correlation bound one is equivalent to pairwise disjoint $`D(A)`$. If $`A,B`$ share a distance, orient the pairs so $`a-a'=b-b'`$. The shift $`a-b=a'-b'`$ aligns two positions. Conversely two positions aligned by one shift give exactly such an equality. Therefore every code $`\mathcal C`$ satisfies
```math
\sum_{A\in\mathcal C}|D(A)|\le \lfloor v/2\rfloor.
```

The key one-word claim is the following.

| Weight | Lengths | Unordered pairs $`N`$ | Excluded threshold $`m`$ | Required support |
|---:|---:|---:|---:|---:|
| 6 | 173–179 | 15 | 8 | 9 |
| 7 | 163–167 | 21 | 11 | 12 |

Once this is proved, ten words in the first row would need 90 distances with at most 89 available. Seven words in the second would need 84 with at most 83 available.

## 2. Attainment

For each $`v`$ read `cert/v.txt`, replacing `v` by its decimal value. Each line is a whole word, with positions numbered from zero. There is no implicit position. For example the nine words at 173 are

```
11 50 53 120 123 162
58 74 81 92 99 115
47 49 77 96 124 126
16 70 79 94 103 157
40 45 80 93 128 133
4 41 72 101 132 169
5 57 61 112 116 168
19 25 46 127 148 154
6 52 78 95 121 167
```

The finite verification in `check/lower.py` checks line counts, distinctness within each word, and the range of each entry. For each ordered pair of lines $`i,j`$, it forms $`A_j+t`$ for every $`0\le t<v`$, skipping exactly $`i=j,t=0`$. It tests the intersection with $`A_i`$ against two if $`i=j`$ and one otherwise. This excludes duplicate words as well. All twelve files pass. Independently, Lean counts the differences in each Cartesian product and uses the bijection of Section 1. The exact file-to-theorem transcription is checked by `lean/check.sh`.

To discover the files we tried words consisting of three two-element orbits of $`z\mapsto c-z`$, adding a fixed point for weight seven. The search packs disjoint distance sets by recursively intersecting candidate lists. Reflection often gives repeated distances and hence small supports. This restriction is used only to find examples.

## 3. Why a short support forces equations

Assume a word contradicts the one-word claim. In either row $`N=2m-1`$. Since each distance accounts for at most two edges (unordered pairs), there are exactly $`m`$ distances and exactly one occurs on a single edge. Label the points $`x_0,\ldots,x_{k-1}`$ with that edge labeled $`\{0,1\}`$.

For every other edge $`\{a,b\}`$, fix its direction. There is a unique other ordered pair $`(c,d)`$ giving
```math
x_a-x_b=x_c-x_d,\qquad (c,d)\notin\{(a,b),(b,a)\}.
```
Indeed the repeated distance cannot be $`v/2`$, and the other edge can be oriented in exactly one way. There is no such pair for the exceptional edge.

A quadruple $`q=(a,b,c,d)`$ denotes this equation. We need $`a\ne b,\ c\ne d,\ a\ne c,\ b\ne d`$, and $`(a,b)\ne(d,c)`$. The two same-endpoint exclusions follow by cancellation and distinctness. Write the equation as $`x_a+x_d=x_b+x_c`$. Its block of edges is
```math
E(q)=\{\{a,b\},\{c,d\},\{a,c\},\{b,d\}\}.
```
The identity $`x_a-x_c=x_b-x_d`$ shows that these edges are all repeated. There are two edges when $`a=d`$ or $`b=c`$, and four otherwise. If two true blocks meet at any edge, orient both equations to start at that edge. Reversing both differences, exchanging them, and switching to the other displayed equality allow all the orientations. Uniqueness of the partner now gives the same block. In particular, when picking an uncovered edge, its new block has to be disjoint from every previous block and from $`\{0,1\}`$.

This is the entire combinatorial pruning argument. It does not require an invertible point difference, a prime length or any restriction on the shape of the word.

## 4. Arithmetic refutation certificates

The files [upper6.json](cert/upper6.json) and [upper7.json](cert/upper7.json) are lists of nodes in proof order. The assertion at a node `[S,rule]` is that no labeling as in Section 3, for any of the row's lengths, realizes all quadruples in the list $`S`$. The final node has empty $`S`$. Node numbers and point labels start at zero. Here are the three rules.

**Branch.** `["branch",a,b,links]` selects a free edge $`a<b`$. The checker enumerates every $`c,d`$ from the $`k`$ labels subject to the exclusions in Section 3, discarding blocks that touch occupied edges. Each remaining case has a link `[j,p]` to an earlier node. The list $`p`$ is a permutation of the labels preserving the set $`\{0,1\}`$. Replacing label $`i`$ in node $`j`$ by $`p_i`$ gives the equations in $`S`$ together with the new equation, up to swapping summands or sides of sums. This is checked by comparing unordered pairs of sorted pairs, retaining multiplicity. A solution of the new case would provide the forbidden labeling $`i\mapsto x_{p_i}`$ at the earlier node. If no possible partner remains, the branch closes with no links.

**Clash.** Write $`R_q=e_a-e_b-e_c+e_d`$ in the integer coordinate basis. A claim `[g,i,j,coeff]` verifies the exact integer vector identity
```math
\sum_{q\in S} \mathrm{coeff}_q R_q = g(e_i-e_j)
```
in the listed order. Evaluating on the residues gives $`g(x_i-x_j)=0`$. In `["clash",claims]` every claim has $`i\ne j`$, and for every relevant $`v`$ at least one claim has $`\gcd(g,v)=1`$. Bézout then gives a contradiction. Different lengths may use different claims.

For example, node zero in both files has rows representing $`x_0+x_1-2x_2,\ x_0+x_1-2x_3,\ x_2+x_4-2x_3`$. Coefficients $`(-1,1,-1)`$ give $`x_2-x_4`$, impossible at every length.

**Small subgroup.** In `["small",g,claims]` the identities show $`g(x_i-x_0)=0`$ for every $`i`$. All differences therefore belong to the kernel of multiplication by $`g`$. It has $`h=\gcd(g,v)`$ elements, since $`v\mid gz`$ is equivalent to $`(v/h)\mid z`$. Yet $`k(k-1)`$ directed differences with multiplicity at most two require at least $`k(k-1)/2`$ distinct residues. The checker verifies $`h<k(k-1)/2`$ for every length at that node.

The standalone `check/tree.py` verifies these rules, including full branch coverage, with exact integers. The two checks finish at the empty state after 414 and 3946 nodes respectively. Induction in node order proves the one-word claim. The Lean implementation verifies the same implications directly from the definition of a code. See [faithfulness.md](lean/faithfulness.md). No completeness assumption about the generator's integer elimination, choice of edge or detection of isomorphic states is needed.

## 5. Independent exhaustive exclusion by positions

As an alternative to Sections 3 and 4, `check/upper.cpp` runs the following finite check. Number a putative bad word clockwise starting at the beginning of a shortest circular gap $`g`$. Translate that point to 0, so the next point is $`g`$, and $`1\le g\le\lfloor v/k\rfloor`$. Translation preserves every difference. Ties can cause duplicate visits, which are harmless.

For each such $`g`$, build the increasing list starting with $`0,g`$. If it has length $`l`$ and last entry $`z`$, try **every** next position
```math
z+g\le p\le v-(k-l)g.
```
After placing $`p`$ there must still be $`k-l`$ gaps of length at least $`g`$ back to zero, counting the wrap. Thus the interval cannot lose the chosen word.

On appending $`p`$, for every earlier $`x`$ increment bins $`p-x`$ and $`v-(p-x)`$, even when the bins agree. Maintain the number of nonempty bins, which is $`T`$ for the partial word. Stop a branch if any multiplicity exceeds two or if $`T>2m`$. Neither quantity can decrease in an extension. By Section 1, $`T\le2m`$ is equivalent to $`|D|\le m`$, including the possible half-turn. Undo both increments for every processed pair on return. In the code the call at size one places $`g`$ itself by this same update rule.

The checker reports a counterexample and exits unsuccessfully on reaching size $`k`$. All twelve loops finish without reaching it. The arrays have seven positions and 180 bins, and all updated indices lie between 1 and $`v-1\le178`$. No multiplicity exceeds the total $`k(k-1)\le42`$, and the loop arithmetic is bounded by small integers. This check uses neither the equations nor the generated graph of cases.

Together with Section 2, either exclusion proves the two equalities. $`\square`$
