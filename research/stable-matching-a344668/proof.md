# Counting profiles with exactly one stable marriage

## Theorem

Use the model of [Borodin et al., §§2 and 5, Table 4](https://arxiv.org/pdf/2201.00645#page=17). For $n=5$, the number of profiles yielding exactly one stable matching is
```math
\boxed{301\,374\,213\,542\,975\,416\,320}.
```
For any specified matching the number of profiles having it as their unique stable matching is $`2\,511\,451\,779\,524\,795\,136`$.

Here is a general reduction and an exact finite evaluation. Sections 1–5 suffice with the standalone checker. Sections 6 and 7 justify the other implementations.

## 1. One designated matching

Label each side by $`V=\{0,\ldots,n-1\}`$, with $n\ge1$. Each person ranks all members of the other side in strict order. Denote ranks by $M_i(j)$ and $W_j(i)$ for man $i$ and woman $j$, respectively. Smaller is better. A matching $p$ is a permutation, with man $i$ paired to woman $p(i)$. Even allowing singles would force a stable matching to be perfect, since a single on each side would block. Stability excludes simultaneous strict improvements
```math
M_i(j)<M_i(p(i)),\qquad W_j(i)<W_j(p^{-1}(j)).
```
Let $F_n$ count the profiles whose unique stable matching is the identity $I$. Each specified matching $p$ has the same count by calling the old woman $p(j)$ the new woman $j$, permuting the men's lists and reindexing the women's lists accordingly. This is invertible and preserves blocking pairs. Uniqueness makes the $n!$ cases disjoint, so
```math
a(n)=n! F_n.
```

## 2. The two pointer graphs

At $I$, man $i$ points to label $j$ if $`W_j(i)<W_j(j)`$ and $M_i(j)$ is minimum among women satisfying this inequality. If there are none there is no pointer. Define women's pointers by interchanging the sexes. Each graph has outdegree at most one and no loop.

**Lemma.** The identity is uniquely stable if and only if it is stable and neither pointer graph has a directed cycle.

*Proof.* Assume stability of $I$. If there is a men's cycle, assign each man on it to his pointer, keeping the other couples unchanged. This permutes partners and every woman weakly improves. Any woman blocking with some man would therefore prefer him to her original partner. An unchanged man cannot be in such a block by the old stability. A changed man has received his favourite among all women preferring him to their original partners. This also precludes blocking. The result is another stable matching. Interchange the sides for a women's cycle.

Conversely let $p\ne I$ be stable. Let $L$ be the indices of men worse off under $p$ and $J$ those of women better off. If $i\in L$, stability of $p$ on pair $(i,i)$ forces $i\in J$. If $j\in J$, stability of $I$ on $(p^{-1}(j),j)$ forces $p^{-1}(j)\in L$. Hence
```math
L\subseteq J\subseteq p(L),\qquad L=J=p(L)
```
by finiteness. For $i\in L$, woman $p(i)$ is willing since $p(i)\in J$. His pointer $j$ exists. If $j=p(i)$, then $j\in L$. Otherwise he prefers $j$ to $p(i)$, so $j$ must prefer her new partner to $i$, whom she already prefers to her old partner. Thus $j\in J=L$. This excludes interception by any unchanged woman. If $L$ is nonempty, following pointers within it yields a cycle. If $L$ is empty, pick a changed man. He prefers his new partner, who must be worse off by stability of $I$. Apply the argument with the sides interchanged and permutation $p^{-1}$. This proves the lemma. $\square$

## 3. Selecting cycles

For a permutation $p$ write $`D_p=\{i:p(i)\ne i\}`$. A selected family of disjoint men's cycles is encoded by a permutation $p$ on $V$ whose fixed points are unused. Require each $i\in D_p$ to point to $p(i)$. Similarly encode women's cycles by $q$, with $q(j)$ the **man** pointed to by woman $j$ on its support. Let $N(p,q)$ count profiles satisfying all these requirements with $I$ stable. Define
```math
e(p)=(-1)^{\#\text{ nontrivial cycles of }p}
=\mathrm{sgn}(p)(-1)^{|D_p|}.
```
Indeed a cycle of length $d\ge2$ is a product of $d-1$ transpositions. For any profile cycles in a given graph are disjoint, since continuations are unique. The permissible permutations are therefore in bijection with subsets of the actual cycles. For a stable identity the sum over the two families gives $(1-1)^c$ with $c$ the total number of cycles, equal to one for $c=0$ and zero otherwise. By the lemma,
```math
F_n=\sum_{p,q} e(p)e(q) N(p,q).\qquad\text{(1)}
```

The Lean proof uses an equivalent cancellation. Take the integer matrix with column $i$ equal to unit vector $i$ minus the unit vector of its pointer, omitting the subtraction for a missing pointer. The permutation expansion of its determinant selects exactly the allowed $p$ with weights $e(p)$. If the graph is acyclic the only term is the identity. Otherwise the columns on a cycle sum to zero, making the determinant zero.

## 4. Counting one selection by edge markings

Draw a bipartite graph of the $n^2$ pairs. Remove the diagonal and the required arcs from both selections, ignoring directions for removal. If a pair has both directions selected, $N=0$. In fact each pointer forces the receiver to prefer the sender to the original partner, so this pair would block. Suppose henceforth there is no such clash. Call the remaining edges **free**.

At a vertex let $a$ be the indicator of a selected outgoing arc and $r$ the indicator of a selected incoming arc. On the men's side these are membership in $D_p,D_q$, respectively, and they are reversed on the women's side. The free degree is $m=n-1-a-r$. The **threshold** is the outgoing target if present and otherwise the original partner. Impose these base comparisons on each list:

* The incoming sender, when present, precedes the partner.
* The partner precedes the outgoing target, when present.

They are necessary by willingness and stability. They also ensure the selected edges are unblocked.

On a free edge consider two events.

* $B$ means both people rank the other strictly before their own threshold.
* $T$ means both rank the other strictly between their own partner and threshold, in that order. This is possible only when both are active ($a=1$).

For a fixed profile obeying the base comparisons the local acceptance indicator is
```math
1-\mathbf1_B+\mathbf1_T.\qquad\text{(2)}
```
Indeed a violation occurs if one endpoint prefers the other to its partner and the other ranks this endpoint before its threshold. For an inactive other endpoint this is blocking. For an active one it beats the prescribed choice of willing partner. Both situations imply $B$. Under $B$ they are avoided precisely when neither endpoint prefers the other to its partner, which is $T$ by strictness and freeness. The removed edges cannot violate the test. On a selected edge the sender ranks the receiver exactly at threshold and below the partner. On the diagonal neither prefers the other to its partner. This proves necessity and sufficiency, including the case where **both** people have an outgoing arc but prefer their partners to one another.

Expand the product of (2) over all free edges. Mark an edge blank, ordinary ($-\mathbf1_B$), or special ($+\mathbf1_T$). For each vertex let $b$ count all incident nonblank marks, $t$ the special ones. For fixed marks the constraints factor over lists, because each event is a conjunction of the two separate comparisons. Let $H_v$ be the number of allowed orders of the list at $v$. Then
```math
N(p,q)=\sum_{\text{markings}}(-1)^{\#\mathrm{ordinary}}\prod_v H_v .\qquad\text{(3)}
```
In the checker, $H_v$ is computed by testing the $n!$ actual rank permutations, using distinct names for the partner, outgoing target, incoming sender, special neighbours and ordinary neighbours. Unconstrained candidates fill the remaining places. Such renaming preserves the number of orders.

An equivalent closed form, used by the packed calculations, is
```math
H_v=\frac{n!}{(n-m+b)(t+1)(t+2)^{ar}}.\qquad\text{(4)}
```
For $a=0$ we require $t=0$. The partner must be last among $1+r+b$ distinct people. For $a=1$ the target must be last among $2+r+b$ people consisting of itself, partner, incoming sender if present and marked neighbours. Each of these people is equally often last. Conditional on that, all relative orders of the others are equally frequent. If $r=0$ the partner must be first among itself and the $t$ special neighbours. If $r=1$ the sender and partner must occur first and second, respectively, among themselves and those $t$ neighbours. This gives exactly (4), with integral value by the counting argument.

## 5. Finite certificate and standalone verification

Equations (1) and (3) suffice for a direct algorithm. The only graph data needed are the free adjacency matrix and the two outgoing flags at each pair of labels (one flag per vertex), since the incoming flag is determined by the degree. The order of the vertices within each side is immaterial. Even if original partners no longer have matching labels after permuting rows and columns independently, the removed edges affect (3) only through the local roles in (4). All the required candidates at each vertex are distinct, and (3) has no other dependence on their names.

The records in [cert/graphs.txt](cert/graphs.txt) are sorted by the first $n+2$ fields. Each line contains

```
n  l  row_0 ... row_(n-1)  signed_multiplicity  N
```

Orient the two sides so the first has at least as many active vertices as the second, keeping the given orientation in ties. There are $l$ active columns. Try all column orders placing active columns first. A row is the sum of $2^j$ over its free neighbours in the new order, plus $2^n$ if active. Sort the row codes and take the lexicographically smallest list. This loses no information needed for (3). The multiplicity is the sum of $e(p)e(q)$ over the pairs giving that key, including zero sums.

[check.py](check.py) regenerates the keys and coefficients independently. At the least unused vertex it either leaves that vertex unused or closes a cycle from it through a nonempty ordered selection of the rest. Recursion on the remainder is exhaustive and has no duplicates by the unique cycle containing that vertex. Each closed cycle flips the sign. Both orientations are enumerated. The checker requires the exact sorted key list with its coefficients. To compute $N$ it processes rows in order. After fixing the marks of a row it multiplies by its list count and a minus sign for each ordinary mark there. The only information about earlier rows needed in later work is the pair of ordinary and special counts per column. At the final row boundary multiply all column list counts. Thus memoization preserves exactly the expansion (3).

The certificate [cert/subtotals.txt](cert/subtotals.txt) breaks down (1) for $n=5$ in the same way as the Lean arithmetic check. For each first permutation $p$ retain only $|D_q|\le |D_p|$, doubling the terms with strict inequality by interchange of the sexes. This works because $N(p,q)=N(q,p)$. Simultaneously renaming the labels conjugates both permutations and preserves all conditions, so the subtotal per $p$ depends only on cycle type. The checker verifies the subtotal for **each** first permutation after orientation. The numbers of permutations of the types follow by writing the labels in cycle order, dividing $5!$ by each cycle length and by the factorials of the multiplicities of equal lengths, including fixed points. The checker also counts those multiplicities directly.

| Nontrivial lengths (1 denotes none) | Number of first permutations | Signed subtotal per first permutation |
|---|---:|---:|
| 1 | 1 | 8774290430315237376 |
| 2 | 10 | −489503543932847616 |
| 3 | 20 | −62195149294202784 |
| 4 | 30 | −7741079189153728 |
| 2,2 | 15 | 7472922117913600 |
| 3,2 | 20 | 865122780214464 |
| 5 | 24 | −877672386512160 |

Multiplying the last two columns and summing gives $F_5=2511451779524795136$. The checker also verifies [cert/counts.txt](cert/counts.txt), with fields $n,F_n,a(n),(n!)^{2n}$ and the reduced numerator and denominator of $a(n)/(n!)^{2n}$. The run `python3 check.py` gives

| $n$ | Graph keys | $F_n$ | $a(n)$ |
|---:|---:|---:|---:|
|1|1|1|1|
|2|2|7|14|
|3|5|5680|34080|
|4|13|2744469216|65867261184|
|5|35|2511451779524795136|301374213542975416320|

All counts, products and cancellations in the checker use exact integers. The last line proves the stated finite result. The probability under independent uniform rankings is $3270119504589577/6718464000000000$.

## 6. How the packed evaluation implements (3)

[graphs.py](graphs.py) generates the graph certificate. [Arithmetic.lean](lean/Arithmetic.lean) instead computes directly with the seven first permutations in §5 and all second permutations, without graph canonicalization or reading the certificates. Both store the second permutation in **inverse** form, so its value at $i$ is the column of the incoming arc in row $i$ when moved. Inversion preserves the support and sign. Row $i$ excludes columns $i,p(i),q^{-1}(i)$, counting repetitions only once. An off-diagonal equality $p(i)=q^{-1}(i)$ gives the excluded clash. The row and column flags are exactly the two supports. In Lean the first component of a graph is a bit mask of active columns. In the Python certificate the active columns have already been brought to the front.

Here is the integer calculation for $1\le n\le5$. Write $Z=2^{128}$. For each free column of degree $m_j$ (including degree zero), let $s_j$ be the number of incident edges with **both** endpoints active. Set
```math
d_j=(m_j+1)(s_j+1),\quad u_j=\prod_{h<j} d_h,\quad
D=\prod_j d_j - 1.
```
The column counts $b_j,t_j$ have code
```math
E=\sum_j u_j (b_j+(m_j+1)t_j).
```
This is injective by successive division with remainder in the indicated radices. A radix one has only digit zero. The highest possible rectangular code is $D$.

Using a formal variable $X$, form one polynomial for each row. For each marking of that row allowed in §4, insert the term $H_i X^e$ with $H_i$ from (4). Its exponent adds $u_j$ per ordinary mark and $(m_j+2)u_j$ per special mark. Thus the product of the row polynomials enumerates markings with exponent exactly $E$. For each column use the reversed polynomial
```math
Q_j(X)=\sum_{b=0}^{m_j}\sum_{t=0}^{\min(b,s_j)}
(-1)^{b-t}H_j(b,t)X^{u_j(m_j-b+(m_j+1)(s_j-t))}.
```
The product of the column polynomials enumerates proposed counts with exponent $D-E'$. In the total product, degree $D$ requires $E=E'$, so it matches all counts separately by injectivity. Thus its coefficient is exactly (3). Extra column proposals for which no marking exists cannot contribute.

Evaluate at $Z$ with integer shifts. To bound signed carries, the sum of absolute values of all terms before collection is at most
```math
3^{20}\,25^5\,120^{10}< 2^{127}=Z/2.
```
There are at most 20 free edges with at most three choices each, at most 25 proposals in each column and at most $120$ orders per person. The inequality also follows from $`3^{20}<2^{32}`$, $`25^5<2^{24}`$ and $`120^{10}<2^{70}`$. Each $Q_j(Z)$ is positive, as its highest term has positive coefficient from $(0,0)$, and the sum of magnitudes of lower coefficients is less than $Z$ by the same term bound. Thus the natural subtraction of odd from even parts in Lean is exact. Let $P$ be the evaluated total product. For $D>0$ all terms of degree below $D$ together have absolute value less than $Z^D/2$. Therefore
```math
\left\lfloor\frac{P+\lfloor Z^D/2\rfloor}{Z^D}\right\rfloor\bmod Z
```
returns the coefficient, because higher terms contribute multiples of $Z$ and the desired count is nonnegative and less than $Z$. For $D=0$ there are no lower terms, so the same formula works. The stride in the programs is $128u_j$ bits. This proves the packing step without any floating point or probabilistic identity test.

## 7. Independent sum over willingness masks

[forest.py](forest.py) never selects a cycle family or marks a free edge. It uses the lemma in §2 and sums nonnegative weights. Write $`U=\{(i,j):i\ne j\}`$. Put
```math
X=\{(i,j):W_j(i)<W_j(j)\},\qquad
Y=\{(j,i):M_i(j)<M_i(i)\}.
```
These encode willingness in the coordinates of the person looking for a pointer. The identity is stable exactly when $X\cap Y^{\mathsf T}=\varnothing$.

For a mask $S$ write $c_j$ for its column sizes, $d_i$ for its row sizes, and
```math
C(S)=\prod_j c_j! (n-1-c_j)!,\qquad
R(S)=\prod_i\max(1,d_i).
```
Let $G(S)$ be the number of acyclic functions obtained by choosing one destination from each nonempty row of $S$ and leaving empty rows undefined. For fixed compatible $X,Y$ there are $C(X)C(Y)$ profiles. Indeed each person's partner separates a specified set above from a specified set below, and both sets can be ordered arbitrarily. Under the uniform distribution on these profiles the lists are independent. All of man $i$'s candidates in row $i$ of $X$ lie below his partner by compatibility. Each is equally likely to be earliest there by permuting these candidates within the list. The corresponding women's choices use row $j$ of $Y$ and the women's own lists. Hence **all** these choices are conditionally independent, including across sides. The two probabilities of acyclicity are $G(X)/R(X)$ and $G(Y)/R(Y)$. This gives the second formula
```math
F_n=\sum_{S\subseteq U} w(S)\sum_{T\subseteq U\setminus S^{\mathsf T}}w(T),\qquad
w(S)=C(S)G(S)/R(S).\qquad\text{(5)}
```

The program multiplies each weight by $L^n$ with $L=\mathrm{lcm}(1,\ldots,n-1)$, taking $L=1$ for an empty list. Each denominator factor divides $L$. It enumerates all row choices with $-1$ for undefined, following each path until it ends, joins a previously cleared path, or repeats on the current path. The last case alone detects a cycle. Masks without an empty row have no acyclic choice. The off-diagonal bits are row-major, and adding one in a three-bit field per column incidence cannot carry since $n-1\le4$. To compute all inner sums it starts with the scaled weights and processes bits one at a time, adding the entry without the bit into the entry with it. Inductively the entry sums over all ways to clear any processed bits while retaining the other bits. At completion this is precisely the subset sum required in (5). Division by $L^{2n}$ is exact and the remainder is checked. This independent calculation gives the same [counts](cert/counts.txt).
