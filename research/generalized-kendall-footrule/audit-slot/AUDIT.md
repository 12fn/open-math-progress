SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

# Referee report on EXTENSION.md

I checked only [the extension](../slots.md). Both numbered theorems survive for the **directed slot sum** $`T`$ with unit weights. The identification with the paper needs qualification, and one numerical claim is false as written.

| Claim | Verdict | Basis |
|---|---|---|
| Theorem 1, $`K_D(s)\le T_D(s)`$ | **True and sharp.** It extends to pseudometrics. | Pair coefficients, all slot scan events and endpoint ties, exact symbolic checks and rational LPs. See [the self-contained proof](../slots.md). |
| Theorem 2, $`T_D(s)>3K_D(s)`$ is possible | **True for genuine metrics.** The stated example gives $`22>21`$. | Direct enumeration below, inverse checks and exact LPs. |

**Further result.** The LPs suggest 4 as the sharp upper constant. I give a proof below for all $`n\ge4`$. This argument is my addition to the review. The extension stops at the computational observation.

## What the paper defines

I compared the two copies of Kumar and Vassilvitskii's *Generalized Distances between Rankings* (DOI 10.1145/1772690.1772749) in the [WWW proceedings, pp. 572–576](https://archives.iw3c2.org/www2010/proceedings/www/p571.pdf#page=2) and the [Stanford copy, PDF pp. 2–6](https://theory.stanford.edu/~sergei/papers/www10-metrics.pdf#page=2), including the displayed equations. Both use $`s(i)`$ for the rank of item $`i`$, with the first ranking reduced to the identity. Thus a tuple lists **ranks by item**. Its inverse $`o`$ lists items by slot.

In §§3.3–3.4 write $`P_D=F'_D`$. Both PDFs give
```math
\begin{aligned}
K_D(s)&=\sum_{i<j}D_{ij}[s(i)>s(j)], &&\text{(8)}\\
P_D(s)&=\sum_i\left|\sum_{j\le i}D_{ij}-\sum_{s(j)\le s(i)}D_{ij}\right|, &&\text{(9)}\\
F_D(s)&=\tfrac12\big(P_D(s)+P_D(s^{-1})\big). &&\text{(10)}
\end{aligned}
```
Equations (11) and (12), Definitions 2 and 3, give $`K^*`$ and $`F^{\prime *}`$ by replacing $`D_{ij}`$ in (8) and (9) by $`a_i a_jD_{ij}`$, where $`a_i=w_i\bar p_i(s)`$ and $`\bar p_i(s)=(p_i-p_{s(i)})/(i-s(i))`$ off fixed points, 1 on them. Definition 3 directs the reader to symmetrize as before for $`F^*`$. The proceedings §3.2 prints $`p_1=1`$, $`p_i=\sum_{j=1}^{i-1}\delta_j`$ for $`i>1`$, inconsistent with its assertion of unit averages at unit costs. Stanford gives $`p_1=1`$, $`p_i=p_{i-1}+\delta_i`$. I use (8)–(10) directly, equivalently the intended $`a_i=1`$. Equation (7) gives the item triangle inequality.

**Which inverse?** The literal subscript in (10) keeps the matrix fixed. If item data instead travel with the change of reference ranking, the reverse matrix is $`D^s_{uv}=D_{o(u),o(v)}`$. The prose about relabeling in §4.2 makes this convention worth testing. The two readings differ. In particular $`K_{D^s}(s^{-1})=K_D(s)`$ by matching inverted pairs, whereas $`K_D(s^{-1})`$ can change. All comparisons with a symmetrized footrule use the forward Kendall cost $`K_D(s)`$.

**Is the slot reading fair?** Yes, as a reconstruction of the worked costs. The extension implements it correctly. For each $`i`$, sum $`D_{i,o(x)}`$ over integer $`x`$ from $`i`$ toward $`s(i)`$, including home and excluding the destination, with an empty sum at a fixed point. This is $`T_D(s)`$. For constant off-diagonal distance $`c`$, both $`P_D`$ and $`T_D`$ reduce to $`c\sum_i|i-s(i)|`$. The evidence for variable distances is more specific.

* [Slide 32](https://theory.stanford.edu/~sergei/slides/www10-metrics.pdf#page=32) shows final order $`(3,1,2,4)`$, hence $`s=(2,3,1,4)`$. The colors give $`D_{13}+D_{21}+D_{32}+D_{31}`$. The formula at the bottom is the prefix formula with strict inequalities, equivalent to (9) because the self terms cancel. For item 2 it gives $`|D_{21}-(D_{21}+D_{23})|=D_{23}`$. The diagram pays $`D_{21}`$. In total $`T_D-P_D=D_{12}-D_{23}`$ on this slide.
* [§4.3, p. 576, before Definition 14](https://archives.iw3c2.org/www2010/proceedings/www/p571.pdf#page=6) uses $`s(j)\in[i,s(i))`$ for both types of terms. This is exactly the rightward half. The leftward interval $`(s(i),i]`$ follows by reversing both axes and agrees with the slide. The paper never completes this two-direction definition there. The strict missing-inversion condition $`s(j)<i<j<s(i)`$ on p. 575 is also consistent with directed slots.
* The [Stanford version of §4.3](https://theory.stanford.edu/~sergei/papers/www10-metrics.pdf#page=6) retains the bound and conjecture. Only the proceedings copy gives the three-item example after Theorem 17. For $`s=(3,1,2)`$ its symbolic cost $`D_{12}+2D_{13}+D_{23}`$ agrees with $`T`$ and also with the fixed-matrix average of prefixes, so that example cannot distinguish them.

Consequently the slot theorem proves the unit-weight analogue of the conjecture for one well-motivated functional. It does **not** settle the printed conjecture for $`F^*`$. The distinction already matters with all weights one.

## Findings by seriousness and proposed text

Line numbers refer to the earlier EXTENSION.md. The blocks below are replacement text.

### 1. Major — scope of the claimed result (lines 7–13 and first sentence of 17)

The diagram and the slide's formal equation disagree. The proof in §4.3 specifies one direction explicitly. Calling the full $`T`$ the paper's definition would overstate both sources.

> Use $`s(i)`$ for item $`i`$'s final rank and $`o=s^{-1}`$. Write $`K_D(s)=\sum_{i<j,\ s(i)>s(j)}D_{ij}`$. Define the directed slot sum $`T_D(s)=\sum_i\sum_{x\in I_i}D_{i,o(x)}`$, where $`I_i=[i,s(i))`$ for rightward moves, $`I_i=(s(i),i]`$ for leftward moves, and $`I_i=\varnothing`$ for fixed points. This follows the worked diagram on slide 32 and completes the rightward rule in §4.3 by reflection. On that slide $`s=(2,3,1,4)`$ and item 2 pays $`D_{21}`$. The slide's displayed formula and equation (9) instead give $`D_{23}`$ for it. Equation (10) averages two prefix costs. Theorem 1 concerns the unit-weight inequality $`K_D\le T_D`$.

### 2. Substantive — false per-size maximum and ambiguous attainment (lines 56 and 68)

For $`n=1`$ ratios are undefined. For $`n=2`$ the only nonidentity ratio $`K/T`$ is $`1/2`$. Even for larger $`n`$, strict positivity makes equality $`K=T>0`$ impossible. Use the following for line 56.

> Exact linear programming over the closed pseudometric cone gives $`\sup K/T=1/2`$ at $`n=2`$ and $`1`$ at each $`3\le n\le7`$, excluding zero denominators. The same suprema hold over positive off-diagonal metrics. For those metrics the value 1 is approached only as a limit. The identity has $`K=T=0`$.

For line 68 I recommend the following, together with the proof under **Sharp upper bound** below.

> For the directed slots the least upper constant is 2 at $`n=2`$, 3 at $`n=3`$ and 4 for every $`n\ge4`$. Exhaustive exact LPs through seven items suggested this pattern. The two directions of motion each cost at most $`2K`$ by the matching argument below.

### 3. Substantive — diagnosis of Lemma 16 (line 66)

There is both a multiplicity problem and a failure of the proposed map within one direction. In the following replacement, $`P_i,Q_i`$ denote the paper's sets before Definition 14.

> Lemma 16 counts at most one direct payment per inversion. With directed slots both endpoints can pay. In $`(3,1,4,2)`$ the inversion $`(1,4)`$ is paid directly by 1 and 4, and is used again in routing $`D_{31}`$ via 4 and $`D_{24}`$ via 1. The paper's classification explicitly treats only rightward payers. Even there its equal-index map can violate Definition 14(b). For $`s=(3,4,5,1,2)`$ the ordered lists are $`P_2=(1)`$, $`P_3=(1,2)`$ and $`Q_2=Q_3=(4,5)`$. Thus $`\nu_2(1)=\nu_3(1)=4`$.

Indeed $`P_i`$ orders $`j<i\le s(j)<s(i)`$ by increasing $`s(j)`$, and $`Q_i`$ orders $`s(k)\le i<k`$ by increasing $`k`$. The collision uses the printed rules in both copies. This issue is independent of the slot scan in Theorem 1.

### 4. Moderate — version, typo and scope of the family (lines 70–74)

The proceedings assign $`D_{bc}`$ both 1 and 0. The extension silently repairs this and treats a pseudometric as the quoted example. The growing family concerns the fixed-matrix prefix average. For $`n\ge3`$ its directed $`T`$ is just 3. Only payers $`1,n-1,n`$ have positive costs, one each.

> In the proceedings example following Theorem 17, read the last $`D_{bc}=0`$ as $`D_{ab}=0`$ to obtain the stated totals. This gives a pseudometric with $`D_{ac}=D_{bc}=1`$. The Stanford copy omits the example. For $`s=(n,1,\ldots,n-1)`$, $`n\ge3`$, take distance 1 to item $`n`$ and 0 among the others. With the matrix fixed, $`K_D(s)=1`$ and $`K_D(s^{-1})=n-1`$. The prefix sums (9) give 2 and $`2(n-1)`$, so the fixed-matrix (10) gives $`F_D/K_D=n`$. Replacing each off-diagonal zero by $`\varepsilon\in(0,1]`$ gives genuine metrics with ratio $`\big(n+(n-2)\varepsilon\big)/\big(1+(n-2)\varepsilon\big)`$. With traveling data the prefix average equals the forward value, which is $`2K_D`$ in this family.

In each direction the inversions form a star with the center at an extreme original rank. Each item's changed prefix gains distances or loses distances, with no cancellation. This proves the factor 2 for that family. More generally the first prefix minus the second at item $`i`$ equals
```math
\sum_{j<i,\ s(j)>s(i)} D_{ij}-\sum_{j>i,\ s(j)<s(i)} D_{ij}.
```
Each inversion appears with each sign once. Taking absolute values and summing gives $`P_D(s)\le2K_D(s)`$. Changing labels to $`u=s(i)`$ interchanges the prefixes, so $`P_{D^s}(s^{-1})=P_D(s)`$.

### 5. Minor — slot scan notation, zero distances and variants (lines 26, 32, 41–52, 54, 58)

The algebra is valid. The word “exceeds” can fail at zero distance, and case D temporarily uses unequal lengths. Replace the mixed-pair claim at line 26 with

> The coefficient of $`d(r,\ell)`$ in $`K-T`$ is $`[r<\ell<s(r)]-[r\le s(\ell)<s(r)]`$. This is a statement about multiplicities even if $`d(r,\ell)=0`$.

Insert before the charge list and use the indicated potential in Step 3.

> Put $`d(u,S)=\sum_{v\in S}d(u,v)`$. For lists of lengths $`u,v`$ define $`\Psi=\sum_{1\le a\le u,\ 1\le b\le v,\ a<b}d(r_a,\ell_b)`$. In D, deletion of $`q`$ first leaves $`u=m-1`$, $`v=m`$. In B, the bound $`d(r_a,\ell_a)-d(q,\ell_a)\le d(r_a,q)`$ is applied separately for each $`a>k`$ before summing.

Replace line 54 and the weighted conclusion of line 58 respectively with

> Put $`D^s_{uv}=D_{o(u),o(v)}`$. Applying Theorem 1 to $`(s,D)`$ and $`(s^{-1},D^s)`$ and matching inverted pairs yields $`K_D(s)\le\big(T_D(s)+T_{D^s}(s^{-1})\big)/2`$.

> For the weighted example, $`K=W^2+2W`$ and $`T=6W`$, so take $`W>4`$. The pair costs $`w_iw_jD_{ij}`$ need not satisfy triangles, and each item occupies one slot in this variant.

## Theorem 1 under stress

[The full reconstruction](../slots.md) derives the charge list from unordered pairs and expands every change of potential. I found no missing sign or endpoint. Here are the checks most likely to expose an error.

* With one fixed endpoint, the moving endpoint pays exactly for an inversion. Among like movers, inversions cost once. A noninversion costs once precisely at $`i<j\le s(i)<s(j)`$ on the right or $`s(i)<s(j)\le i<j`$ on the left. The equality cases at home ranks are essential.
* For an inverted mixed pair, the two slot tests are $`r\le s(\ell)`$ and $`s(r)\le\ell`$. Subtract both from 1. This gives $`+1`$ when both tests fail, $`-1`$ when both hold, and zero otherwise. A double endpoint exchange passes both tests. Mixed noninversions pay nothing.
* The positive mixed term uses the old $`R`$ **minus** a rightward arrival at $`x`$. The negative mixed term uses the new $`R`$ **including** a rightward departure at $`x`$. This gives the correct tie terms in A and D. The like-mover ties furnish $`-d(p,q)`$ in B and C. A fixed slot can lie inside active intervals but changes neither list.
* A needs only nonnegativity. B uses a triangle through the removed rightward item for each shifted row, then nonnegativity. C uses one triangle through each shifted leftward item and a final one through the arriving item, even if the removed column was last. D uses the row triangles of B and then the shifted-column triangles of C on the shortened list, with no final triangle. The two removed indices can be equal or in either order. In D with $`m=1`$ the whole local remainder is zero.
* Symmetry allows unordered coefficients throughout. Distinct items at distance zero remain distinct slots. No step uses separation, and the identity and the all-zero pseudometric both give equality. With positive distances, the first nonfixed event is A and forces strictness. The reversal of three items in line 17 proves sharpness. Dropping triangles permits $`K=7>T=6`$ in the four-item example at the end of the clean proof.

## Theorem 2 by hand

Take $`s=(3,1,4,2)`$, so $`o=(2,4,1,3)`$. For distinct items use distance 1 within $`\{1,2\}`$ and $`\{3,4\}`$, and $`q`$ across. At $`q=5`$ each nontrivial triangle has sides $`1,5,5`$. More generally the construction is a metric for $`q\ge1/2`$. The inversion list is $`(1,2),(1,4),(3,4)`$, hence $`K=1+q+1`$.

| Payer | Slots in travel order | Final occupants | Cost at $`q=5`$ |
|---|---|---|---:|
| 1 | 1, 2 | 2, 4 | $`1+5=6`$ |
| 2 | 2 | 4 | $`5`$ |
| 3 | 3 | 1 | $`5`$ |
| 4 | 4, 3 | 3, 1 | $`1+5=6`$ |

Thus $`T=4q+2`$ and $`T-3K=q-4`$. At 5 this is **$`22-21=1`$**. As $`q`$ grows, $`T/K`$ tends to 4. Equivalently, scale by $`1/q`$ and let the within-block distances fall to zero.

I also checked the extra readings claimed in lines 58–64. For the four-item example the per-item sums are

| Evaluation | $`K`$ | Slots $`T`$ | Prefixes $`P`$ |
|---|---:|---|---|
| Forward | 7 | $`(6,5,5,6)`$ | $`(6,1,1,6)`$ |
| Inverse, fixed matrix | 15 | $`(5,6,6,5)`$ | $`(5,10,10,5)`$ |
| Inverse, traveling matrix | 7 | $`(1,6,6,1)`$ | $`(1,6,6,1)`$ |

Both fixed-matrix averages are 22, including $`(14+30)/2`$ for (10). With traveling data they are 18 for slots and 14 for prefixes. The four-item example therefore does not witness failure for those last two.

* For $`(2,4,5,1,3)`$ with blocks $`\{1,3,4\},\{2,5\}`$ and cross cost 21, the inversion costs sum to $`1+21+1+1+21=45`$. Forward slots give $`(1,22,42,43,22)`$ and traveling inverse slots give $`(23,21,42,42,22)`$. The average $`(130+150)/2=140>135`$ checks.
* For $`(2,4,1,5,3)`$ with blocks $`\{1,2,4\},\{3,5\}`$ and cross cost 20, the four inversions all cost 20. Forward slots give $`(20,21,21,1,40)`$ and fixed-matrix inverse slots give $`(2,1,21,21,1)`$. Their average $`149/2<80`$ checks.
* For $`(2,4,1,3)`$ with weights $`(1,W,W,1)`$, inversion costs are $`W,W^2,W`$ and slot costs are $`W,2W,2W,W`$. This checks the specified weighted variant.

## Exact counterexample search

I wrote [a rational simplex solver](exact_lp.cpp), [a separate certificate verifier](verify_lp.py) and [a formal coefficient check](check_charges.py) from scratch. I did not read, import or run any program in the source tree.

For each permutation let $`a,b`$ be the edge coefficient vectors of the numerator and denominator, first $`(K,T)`$ and then $`(T,K)`$. One variable $`z_{ij}`$ represents each unordered pair. The LP is
```math
\max a^\top z,\qquad z\ge0,\quad
z_{ij}-z_{ik}-z_{kj}\le0\quad(i<j,\ k\ne i,j),\qquad b^\top z\le1.
```
There are $`\binom n2`$ variables and $`3\binom n3`$ triangle rows. No cut-metric restriction or upper bound on individual distances was imposed. The cap allows a feasible origin even for the identity. A zero denominator with positive numerator would give an unbounded ray. All LPs had finite certificates. For nonidentity permutations the optimum saturates the cap by homogeneity. At the identity both objectives vanish and no ratio is reported.

The solver uses integer tableaux with a common denominator, exact checked divisions, bounds on intermediate arithmetic and Bland's pivot rule. It emits a feasible distance vector and dual row prices for each LP. The Python verifier generates the permutations again, builds both coefficients by testing each pair, and checks the primal constraints, nonnegative prices $`y`$, $`A^\top y\ge a`$ for the full row matrix $`A`$, and equality of primal objective and final-row price. All checks use integers after clearing denominators. Weak duality then certifies every optimum independently of pivot choices.

The feasible distances are pseudometrics. Every such optimum with positive denominator is approached by genuine metrics by adding $`\varepsilon`$ times the discrete metric, with rescaling if needed. Thus the LP maxima are exactly the suprema for genuine metrics. This is also why strict counterexamples could not be lost on the boundary.

| $`n`$ | Permutations | $`\sup K/T`$ | Number reaching this LP value | Least $`C`$ in $`T\le CK`$ | Number reaching this LP value |
|---:|---:|---:|---:|---:|---:|
| 1 | 1 | undefined | — | 0 by convention | — |
| 2 | 2 | $`1/2`$ | 1 | 2 | 1 |
| 3 | 6 | 1 | 1 | 3 | 2 |
| 4 | 24 | 1 | 8 | 4 | 1 |
| 5 | 120 | 1 | 54 | 4 | 8 |
| 6 | 720 | 1 | 374 | 4 | 52 |
| 7 | 5040 | 1 | 2811 | 4 | 333 |

Counts refer to nonidentity permutations whose individual closed-cone optimum equals the size-wide value. For $`n=1`$ any $`C`$ works, and 0 is the least nonnegative choice. All **11,826** LP certificates passed, including the two trivial LPs at each identity. The formal check independently verifies $`\sum c_x=K-T`$ and the expansion of each $`c_x+\Delta\Psi`$ into signed distances and triangle slacks. It passed **40,319** slots in **5,913** permutations, comprising 5,913 fixed, 12,454 A, 4,749 B, 4,749 C and 12,454 D. It also tested the upper-bound matching in both directions.

The compressed certificates (working file, regenerated below) can be verified directly with `gzip -dc lp-certificates.txt.gz | python3 -B verify_lp.py`. Each line gives the rank tuple, ratio, common denominator, objective numerator, distance numerators in lexicographic pair order, then pairs of zero-based row number and nonzero dual numerator. Triangle rows are ordered by the long side and then the intermediate item. The cap comes last.

To reproduce from scratch in this directory with a C++17 compiler and Python 3, run

~~~bash
export TMPDIR="$PWD"
g++ -std=c++17 -O3 exact_lp.cpp -o exact_lp
./exact_lp | python3 -B verify_lp.py
python3 -B check_charges.py
~~~

## Sharp upper bound

**Claim.** For every permutation and pseudometric, $`T\le4K`$. Theorem 2 supplies the matching lower bound on the constant for every $`n\ge4`$, by appending fixed points and extending the metric, for instance by placing the extra items in the first block.

**Proof.** Consider just payments by rightward movers. For a payer $`j`$ the term $`d(j,i)`$ occurs exactly when $`j\le s(i)<s(j)`$. If $`i>j`$, charge that cost directly to inversion $`(j,i)`$. Otherwise $`i<j`$. Define the lists
```math
U_j=\{i<j\mid s(i)\ge j\}\quad\text{in decreasing order of }s(i),
\qquad
V_j=\{k\ge j\mid s(k)<j\}\quad\text{in increasing order of }s(k).
```
They have the same size by conservation across the cut before $`j`$. Match equal list indices. These lists use **all** items across the cut, even ones giving no term at $`j`$. For a charged term with $`i<j`$, let $`k`$ be the mate of $`i`$. Then
```math
i<j<k,\qquad s(k)<j\le s(i)<s(j).
```
Indeed $`k=j`$ is impossible since $`j`$ moves right. Route $`d(j,i)\le d(j,k)+d(i,k)`$ to the two indicated inversions.

An inversion $`(u,v)`$ is charged at most once in each of two roles.

1. **Payer $`u`$.** A direct charge requires $`s(v)\ge u`$, while a routed charge with $`j=u,k=v`$ requires $`s(v)<u`$. These are disjoint, and the matching at $`u`$ is injective.
2. **Earlier item $`u`$.** Suppose $`i=u`$ is matched to $`k=v`$ for terms at $`j<j'`$. At $`j'`$ the index of $`i`$ in $`U`$ must strictly increase. Every old predecessor has final rank greater than $`s(i)\ge j'`$ and remains a predecessor, and $`j`$ becomes a new predecessor since $`s(j)>s(i)`$. Meanwhile the index of $`k`$ in $`V`$ cannot increase. Every predecessor at $`j'`$ has label at least $`j'`$ and rank below $`s(k)<j`$, so it was already a predecessor at $`j`$. Equal indices at both matches are impossible.

This bounds all rightward payments by $`2K`$. Reflect both axes by $`\rho(t)=n+1-t`$, using $`\rho s\rho`$ and distances $`d(\rho(u),\rho(v))`$. Inversions retain their costs and the original leftward intervals become rightward intervals with the same endpoint convention. Thus leftward payments also cost at most $`2K`$. Adding proves the claim.

For positive distances and a nonidentity permutation the bound 4 is strict. An adjacent descent gives an inversion with no intermediate $`j`$, so the second role is unavailable for that inversion. For $`n=2`$ the only swap costs $`2K`$. For $`n=3`$ all transpositions cost at most $`2K`$, and up to reflection the only other case is $`(2,3,1)`$. Here $`K=d_{13}+d_{23}`$ and $`T=2d_{13}+d_{23}+d_{12}\le3K`$ by a triangle. Taking $`d_{12}=d_{13}=1`$, $`d_{23}=\varepsilon\downarrow0`$ proves sharpness of 3.

## Earlier proofs

I found **no earlier proof of the directed slot inequality** in this search. The search cannot establish priority. I searched the paper title, both authors' names, the conjecture, generalized Diaconis–Graham inequalities, element similarity and dissimilarity, Kendall and footrule. I checked [Kumar's publication record for this paper](https://research.google/pubs/generalized-distances-between-rankings/), [Vassilvitskii's paper and slide links](https://theory.stanford.edu/~sergei/), and titles returned for [Kumar](https://www.semanticscholar.org/author/1683442) and [Vassilvitskii](https://www.semanticscholar.org/author/1749789). I screened the [Semantic Scholar citation list](https://www.semanticscholar.org/paper/16b2898fa216e6ec761dcceeeeea44116d736729#citing-papers) by title and keywords in available abstracts. The query returned 342 citing records, 179 with abstracts.

I checked the definitions or problem statements of several close leads.

* [Dasdan, §§4–5, Theorem 5.2](https://arxiv.org/pdf/1804.05420#page=4) uses item-weighted displacement and the arithmetic mean of two item weights on inversions. These inputs do not supply arbitrary pair distances at crossed slots.
* [Farnoud, Milenkovic and Touri, equation (22)](https://arxiv.org/pdf/1212.1471#page=24) use a function of two ranks and discuss costs of adjacent positions. [Farnoud, Su, Puleo and Milenkovic](https://arxiv.org/pdf/1307.4339#page=2) allow candidate similarities but minimize the cost of a sequence of transpositions.
* [Piek and Petrov](https://arxiv.org/pdf/2412.18400) study weighted Kendall geometry. [Durand](https://arxiv.org/pdf/2602.21332#page=3) treats footrule aggregation with candidate lengths and weights. I found no comparison with the directed sum in either.

## What I did not check

* I did not referee the surrounding note, the other audit, or any source programs. I did not verify the extension's historical count of 40,358 test instances. The independent counts above measure different things.
* I did not audit the rest of the WWW paper, settle the general weighted conjecture, or test all interpretations of $`F^*`$. I checked the extra examples and prefix claims in the extension. The exact LPs address only $`K_D`$ and directed $`T_D`$ with unit weights, through $`n=7`$.
* I did not establish the authors' intent, the history of the version change or an official correction. The interpretation and proposed typo repair are inferences from the two PDFs and the talk.
* I did not read every citing work in full, search unpublished material, or establish novelty of either proof.
