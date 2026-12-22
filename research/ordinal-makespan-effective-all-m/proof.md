# Extending finite ordinal schedules on identical machines

## 1. Statement and conventions

Fix an integer $`m\ge1`$. A word supplies one machine label in $`\{1,\ldots,m\}`$ per rank, starting at the largest job. The same word serves all allowed lengths and receives no size or tie information. An instance is any finite list $`p_1\ge\cdots\ge p_n\ge0`$ of real numbers. A machine's load is the sum of its assigned sizes. The numerator is the maximum load and the denominator $`\mathrm{OPT}`$ is the minimum makespan over all assignments knowing the sizes. The all-zero and empty inputs impose the inequality $`0\le0`$. For a word, take the supremum of ratios on nonzero inputs. Minimize over length-$`H`$ words for lengths through $`H`$ to define $`R_{m,H}`$. Write $`R_m`$ for the analogous infimum over infinite words, serving all finite lengths.

A word has guarantee $`r`$ exactly when it loads every machine by at most $`r`$ on lists packable in $`m`$ unit bins. In one direction the optimum is at most one. In the other, divide any nonzero instance by its positive optimum, attained among finitely many assignments. Padding with zeros preserves every load and the optimum. We use this normalization and padding throughout.

**Extension theorem.** Fix integers $`1\le K<H`$ and put $`N=H-K`$. For *any* word $`a`$ with guarantee $`r`$ through length $`H`$, retain ranks through $`K`$. From its last $`N`$ ranks take frequencies
```math
f_i=\#\{K<j\le H:a_j=i\}/N.
```
There is an explicit period of length $`N`$ to append forever such that the resulting word has normalized load on each machine $`i`$ at most
```math
r+\frac{m}{K+1}+ f_i\frac{m(K+m-1)}{H+m-1}.\qquad\text{(1)}
```
In particular
```math
0\le R_m-R_{m,H}
\le \frac{m}{K+1}+\min\left\{\frac{m(K+m-1)}{H+m-1},
\frac{R_{m,H}(K+m-1)}{H-K}\right\}
\le \frac{m}{K+1}+\frac{m(K+m)}{H-K+m}.\qquad\text{(2)}
```
The finite optimum, word and period are all computable exactly. The second entry of the minimum allows $`H=O(m/\epsilon^2)`$ for error $`0<\epsilon\le1`$. Section 6 gives a different finite optimization requiring only $`O(m/\epsilon)`$ explicit ranks.

The residual-space idea is developed from the [four- and five-machine proof](base/proof.md). For related work on frequencies and covering constraints see the search notes (unpublished note).

## 2. One packable test per prefix

Take any packable first $`K`$ sizes, padding with zeros as needed. Write
```math
P=\sum_{j=1}^K p_j,\quad D=m-P,\quad d=\frac{D}{H+m-1},
\qquad A_i=\sum_{j\le K:a_j=i}p_j .
```
Here $`0\le D\le m`$. Form the sorted test of length $`H`$
```math
q_j=\begin{cases}\max(p_j,d)&j\le K,\\d&K<j\le H.\end{cases}
```
Keep the original offline bins for the first $`\ell`$ jobs strictly larger than $`d`$. Discard the other jobs. For $`d=0`$ the remaining slots are free to assign. Otherwise insert $`H-\ell`$ jobs of size $`d`$ one at a time into any bins with space. Before any insertion the total load is at most
```math
P+(H-1)d=m-md .
```
Some bin thus has space at least $`d`$. This proves true offline packability, including when $`\ell=0`$ or $`\ell=K`$. The sorted test dominates the original first $`K`$ coordinates, so
```math
A_i+N f_i d\le r,\qquad
A_i+ f_i D\le r+f_i(K+m-1)d.\qquad\text{(3)}
```
This proof avoids any assumption that the new jobs are smaller than the old ones. A test that simply appends small jobs without checking the order could change which machine receives each size.

## 3. Period and load

For $`j=1,\ldots,N`$, place the next label at the least $`i`$ whose previous multiplicity is strictly less than $`\lceil j f_i\rceil`$. The caps sum to at least $`j`$, while the previous multiplicities sum to $`j-1`$. The caps are nondecreasing, so the new counts respect all caps. At $`N`$ the caps are integers $`N f_i`$ summing to $`N`$ and are all attained. Repeat the block. For any $`t=uN+v`$ with $`0\le v<N`$, the first $`t`$ tail ranks give counts
```math
C_i(t)\le uNf_i+\lceil vf_i\rceil=\lceil tf_i\rceil\le tf_i+1.
```
All decisions depend only on rank and the chosen word.

For an arbitrary unit-packable instance write $`x_j=p_{K+j}`$, padded by zeros. The tail mass $`T=\sum_{j\ge1}x_j`$ satisfies $`T\le D`$. Summing over the nonzero differences (equivalently telescoping each job's contribution), tail load is
```math
\sum_{t\ge1} C_i(t)(x_t-x_{t+1})
\le f_i T+x_1 .
```
All differences are nonnegative, $`\sum t(x_t-x_{t+1})=T`$ and $`\sum(x_t-x_{t+1})=x_1`$. Also $`(K+1)x_1\le m`$ by the total volume and sorting. If the input ends by rank $`K`$, both tail terms vanish. Adding $`A_i`$ and applying (3) with $`d\le m/(H+m-1)`$ proves (1).

## 4. Finite minimization and quantitative consequences

Enumerate words $`a`$ and offline assignments $`b`$ of length $`H`$. For each $`b`$ use the rational polytope
```math
p_1\ge\cdots\ge p_H\ge0,\qquad
\sum_{j:b_j=l}p_j\le1\quad(1\le l\le m).
```
Their union is precisely the packable set. For each $`a`$ maximize each machine load over each polytope and take the largest value. Minimize over $`a`$. This gives exactly $`R_{m,H}`$ by Section 1. These are bounded nonempty polytopes in $`[0,1]^H`$. A linear optimum occurs where $`H`$ independent inequalities are tight. Indeed at an optimizer of maximal tight rank below $`H`$, perturb in a nonzero direction annihilating the tight rows. Both signs are initially feasible, so the objective is constant along it. Boundedness forces a new independent tight row at an endpoint, a contradiction. Thus enumeration of nonsingular systems, rational elimination and feasibility tests suffice. This makes no efficiency claim.

Restriction of any infinite word gives the lower bound in (2), and likewise $`R_{m,H}`$ is nondecreasing in $`H`$. Apply (1) to a finite minimizer. First, $`f_i\le1`$. Second, the uniform list of $`H`$ jobs of size $`1/\lceil H/m\rceil`$ packs by round robin. Hence
```math
N f_i\le\#\{j\le H:a_j=i\}\le r\lceil H/m\rceil
\le r(H+m-1)/m.
```
This proves the minimum in (2). Its first entry implies the requested inequality since $`K\ge1`$.

Round robin itself gives $`R_{m,H}\le2`$. Its counts through any rank $`t`$ are at most $`t/m+1`$, so the same telescoping calculation gives load at most total volume divided by $`m`$ plus $`p_1\le1`$. For positive rational $`\epsilon\le1`$, take
```math
K=\lceil 2m/\epsilon\rceil,\qquad
N=\lceil 4(K+m-1)/\epsilon\rceil,\qquad H=K+N .
```
Both summands using the second entry are at most $`\epsilon/2`$. In particular $`H\le16m/\epsilon^2`$ since $`K\le 2m/\epsilon+1`$ and $`K+m-1\le3m/\epsilon`$. This also implies the stated $`O(m^2/\epsilon^2)`$. Larger tolerances may use tolerance one. The output includes a rational lower bound, an upper bound within $`\epsilon`$, and one word attaining the upper guarantee at every length.

## 5. Attainment without effectivity

It follows that $`R_m=\lim_{H\to\infty}R_{m,H}`$. To see that an infinite minimizer exists, take one minimizing word for every horizon and inductively retain infinitely many horizons sharing the next letter, dropping horizons too short. At each step one of finitely many letters works. The nested prefixes define a word. On any fixed input some finite minimizer agrees through that length, so its ratio is at most $`R_m`$. This does not compute the infinitely recurring choices or prove exact periodic optimality.

## 6. A smaller optimization with divisible residual volume

For each length-$`K`$ prefix $`a`$ and real vector $`f\ge0`$ with $`\sum_i f_i=1`$, consider
```math
F(a,f)=\max_{p,i}\{ A_i+f_i(m-P)\},\qquad B_{m,K}=\min_{a,f}F(a,f),
```
where $`p`$ ranges over unit-packable sorted prefixes of length $`K`$. For fixed $`f`$ the objective for each machine is affine in $`p`$, so it suffices to use the finite vertex lists of Section 4 at horizon $`K`$. Then for each $`a`$ minimize a variable $`z`$ subject to $`0\le z\le m`$, the simplex constraints and $`A_i+f_i(m-P)\le z`$ for these finitely many tests. This rational polytope is nonempty since $`A_i\le P`$ and $`f_i\le1`$. The same argument yields a rational attaining vector and value.

For every $`H>K`$, (3) for a minimizing length-$`H`$ word implies
```math
B_{m,K}\le R_{m,H}+\frac{m(K+m-1)}{H+m-1}
\le R_m+\frac{m(K+m-1)}{H+m-1}.
```
Let $`H`$ tend to infinity at fixed $`K`$. Conversely use the minimizing prefix of $`B_{m,K}`$, and apply Section 3 with any common positive denominator of its frequencies as period length. We obtain
```math
R_{m,K}\le B_{m,K}\le R_m\le B_{m,K}+\frac{m}{K+1}.
```
The first inequality uses nonnegative residual volume. Also $`B_{m,K}\le B_{m,K+1}`$. Restrict any longer prefix to its first $`K`$ positions and keep its shares. Every shorter test is a longer test with a zero appended, with the same loads and residual volume. Thus $`K=\lceil m/\epsilon\rceil`$ suffices for this alternative optimization. This bound on explicit ranks does not bound the common denominator or give the same rate for the plain finite-horizon optimum.

### Bounding both prefix and period

One can also work with a prescribed period length $`L\ge1`$. Run the cap construction for $`L`$ steps on the optimizing $`f`$, even if $`Lf_i`$ is nonintegral. If $`u_i`$ copies of label $`i`$ are placed, then $`g_i=u_i/L\le f_i+1/L`$ and $`\sum g_i=1`$. **Rebuild** the repeating block using the caps for $`g`$, so Section 3 applies with denominator $`L`$. Thus
```math
F(a,g)\le B_{m,K}+m/L,\qquad
R_m\le B_{m,K}+m/L+m/(K+1).
```
Taking $`K=L=\lceil 2m/\epsilon\rceil`$ bounds both the prefix and period by $`O(m/\epsilon)`$ for a word within $`\epsilon`$ of the optimum. This is a bound on the description of the schedule, independent of search time.

## 7. Exact computation and the independent checks

These details justify the implementation. The constructions of Sections 1–6 need no empirical values.

### Enumerating vertices without listing every offline word

For a horizon $`h`$, consider a vertex in Section 4 with exactly $`s`$ distinct positive sizes $`x_1>\dots>x_s>0`$. Tight order and zero constraints leave $`s`$ free coordinates, one per positive block. The restricted tight bin constraints must span all $`s`$ dimensions. Otherwise some nonzero perturbation preserves all tight rows in both directions. Consequently $`s\le m`$ and there are $`s`$ independent tight bins, giving a square system
```math
Ux=\mathbf 1,\qquad U_{ij}=\text{number of jobs of size }x_j\text{ in bin }i.
```
The rows are nonzero and distinct, with combined count at most $`h`$. In [schedule.py](schedule.py), `tight_systems` lists them in increasing order of (row sum, row), omitting row permutations. The remaining budget always suffices for the remaining rows to have at least the current row sum. The solver keeps nonsingular systems with strictly decreasing positive solution. Each column is used because the matrix is nonsingular.

Starting from the column totals of these bins, `vertices` adds count vectors of the other bins, requiring bin load at most one and overall count at most $`h`$. At each step it retains the old totals as well, representing an empty bin. There can be no more additional nonempty bins than remaining job slots. For each total vector list the jobs in decreasing size and pad with zeros. Every resulting point packs by construction. Its $`s`$ independent tight bin equations and the within-block equalities and trailing zeros determine it uniquely, so it is a vertex for that packing. Every vertex with positive jobs occurs by taking its independent tight bins first. The all-zero vertex is inserted separately.

### Optimizing the shares and pruning words

For each test $`p`$ let $`D_p=m-P`$. A candidate value $`z`$ must dominate all prefix loads $`A_i(p)`$. Subject to this, feasible shares exist exactly when
```math
U_i(z)=\min_{p:D_p>0}\frac{z-A_i(p)}{D_p},\qquad \sum_i U_i(z)\ge1.
```
The zero test makes every minimum nonempty. All caps are nonnegative, so dividing by their sum gives feasible shares if their sum is at least one. Conversely all shares are bounded by these caps.

In `optimize_shares` start at a lower bound dominating all current loads. If the sum of caps is below one, take one minimizing test for each machine. The sum of those particular affine functions has positive slope $`\sum_i 1/D_{p_i}`$. Increase $`z`$ to where that sum equals one. This is necessary for any feasible value, since the caps are at most the selected functions. This step strictly increases $`z`$ and each tuple of tests yields just one such value, so it terminates at the minimum. There is no numerical tolerance.

The search in `optimum` considers canonical words in order of first occurrence of their labels. Machine permutations preserve feasibility and objectives. At a partial word it uses the same full tests and residuals, counting only the assigned jobs in the loads. Every completion only increases these loads pointwise, so the current optimum is a lower bound on every completion. This also justifies passing the parent's bound to each child, taking the maximum with the new loads, and skipping subtrees that cannot improve an incumbent. In the ordinary finite problem only the maximum load is needed. At full words the bounds are the exact objectives.

### Independent finite certificates

[verify.py](verify.py) uses a second enumeration. It takes every offline assignment up to label permutations and writes $`y_j=p_j-p_{j+1}`$, with $`p_{h+1}=0`$. In these invertible coordinates the order inequalities become $`y_j\ge0`$, and bin coefficients are prefix counts. At a vertex with $`s`$ positive coordinates, $`s`$ tight bin rows are independent on their support, by the perturbation argument. The verifier tries all such supports and rows, solves by integer determinants, and checks signs and every bin. Empty bins cannot be tight. It also includes zero.

On these tests the checker rules out strict improvement for each canonical word. For the share optimization, strict improvement at $`z`$ is possible exactly when every load is strictly below $`z`$ and $`\sum_i U_i(z)>1`$. Necessity follows from strict inequalities on the finite list. For sufficiency, the caps are all positive and normalizing them then decreases each strictly. The checker also verifies feasibility at the reported word, the proposed shares and the period's cap inequalities, counts and upper guarantee. For rounded shares it allows the stated $`m/L`$ loss in their test loads. The infinite implication is Section 3. The example checks exercise the implementation and are independent of the general Lean theorems.
