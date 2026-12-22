SOUND WITH FIXES

*This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here.*

*Notes in square brackets were added later. The report examines EXTENSION.md, a draft that is now part of [proof.md](../proof.md) with the same numbers for its theorems and propositions. Line numbers refer to that draft. The enumeration program it could not see is [enumerate_graphs.py](../audit-opus/enumerate_graphs.py), renamed since. A few working terms in the prose were replaced by plain ones.*

## Errors, overstatements and exact replacements

The three numbered theorems and both numbered propositions survive for positive part sizes with their stated restrictions. I found no wrong exception, failed decimal bound or missing size in those results. The title, source attribution and some proof and verification language need correction. Line numbers refer to the unchanged `EXTENSION.md`.

### 1. Scope of the results (lines 1, 3, 20, 23, 36, 38)

“Almost every pair” is unsupported for ordered sizes. The main region has limiting density only one half in growing squares. The other results do not establish density one. The description of $`H`$ as optimal at the sizes listed below also takes in explicit counterexamples. Use the following title and opening qualification.

[Applied: the new title and opening of proof.md.]

Use these entries in the status table.

[Applied: two status entries in proof.md, Section 1, which stress even $`n_0`$ and numerical evidence.]

Use “At every listed exception $`H`$ beats $`T`$ **in the comparison in which the exception is listed**.” For example $`(5,7)`$ is a loss only in (a). Replace line 38 with “At $`(5,7)`$ a different tree beats $`H`$ for the Euclidean all-vertex score (see ‘Further sizes’).”

### 2. Root maximum and monotonicity (lines 83, 119, 121)

The maximum assertion is true. Its proof skips the first-part check and a bound for the far endpoint. Replace the first sentence on line 83 with the following.

[Applied: the paragraph "The root is the largest entry" in proof.md, Section 3.]

“All other quantities are increasing” is false for gap numerators and scores. Replace that sentence with the following.

[Applied: three sentences in proof.md, Section 3, on how the interval bounds are formed.]

Line 121 is true but leaves an easy boundary question open. A stronger replacement is proved below.

> For $`n_0=2`$ and every $`n\ge4`$, $`H`$ beats $`T`$ in the Euclidean and maximum-normalized first-part scores and in the unit root coordinate. In the sum-normalized first-part score $`H`$ wins for $`4\le n\le12`$ and $`T`$ wins for $`n\ge13`$. Thus (c) cannot include $`q=1`$.

### 3. Theorem 2 lower bound (lines 140–150)

The tangent estimate needs a nonnegative multiplier. Merely taking $`k\ge0`$ does not suffice. For example $`n_0=10,n_1=3`$ gives $`k=0,d=2,\delta=4+\sqrt{18}`$. The two displayed factors are then both negative and their product exceeds 30, whereas $`\sqrt2 C\le12`$. This does not affect the asymptotic result. Replace “Hence” before the product by the following.

[Applied: the sentence on the positive numerator $`A`$ in proof.md, Section 4.]

Line 150 claims more than an asymptotic construction proves. Replace with “This construction attains the stated bounded-error estimate. We do not determine the exact maximum or classify the maximizers in general.”

### 4. The 1997 conjecture and the two choices of root side (lines 154, 164)

I read the [open scan of Borgatti and Everett, §§5.3–5.4 and 6](https://www.bebr.ufl.edu/sites/default/files/Borgatti%20and%20Everett%20-%201997%20-%20Network%20analysis%20of%202-mode%20data.pdf#page=14). The quotation on line 154 is accurate. The unqualified identification with $`H`$ overstates the source. Replace the paragraph after the link with the following text, retaining the citation.

[Applied: the second paragraph of proof.md, Section 5.]

The source counts geodesics for endpoints from **both** parts, including mixed pairs. It uses own and opposite part sizes, gives two cases and reports both modes in Table 2. The roles can be exchanged. There is no demand for two simultaneous maximizing roots in one graph or a formal ordered-root quantifier in the quoted sentence. Page 258 switches terminology to betweenness *centralization* when explaining their calculation. Pages 259–260 distinguish a center in each mode, a single overall center and within-mode sums. Page 263 explicitly leaves eigenvector centralization results unreported. The p. 257 conjecture concerns a coordinate. It cannot be cited as a formal statement of the six variants here. The p. 256 pointer to [Fig. 7, p. 251](https://www.bebr.ufl.edu/sites/default/files/Borgatti%20and%20Everett%20-%201997%20-%20Network%20analysis%20of%202-mode%20data.pdf#page=9) leads to the empirical network.

**Why the reading is decisive here.** Write $`a=n_0,n=n_1,q=a-1`$. For $`a\le n`$ their formula is $`\binom{N-1}{2}-q`$. Every nonroot edge costs the root the entire contribution of its endpoint pair. There are at least $`q`$ such edges by connectivity. Equality requires exactly $`q`$, hence a tree with the root adjacent to all $`n`$ opposite vertices. Two leaves at one neighbor would lose another pair, so all leaves must attach distinctly. Conversely that tree attains the bound. Thus $`H`$ is forced up to rooted isomorphism. Even for a global choice of root, the larger side when $`a<n`$ loses at least $`n-1>q`$ pairs. Since the root is the largest entry of $`H`$, Theorem 3 also defeats that global reading in its winning range.

For $`a>n`$ the printed value is $`2(a-1)(n-1)`$. In a depth-two tree with leaf loads $`r_i`$, the actual value is $`\binom{N-1}{2}-\sum_i\binom{1+r_i}{2}`$. The printed value matches loads $`a-n,1,\ldots,1`$. At $`(18,14)`$ it gives 442, while balanced loads $`2,2,2,1,\ldots,1`$ give 445. Thus the printed maximum is itself false there. The balancing language is suggestive but cannot settle this discrepancy.

Replace line 164 with the following.

[Applied: the paragraph "Their own data" in proof.md, Section 5. The two coordinates are $`0.7039244942\ldots`$ for $`T`$ and $`0.6929288588\ldots`$ for $`H`$.]

Specifically, if the last two percentages are $`A,B`$, the implied divisor is $`A/(B\sqrt2)`$, using the p. 257 normalization. Intersecting $`[(A-.005)/((B+.005)\sqrt2),(A+.005)/((B-.005)\sqrt2)]`$ over all 14 event rows gives approximately $`[0.69289982,0.69316205]`$. E8 and E9 determine the endpoints. This does not identify an exact divisor. The other 18 rows use the reverse orientation and do not even admit a common divisor under ordinary nearest-hundredth rounding (rows 10 and 18 already conflict). [Table 2 is on p. 258](https://www.bebr.ufl.edu/sites/default/files/Borgatti%20and%20Everett%20-%201997%20-%20Network%20analysis%20of%202-mode%20data.pdf#page=16).

### 5. Scalings and disconnected graphs (lines 170, 177, 181, 187)

Specify $`\kappa=+\sqrt{1/2+1/\sqrt5}`$. The claim about “the one natural scaling” has no defined scope. In fact once $`H`$ wins at exponent $`1/2`$ at $`(3,7)`$, its larger eigenvalue gives every larger exponent as well. Replace the first two sentences on line 177 with the following.

[Applied: the last paragraph of proof.md, Section 6.]

The disconnected interpretation needs to be distinguished from the connected 1997 question. Replace line 181 with the following.

[Applied: the opening of proof.md, Section 7.]

Begin line 187 with “For $`n_0\ge2`$, the star …”. Without that condition it equals $`H`$ when $`n_0=1`$. Proposition 5 itself has the right strictness condition.

### 6. Exact code and reproducibility (lines 195, 199–231)

In `exact_extra.py:44` the denominator choices require nonnegative numerators. Two trials, $`(9,7,7)`$ and $`(10,7,7)`$ in $`(n_0,n_1,e)`$ order, have negative scores. Their returned intervals happen to contain my independent enclosures, but the endpoint rule alone does not prove that. All nine selected winners and all nine baselines have positive numerators. The defect does **not** undermine the nine certificates. Replace the return at line 44 with the following.

[Applied: `exact_extra.py` now takes the smallest and largest of all four endpoint quotients.]

For line 195 use “Keep $`e`$ leaves at $`w_{n_1}`$. Distribute the remaining leaves evenly over $`w_1,\ldots,w_{n_1-1}`$, assigning $`w_1`$ a minimum load of these leaves.” This matters for reproducing the witnesses. The code initially counts the bridge at $`w_1`$.

Replace the second docstring line of `exact_two.py` with “Exact rational bounds for unscaled scores and a direct test for scaling by lambda. The square-root scaling follows for the stated wins by eigenvalue ordering. The optional numerical cross-check needs NumPy.” There is no direct square-root scaling loop.

The numerical programs named in the document are absent here. Replace the final paragraph with the following.

[Applied in a different form. The missing programs are now included, and verify.sh runs them.]

In the numerical map replace “So ten is the smallest order” with “The search indicates that ten is the smallest order for Euclidean all-vertex failure.” Replace “$`H`$ is optimal exactly at” with “The search suggests that $`H`$ is optimal exactly at”. The section heading already signals this distinction.

## Proof checks supporting the verdict

### Theorem 1 and the six conventions

Here $`n\ge4,\ 1\le q\le n-3,\ k=n-q\ge3,\ j=k-1\in[2,n-2]`$. The two trees are connected with $`N-1`$ edges. In $`H`$, the $`q`$ first-part leaves have distinct parents. The opposite values are $`(1+\beta)/\sqrt Z`$ and $`1/\sqrt Z`$. The two first-part equations give $`Z=n+q\beta`$ and $`\beta(Z-1)=1`$. Thus $`1/(n-1)\ge\beta\ge1/n`$ by $`q\beta\le1`$. This gives exactly the stated $`P_H,S_H,R_H`$.

In $`T`$ the opposite entries are $`(1+b)/\sqrt z`$, $`n-2`$ copies of $`1/\sqrt z`$, and $`(b+(q-1)c)/\sqrt z`$. Substitution yields all three displayed equations. For $`q=1`$, $`c=b/z`$ is auxiliary and the last opposite entry is still $`\sqrt z\,c`$. The bracket in $`f`$ starts at $`D/k`$ and has derivative $`1+(q-1)/(k+b)^2>0`$. Thus $`f`$ increases from $`-1`$ to infinity on the nonnegative axis. The resulting positive vector is principal by connectivity. From $`c=b/(k+b)`$, $`b<k/D`$, and $`k+q-1=n-1`$ follow the stated bounds on $`c,\zeta,Q`$. Summing the root neighbors and the far endpoint separately verifies $`S_T`$, and direct sums give $`P_T,R_T`$.

For blocks $`x,w`$, $`\lambda\|x\|^2=x^{\mathsf T}Bw=\lambda\|w\|^2`$. With the root set to 1, the denominators in order are $`\sqrt{2R},1,S`$ for **either** numerator $`N-S`$ or $`n_0-P`$. The peak check in fix 2 includes $`(2,4)`$. The tangent bound for $`(1+s)^{-1/2}`$ follows from second derivative $`3(1+s)^{-5/2}/4>0`$.

* $`N-S_H\ge n-\sqrt{n+1}>0`$. Under (I), $`N-S_T`$ is larger and at most $`n+q`$. The tangent loss after removing the common $`\sqrt2`$ is at most $`(n+q)Q/2<g`$, and $`R_H\ge1`$. The other scores are $`N-S`$ and $`N/S-1`$, both decreasing in $`S`$.
* Under (II), $`0<q-q\beta<q-\zeta\le q`$. The corresponding tangent loss is at most $`qQ/2<q\beta-\zeta`$. This also proves the maximum-normalized comparison directly. For the sum scale, (I) gives $`S_T<S_H`$ in addition to the strictly larger positive numerator. Restricting the sum of gaps does not restrict the normalizing sum.

### Bounds and constants for the infinite range

For $`n\ge64`$, $`M/n\ge123/128`$, $`D-jM=j/2-1\ge0`$. Thus $`b\le3/(2M)<1`$, $`z\le n`$ and $`Z\le n+1`$. The rationalized difference of square roots has positive numerator at least $`1-3/(2M)`$, so using the upper denominator $`2\sqrt{n+1}`$ is valid. The other subtractions cost at most $`(n-1+\sqrt n)/(jM)`$. For (I), use $`(n+q)/2\le n`$ and
```math
Q\le M^{-2}\big[(1+1/j)^2+(q-1)/j^2\big]
\le M^{-2}\big[9/4+q/j^2\big].
```
This gives precisely $`\Phi+\Psi`$ as a lower bound on the margin. With $`A=(n-1+\sqrt n)/M-n/M^2>0`$, $`B=n(n-1)/M^2>0`$, the nonlinear terms of $`\Phi`$ are $`-A/j-B/j^2`$, with second derivative $`-2A/j^3-6B/j^4<0`$. Hence the endpoint minimum suffices.

The following checks use exact comparisons at 64 (also in the checker's `constants()` function). The displayed decimals in the middle column are approximate.

| Quantity | At 64 | Required bound |
|---|---:|---:|
| $`(1-3/(2M))\sqrt{n/(n+1)}/2`$ | .484038 | $`>.484`$ |
| $`9n^2/(4M^2)`$ | 2.436645 | $`<2.44`$ |
| $`3/n,\ (n-1)/(2M),\ \sqrt n/(2M)`$ | .046875, .512195, .065041 | $`<.047,.513,.066`$ respectively |
| $`n(n-3)/(4M^2)`$ | .258047 | $`<.259`$ |
| $`L(1+3.5/\sqrt n),\ L=n^2/((n-2)M)`$ | 1.544191 | $`<1.55`$ |
| $`L^2`$ | 1.153948 | $`<1.2`$ |
| $`9/(8M)`$ | .018293 | $`<.019`$ |
| $`n(n-1)/((n-3)M),\ 9n/(4M^2),\ 2n/((n-3)^2M^2)`$ | 1.074770, .038073, .0000091 | $`<1.08,.04,.01`$ respectively |

The first row increases. The remaining quantities decrease by factoring into positive decreasing ratios $`n/(n-c)`$, inverse powers, and terms such as $`1+1.5/M`$ and $`1+2/(n-3)`$. For the fourth row the derivative has sign $`7.5-2n`$. Thus none of the decimal checks relies on sampling.

* $`2.44/8=.305`$, giving $`\sqrt n\,\Psi\ge.179>.17`$. At $`j=2`$ the four deductions leave .115, above .11.
* At $`j=n-2`$, $`q=1`$. The common numerator after multiplication by $`n(n-2)M`$ is $`-3.5n+5-n\sqrt n`$. The remaining negative term is $`-L^2/n^3`$. Since $`1.55/64<.0243`$ and $`1.2/8^5<.0001`$, the margin is at least $`(.17-.0243-.0001)/\sqrt n>.14/\sqrt n`$.
* For (II), replace $`q(q-1)`$ by $`q^2`$ in the same bound for $`qQ/2`$, obtaining $`X`$. With $`h=n-1`$, the second derivative of $`(h/j-1)^2`$ is $`2h(3h-2j)/j^4`$, positive throughout $`[2,n-3]`$. Its negative multiple and the negative reciprocal are concave, and the other terms are affine. At $`j=2`$, $`q=n-3<M`$ bounds the last two costs by $`9/(8M)`$ and $`1/8`$. The lower bound is .296, above .29. At $`j=n-3`$, $`q=2`$ and the last table row leaves $`nX\ge.87`$.

**Boundary $`q=1`$.** Subtracting the two quadratic equations gives
```math
b-\beta=\frac{2\beta}{n-3+b+\beta}>0 .
```
Hence (II) fails. Both $`1-x`$ and $`(1-x)/\sqrt{1+x^2}`$ decrease on $`[0,1]`$, and $`R_T>R_H`$. This proves the three losses in fix 2 for all sizes. The sum score favors $`T`$ exactly if $`g>(b-\beta)S_H/(1-\beta)`$. For $`n\ge64`$, $`b-\beta\le2/((n-1)(n-3))<3/n^2`$, $`S_H\le2+\sqrt{n+1}<2\sqrt n`$, and $`1/(1-\beta)\le4/3`$. The right side is below $`8/n^{3/2}\le.125/\sqrt n`$, while the (I) margin alone exceeds $`.14/\sqrt n`$. The finite check supplies the switch at 13. Part (c) expressly excludes this case.

### Theorem 2

The neighbor sum and the root alone give $`C\le(N-1-\lambda)y_v`$. Rayleigh's quotient for $`BB^{\mathsf T}`$ on the ones vector gives $`\sum_w\deg(w)^2/n_0\ge n_1/n_0`$ since there are no isolates. Replace $`\lambda`$ first, then use $`y_v\le1/\sqrt2`$ since $`N-1\ge n_1\ge\sqrt{n_1/n_0}`$. The same argument with the star subgraph gives the upper bound for $`H`$. At fixed $`n_0`$, the equations for $`H`$ still hold for $`n_1\ge n_0`$ since the leaves have distinct parents. They give $`q\beta=O_{n_0}(1/n_1)`$, $`\sqrt Z-\sqrt{n_1}=q\beta/(\sqrt Z+\sqrt{n_1})`$, and $`R_H-1=O_{n_0}(n_1^{-2})`$. The norm correction costs only $`O_{n_0}(1/n_1)`$.

For the construction write $`n=n_1`$. The remainder in $`n-1-\lceil\sqrt n\rceil=n_0k+r`$ satisfies $`0\le r<n_0`$, so $`d=\lceil\sqrt n\rceil+r`$ is in the claimed interval. The common neighbor contributes $`J`$, private neighbors the diagonal, and the edge count is $`n_0+m+qk=N-1`$. The first and other rows give $`\delta=1+qt=(\delta+d)t`$, hence $`0<t<1`$, $`1\le\delta\le n_0`$, and $`t\le n_0/\sqrt n`$. Since $`m=(n-1+qd)/n_0`$, the stated upper bound on $`\mu`$ follows. Rationalizing the square root gives the bounded error. Opposite entries sum to $`(m+ktq+\delta)/\sqrt\mu`$, bounded as stated because $`k+1\le m+1\le\mu`$. Apply fix 3. The three costs are respectively $`O_{n_0}(n^{-1/2}), O_{n_0}(1), O_{n_0}(1)`$. Subtraction and division by $`\sqrt2`$ give exactly the stated leading deficit for $`H`$.

### Theorem 3

The norm identity makes the strict test $`Q<q\beta^2`$. With $`D\ge jM`$, $`\beta\ge1/n`$, the proposed sufficient test follows. The factor is at most $`(128/123)^2<1.084`$. The bracket simplifies to $`1+2/j+q/j^2`$. For $`q=2`$ it is at most $`1+2/61+2/61^2<1.04`$, and $`1.084\cdot1.04<2`$. For $`q,j\ge3`$ it is at most $`5/3+q/9\le2q/3`$. For $`j=2`$, $`q\ge61>24`$ gives $`2+q/4<q/3`$. Both latter bounds remain strictly below $`q`$ after multiplication by 1.084. These cases exhaust the domain.

### Propositions 4 and 5

For $`D_\ell`$, the opposite Gram matrix has diagonal $`\ell+2`$ and off-diagonal 2. Its unit-full-vector opposite entries are both $`1/2`$, giving $`\lambda_D^2=\ell+4`$, root $`1/\lambda_D`$ and first-part sum $`(\ell+2)/\lambda_D`$. For $`H`$, subtract $`(\ell+1)I`$ from the opposite Gram matrix to obtain rows $`(1,1),(1,0)`$ with the heavier branch first. The opposite entries $`s,t`$ satisfy $`s/t=\varphi`$, $`s^2+t^2=1/2`$, $`s+t=\kappa`$, and $`s=\kappa\varphi/(1+\varphi)`$. The root is $`\kappa/\lambda_H`$, the first-part sum is $`((\ell+1)\kappa+s)/\lambda_H`$, and $`N=2\ell+4`$. These yield both printed formulas. The root need not be the global maximum here. Only the Euclidean score at the designated vertex is used.

For $`\ell\ge1`$, $`(\ell+2)^2>\ell+4>\ell+1+\varphi`$ gives positivity and strict eigenvalue ordering. Also $`2+1/(1+\varphi)=4-\varphi<1+\varphi`$. Thus the sufficient inequality is exactly $`(1-\kappa)(u^2-u)>2`$. Squaring gives $`.9733^2>1/2+1/\sqrt5`$, and $`.0267(85-\sqrt{85})>2.023>2`$. The left side increases thereafter. Thus $`\ell\ge81`$ overlaps the exact wins $`44\ldots89`$, with losses $`1\ldots43`$ at exponent zero. Positive scores and $`\lambda_D>\lambda_H`$ give all real $`\alpha\ge0`$ in the winning range.

For disconnected graphs with an edge, $`\lambda\ge1`$ by the edge subgraph. Equal part norms use only the block equations and $`\lambda>0`$, even with tied components. Nonnegativity gives $`C\le(N-1-\lambda)y_v\le(N-2)y_v\le(N-2)/\sqrt2`$. The two edge endpoints have value $`1/\sqrt2`$ in the attaining example, including $`N=2`$. For $`H`$ with $`n_0\ge2`$, another positive first-part entry forces strictness since $`N-2>0`$. The star comparison also follows from $`\lambda_H^2=n_1+\sum_{u\in P_0\setminus\{v\}}y_u/y_v>n_1`$ by the root row of the Gram matrix. Its isolated-vertex competitor has first-part sum $`1/\sqrt2`$ and opposite sum $`\sqrt{n_1/2}`$.

## Independent computation and comparison with the author's files

I wrote and ran **audit_check.py** before reading any of the author's Python files. Reproduce with **python3 -B audit_check.py**. It builds rooted trees from repeated branches, brackets the adjacency eigenvalue directly with dyadic rationals, reconstructs every entry by depth, checks the actual maximum, and sums squares on **both** sides. It uses neither the two scalar root formulas nor the part-norm shortcut. I later added signed interval division, checks of the decimal constants and the numerical table.

For a trial $`x`$, elimination in $`xI-A`$ gives a pivot $`p=x-\sum 1/p_{\rm child}`$ counting multiplicities. All pivots are positive exactly for $`x>\rho(A)`$ by positive definiteness. The final lower endpoint is checked to have positive nonroot pivots. On that interval the reciprocal pivots decrease by induction. At the eigenvalue they are child-to-parent ratios, so products bound all entries. In $`D_\ell`$ the two twin roots agree by symmetry. Their normalized sum couples to the neighbors with weight $`\sqrt2`$, doubling the first-level pivot contribution. In original coordinates with each twin set to 1 the first-level values are twice the reciprocal pivots. The antisymmetric direction has eigenvalue zero. Integer square roots enclose norms, and all four endpoint quotients are considered.

| Test | Independent result |
|---|---|
| All-vertex Euclidean | 9 strict losses, exactly (a) |
| All-vertex maximum and sum | 5 strict losses each, exactly (b) |
| First part, $`q\ge2`$ | 3 strict losses each, exactly (c) |
| First part, $`q=1`$ | 60, 60 and 9 losses in Euclidean, maximum and sum order as in fix 2 |
| Unit coordinate, $`q\ge2`$ | 8 strict losses, exactly Theorem 3 |
| $`D_\ell`$ | strict switch from loss at 43 to win at 44, no other switch in 1 through 89 |
| Further sizes in document order | certified $`e=2,2,2,3,3,4,5,6,7`$ |

The count is $`\sum_{n=4}^{63}(n-3)=1830`$, giving 10,980 strict score decisions. Removing the 60 pairs with $`q=1`$ leaves 1,770. At $`n=4`$ only $`(2,4)`$ occurs. At $`n=64`$ the analytic arguments start with every permitted $`j`$, including $`j=n-2`$ for (I) and excluding it only where $`q\ge2`$ is assumed. No gap remains.

**Do the author's programs prove the stated finite results? Yes**, with the mathematical justifications above and assertions enabled. I ran all four and separately compared enclosures for both trees in every family pair, the part norms recovered from my coordinates, the scores and eigenvalues in Proposition 4, and every tested extra candidate and baseline. Corresponding intervals overlapped throughout. The strict signs and exception lists agreed.

* **exact_family.py** brackets each increasing zero with a grid of step $`10^{-18}`$, pads both ends by one unit and checks strict signs. The resulting width is $`3\cdot10^{-18}`$. For nonnegative rationals the integer floor before the integer square root preserves the desired lower grid index. The test on positive numerators and the crossed endpoints implement all six divisions correctly. For the peak checks the squared differences $`(1+b)^2-z`$ and $`(1+\beta)^2-Z`$ are convex, hence bounded above by endpoint maxima. Also $`zc^2`$ increases. The complete lists come from reading the output, since the last assertions alone check weaker consequences.
* **exact_coord.py** compares increasing squared part norms with reversed ordering for coordinates. Its assertion proves strict separation in the loss branch. The printed decimal coordinates are illustrative.
* **exact_two.py** uses the correct reciprocal directions for $`\sqrt5,\varphi,\lambda_H`$ and positive factors in the products. The unscaled loop proves both directions. The separate scaled loop lists successes only. Neither that loop nor the optional numerical eigensolver is needed for the universal exponent claim.
* **exact_extra.py** independently uses the same tree elimination principle as my checker, with explicit adjacency lists and a different grid. Its positive-pivot test, final residual signs and decreasing entry ratios justify the winning comparisons subject to fix 6. The maximum over trial lower bounds proves existence only. For example the $`(5,7)`$ certificate scores about 5.23180539, below the separate numerical map witness at 5.23422.

I also verified the rounded scores of all 14 displayed neighborhood lists and their baselines by exact bounds. In a separate double-precision check through order ten, I enumerated multisets of nonempty neighborhoods on the smaller side, filtered for connectivity, used power iteration on the smaller Gram matrix and evaluated every root on both sides. This covers all graphs up to permutations of the opposite part. The only Euclidean all-vertex failure was $`(3,7)`$, with gap about .05124680 to the best competitor outside the rooted $`T`$ class. The smallest other gap to a competitor outside rooted $`H`$ was about .00305939 at $`(2,8)`$. The reported first failures for the other five conventions and the two scaled optimality observations at $`(3,7)`$ agreed. These enumeration results remain numerical.

## What I did not check

* I did not certify global optimality or minimality by exact enumeration. I did not repeat the larger floating-point searches, the labelled cross-check or the threshold search. The named scripts and threshold output are absent. The optional NumPy branch did not run here.
* I did not audit the original data behind Table 2 or recover unrounded denominators. I checked the printed formulas, figure, wording, and compatibility of the displayed percentages with the proposed divisor.
* I did not establish priority, validate the reported prior searches, resolve the general extremal problem or determine a general larger-side betweenness formula.
