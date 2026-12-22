# Counterexamples to balanced-tree optimality when the opposite part is larger

Both parts are nonempty. We consider finite simple graphs and distinguish the part containing the root. We test the proposed extremal equality under six conventions defined here.

## 1. Setting and results

$`G`$ is a connected bipartite graph with parts $`P_0,P_1`$ of sizes $`n_0,n_1`$, and $`N=n_0+n_1`$. Its positive unit Euclidean principal eigenvector is $`y`$, with eigenvalue $`\lambda`$. For $`v\in P_0`$,
```math
C(v,G)=\sum_{i\in V(G)}(y_v-y_i)=Ny_v-\sum_i y_i .
```

**The tree $`H=H(v,n_0,n_1)`$.** This is the tree proposed as extremal by Krnc, Sereni, Škrekovski and Yilma (Definition 1.1 of the [journal version](https://doi.org/10.1017/nws.2016.14), Definition 2 of the [preprint](https://arxiv.org/abs/1608.04093)). Its root $`v`$ is adjacent to all of $`P_1`$. The other $`n_0-1`$ vertices of $`P_0`$ are leaves spread as evenly as possible over $`P_1`$.

**The tree $`T=T(n_0,n_1)`$,** for $`n_0\ge2,\ n_1\ge3`$. The root $`v`$ is adjacent to $`w_1,\dots,w_{n_1-1}`$. The vertex $`u_1\in P_0`$ is adjacent to $`w_1`$ and $`w_{n_1}`$. The remaining $`n_0-2`$ vertices of $`P_0`$ are leaves attached to $`w_{n_1}`$.

**The six conventions** sum the gaps over all vertices or over $`P_0`$ only, and divide the whole vector by its Euclidean norm, its largest entry or its sum. The conjecture says that the largest score, over all graphs with the given part sizes and all roots in $`P_0`$, is the score of $`H`$ at $`v`$. So one better tree refutes it at that pair of sizes.

| Statement | Status |
|---|---|
| Section 2: the ten-vertex example at (3,7), all six conventions | hand proof, exact arithmetic, and Lean |
| Theorem 1: $`T`$ beats $`H`$ for all $`n_1\ge n_0+2`$, apart from a finite list | hand proof for $`n_1\ge64`$, exact rational arithmetic for $`n_1\le63`$ |
| Theorem 2: the true maximum for fixed $`n_0`$, up to a bounded error | hand proof |
| Theorem 3: $`T`$ also beats $`H`$ in the single root coordinate | same split as Theorem 1 |
| Proposition 4 for $`n_1=2`$, **even** $`n_0\ge90`$ and every $`\alpha\ge0`$ | proved for even sizes by hand from 164 and by exact arithmetic from 90 through 180 |
| Proposition 5: the reading with disconnected graphs allowed | hand proof; the maximum was already used in software in 2001 |
| Proposition 6: nine further size pairs, seven of them with $`n_0\ge n_1`$ | exact arithmetic |
| Small-order optimality and minimality claims in the numerical map (Section 9) | numerical evidence from double-precision enumeration, except where Section 9 says that exact computation has since proved them |

Only Section 2 is formalized in Lean.

## 2. The ten-vertex example

Let $`P_0=\{0,1,2\}`$ and $`P_1=\{3,\dots,9\}`$, with root 0. Both trees have the five pendant edges from 0 to $`5,\dots,9`$. Add the four edges of the indicated path.

| Tree | Path |
|---|---|
| $`H`$ | $`1-3-0-4-2`$ |
| $`T`$ | $`0-3-1-4-2`$ |

In $`H`$, 0 sees all of $`P_1`$, whose degrees are two 2s and five 1s. So this is $`H(0,3,7)`$, and the other tree is $`T(3,7)`$. The change from $`H`$ to $`T`$ moves the edge $`0-4`$ to $`1-4`$.

**Claim.** $`T`$ beats $`H`$ in all six conventions. For the Euclidean all-vertex score the values are $`4.17652190`$ and $`4.12527510`$, rounded to eight places.

**Proof.** Start with root value one and write $`x=(1,b,c,p,q,s,s,s,s,s)`$. Let $`r>0`$, $`z=r^2`$ and $`s=1/r`$.

* For $`T`$, set $`b=z-6,\ c=(z-2)b-1,\ p=(1+b)/r,\ q=rc`$. Require
  ```math
  f_T(r)=(z-1)((z-2)(z-6)-1)-(z-6)=0 .
  ```
  Thus $`rq=b+c`$. The equalities $`r=p+5s`$ and $`rb=p+q`$ follow upon multiplication by $`r`$, using $`6+b=z`$ and $`1+2b+c=zb`$. The remaining rows of the adjacency equation follow from the definitions.
* For $`H`$, set $`b=c=(z-7)/2,\ p=q=rb`$. Require
  ```math
  f_H(r)=(z-1)(z-7)/2-1=0 .
  ```
  Then $`rp=rq=1+b`$ and $`r(p+q+5s)=7+2b=z`$, verifying the remaining rows.

All terminating decimals below denote rationals. The brackets for $`r`$ give **negative left and positive right** values by direct substitution. To check the signs with integers, write $`r=k/10^6,\ D=10^{12},\ u=k^2`$. The numerators after multiplication by $`D^3`$ for $`T`$ and $`2D^2`$ for $`H`$ are respectively
```math
(u-D)((u-2D)(u-6D)-D^2)-(u-6D)D^2,\qquad
(u-D)(u-7D)-2D^2.
```
Continuity therefore gives a root in each bracket. The coordinate enclosures follow by interval substitution.

| Quantity | $`T`$ | $`H`$ |
|---|---|---|
| $`r`$ | [2.499310, 2.499311] | [2.704926, 2.704927] |
| $`b`$ | [.24655, .24656] | [.1583, .1584] |
| $`c`$ | [.0469, .0471] | [.1583, .1584] |
| $`p`$ | [.498, .499] | [.428, .429] |
| $`q`$ | [.117, .118] | [.428, .429] |
| $`s`$ | [.400, .4002] | [.3696, .3698] |

In both trees $`x`$ is strictly positive with unique maximum 1. A positive eigenvector of a connected graph is the principal one, up to scale. Indeed for any eigenpair $`(\mu,w)`$, take $`i`$ maximizing $`|w_i|/x_i=m>0`$. Then
```math
|\mu|\,|w_i|\le\sum_{j\sim i}|w_j|\le m r x_i=r|w_i| ,
```
so $`|\mu|\le r`$. If $`w`$ is also positive, comparison in both directions gives $`\mu=r`$. At a maximum ratio all neighbors must attain the same ratio, so connectedness forces proportionality.

Put $`S=1+b+c+p+q+5s,\ U=1+b+c,\ L=\sqrt{1+b^2+c^2+p^2+q^2+5s^2}`$. The table gives
```math
S_T\le3.914,\quad U_T\le1.295,\quad L_T\le1.460,\qquad
S_H\ge4.019,\quad U_H\ge1.316,\quad L_H\ge1.448 .
```
With $`y=x/d`$, the all-vertex and first-part scores are $`(10-S)/d`$ and $`(3-U)/d`$. For the Euclidean scale,
```math
\frac{10-S_T}{L_T}\ge\frac{6.086}{1.460}>4.15>
\frac{5.981}{1.448}\ge\frac{10-S_H}{L_H},
\qquad
\frac{3-U_T}{L_T}\ge\frac{1.705}{1.460}>1.165>
\frac{1.684}{1.448}\ge\frac{3-U_H}{L_H}.
```
For $`d=1`$ and $`d=S`$, both positive numerators are larger in $`T`$ and its divisor is no larger. This proves all six inequalities. The eight-place decimals are certified by `check.py`, by the method of Section 10. $`\square`$

## 3. Theorem 1: the balanced tree loses when $`n_1\ge n_0+2`$

**Theorem 1.** Let $`n_0\ge2`$ and $`n_1\ge n_0+2`$.

(a) For the Euclidean all-vertex score, $`C(v,T)>C(v,H)`$ except at (2,4), (2,5), (2,6), (2,7), (2,8), (3,5), (3,6), (4,6) and (5,7).

(b) For the all-vertex score with maximum or sum equal to one, $`T`$ beats $`H`$ except at (2,4), (2,5), (2,6), (3,5) and (4,6).

(c) If moreover $`n_0\ge3`$, $`T`$ beats $`H`$ in all three first-part scores except at (3,5), (3,6) and (4,6).

At every listed exception $`H`$ beats $`T`$ in the comparison in which the exception is listed. In particular the conjectured equality fails in all six conventions for all $`n_0\ge3,\ n_1\ge\max(8,n_0+2)`$, and in the three all-vertex conventions for $`n_0=2,\ n_1\ge9`$.

At (5,7) a different tree beats $`H`$ for the Euclidean all-vertex score (Proposition 6). So for that score the equality fails at every pair in the range except (2,4), …, (2,8), (3,5), (3,6) and (4,6), where $`H`$ wins, see [the later page](../two-mode-exact-maximum/README.md).

**Remark (two vertices on the root side).** For $`n_0=2`$ and every $`n_1\ge4`$, $`H`$ beats $`T`$ in the Euclidean and maximum-normalized first-part scores and in the unit root coordinate. In the sum-normalized first-part score $`H`$ wins for $`4\le n_1\le12`$ and $`T`$ wins for $`n_1\ge13`$. Thus (c) cannot include $`n_0=2`$.

### Proof

Write $`n=n_1,\ q=n_0-1\ge1,\ k=n-q\ge3,\ j=k-1\ge2`$, and give the root value 1.

**The vector of $`H`$.** The $`q`$ leaves have distinct parents and a common value $`\beta`$. With $`Z=\lambda_H^2`$, the equations give
```math
Z=n+q\beta,\qquad \beta(Z-1)=1 .
```
So $`\beta`$ is the positive root of $`\beta(n-1+q\beta)=1`$. Since $`q\le n-1`$, $`q\beta\le q/(n-1)\le1`$. Hence $`Z-1\le n`$, so $`\beta\ge1/n`$. The entries of $`P_1`$ sum to $`\lambda_H`$, because all of $`P_1`$ is adjacent to $`v`$. So the sum of the $`P_0`$ entries, the sum of all entries, and the sum of squares over $`P_0`$ are
```math
P_H=1+q\beta,\quad S_H=1+q\beta+\sqrt Z,\quad R_H=1+q\beta^2 .
```

**The vector of $`T`$.** Let $`u_1`$ have value $`b`$, the leaves at $`w_n`$ value $`c`$, and $`z=\lambda_T^2`$. Eliminating $`P_1`$ gives
```math
z=n-1+b,\qquad (z-2)b=1+(q-1)c,\qquad zc=b+(q-1)c .
```
(For $`q=1`$ the last equation only defines $`c=b/z`$.) Since $`z-q+1=k+b`$, we get $`c=b/(k+b)`$, and $`b`$ is a positive root of
```math
f(b)=b\Bigl(n-3+b-\frac{q-1}{k+b}\Bigr)-1 .
```
The bracket is increasing in $`b`$ and equals $`D/k`$ at $`b=0`$, where
```math
D=k(n-3)-(q-1)=(k-1)(n-2)-1>0 .
```
So $`f`$ has exactly one positive root, and $`f(k/D)\ge0`$ gives
```math
b\le \frac kD,\qquad c\le\frac bk\le\frac1D,\qquad b+(q-1)c\le\frac{n-1}{D}.
```
All entries are positive, so this is the principal eigenvector. The neighbors of $`v`$ sum to $`\sqrt z`$, and $`w_n`$ has value $`\sqrt z\,c`$. Therefore, with $`\zeta=b+(q-1)c=zc`$ and $`Q=b^2+(q-1)c^2`$,
```math
P_T=1+\zeta,\quad S_T=1+\zeta+\sqrt z\,(1+c),\quad R_T=1+Q,\qquad Q\le\frac{k^2+q-1}{D^2}.
```

**The root is the largest entry.** For every $`n\ge4`$ in this range, $`D\ge2n-5`$ and $`D-k=(k-1)(n-3)-2\ge0`$. Strict increase of the bracket gives $`b<k/D\le1`$, so $`c<b<1`$, and $`\beta\le1/(n-1)<1`$. In $`T`$, $`z-(1+b)^2=n-2-b-b^2>0`$ and $`\sqrt z\,c<\sqrt n/(2n-5)<1`$. In $`H`$, $`1+\beta<2\le\sqrt Z`$. Thus each root is the unique largest entry. (That the root is a largest entry also follows from Theorem 1.1(a) of Bencs, van Dijk and Guo, [*Sustainable trees*](https://arxiv.org/abs/2610.17078). In a tree of order $`N`$, a vertex of maximum degree has the largest entry if its degree is at least $`N/2`$, and here the root has degree $`n_1`$ or $`n_1-1`$, with $`N\le2n_1-2`$.)

**Reduction.** The two parts of an adjacency eigenvector with $`\lambda>0`$ have equal Euclidean norm, so the full vector has norm $`\sqrt{2R}`$. Hence $`\sqrt2\,C(v,T)=(N-S_T)/\sqrt{R_T}`$, and similarly for $`H`$. Put $`g=S_H-S_T`$. Consider
```math
\text{(I)}\quad g>\tfrac12(n+q)Q,\qquad\qquad \text{(II)}\quad q\beta-\zeta>\tfrac12 qQ .
```

* (I) implies (a) and (b). Since $`q\beta\le1`$ and $`Z\le n+1`$, $`N-S_H=n+q-q\beta-\sqrt Z>0`$. Then $`0<N-S_T\le n+q`$. Because $`(1+Q)^{-1/2}\ge1-Q/2`$,
  ```math
  \frac{N-S_T}{\sqrt{R_T}}\ \ge\ N-S_T-\tfrac12(n+q)Q\ >\ N-S_H\ \ge\ \frac{N-S_H}{\sqrt{R_H}} .
  ```
  The maximum-normalized score is $`N-S`$ and the sum-normalized score is $`N/S-1`$. Both are larger for $`T`$ as $`g>0`$.
* (I) and (II) imply (c). The first-part numerators are $`q-\zeta`$ and $`q-q\beta\ge0`$. Then $`(q-\zeta)/\sqrt{R_T}\ge q-\zeta-\frac12qQ>q-q\beta\ge(q-q\beta)/\sqrt{R_H}`$. The other two scales follow from $`\zeta<q\beta`$ and $`S_T<S_H`$.

**Inequality (I) for $`n\ge64`$.** Let $`M=n-\frac52`$. Since $`j\ge2`$, $`D=j(n-2)-1\ge jM`$. Also $`b\le(j+1)/(jM)\le\frac{3}{2M}<1`$, $`z\le n`$, and $`\sqrt Z+\sqrt z\le2\sqrt{n+1}`$. As $`Z-z=1+q\beta-b`$,
```math
g=q\beta-\zeta-\sqrt z\,c+\frac{1+q\beta-b}{\sqrt Z+\sqrt z}
\ \ge\ \frac qn-\frac{n-1+\sqrt n}{jM}+\frac{1-\frac3{2M}}{2\sqrt{n+1}} .
```
Using $`n+q\le2n`$ and $`(j+1)^2/j^2\le\frac94`$,
```math
\tfrac12(n+q)Q\ \le\ \frac{9n}{4M^2}+\frac{nq}{j^2M^2}.
```
With $`q=n-1-j`$, it suffices that $`\Phi(j)+\Psi>0`$ for $`2\le j\le n-2`$, where
```math
\Phi(j)=\frac{n-1-j}n-\frac{n-1+\sqrt n}{jM}-\frac{n(n-1-j)}{j^2M^2},\qquad
\Psi=\frac{1-\frac3{2M}}{2\sqrt{n+1}}-\frac{9n}{4M^2}.
```
$`\Phi`$ is concave in $`j>0`$. Its terms are linear, a negative multiple of $`1/j^2`$, and $`-\bigl(\frac{n-1+\sqrt n}M-\frac n{M^2}\bigr)\frac1j`$ with a positive bracket. So only $`j=2`$ and $`j=n-2`$ matter. For $`n\ge64`$ we have $`M\ge\frac{61.5}{64}n`$.

* $`\Psi\ge\frac{0.484}{\sqrt n}-\frac{2.44}{n}\ge\frac{0.17}{\sqrt n}`$, since $`\frac{2.44}{n}\le\frac{0.305}{\sqrt n}`$.
* $`j=2`$. Here $`\frac3n\le0.047`$, $`\frac{n-1}{2M}\le0.513`$, $`\frac{\sqrt n}{2M}\le0.066`$ and $`\frac{n(n-3)}{4M^2}\le0.259`$. So $`\Phi(2)\ge0.11`$.
* $`j=n-2`$. Since $`(n-2)M-n(n-1)=-3.5n+5`$,
  ```math
  \frac1n-\frac{n-1+\sqrt n}{(n-2)M}\ge-\frac{\sqrt n+3.5}{(n-2)M}\ge-\frac{1.55}{n^{3/2}}\ge-\frac{0.0243}{\sqrt n}.
  ```
  The last term of $`\Phi`$ is at least $`-1.2/n^3\ge-0.0001/\sqrt n`$. So $`\Phi(n-2)+\Psi\ge0.14/\sqrt n`$.

**Inequality (II) for $`n\ge64,\ q\ge2`$.** In the same way, and using $`q(q-1)\le q^2`$, it suffices that
```math
X(j)=\frac qn-\frac{n-1}{jM}-\frac{9q}{8M^2}-\frac{q^2}{2j^2M^2}>0\qquad(2\le j\le n-3).
```
$`(q/j)^2=\bigl(\frac{n-1}j-1\bigr)^2`$ is convex for $`0<j<\frac32(n-1)`$, so $`X`$ is concave there.

* $`X(2)\ge1-0.047-0.513-0.019-0.125>0.29`$, using $`q=n-3<M`$.
* At $`j=n-3`$, $`q=2`$ and $`nX=2-\frac{n(n-1)}{(n-3)M}-\frac{9n}{4M^2}-\frac{2n}{(n-3)^2M^2}\ge2-1.08-0.04-0.01>0`$. The first fraction equals $`\frac nM\cdot\frac{n-1}{n-3}`$, which decreases in $`n`$.

**The range $`4\le n\le63`$.** `exact_family.py` brackets the roots $`b`$ and $`\beta`$ between rationals $`3\cdot10^{-18}`$ apart or closer, using sign changes of the two increasing functions above. The sums $`P,S`$ and squared part norms $`R`$ increase in the corresponding root parameter $`b`$ or $`\beta`$. Subtraction reverses the bounds for the positive gap numerators. Divide a lower numerator by an upper denominator and conversely, bounding square roots by integer square roots. For all 1830 pairs with $`2\le n_0\le n_1-2`$ each of the six comparisons is decided by disjoint rational intervals. The losses for $`n_0\ge3`$ and the all-vertex losses for $`n_0=2`$ are exactly those in the statement. $`\square`$

**Proof of the remark.** Let $`q=1`$. The equations are $`b(n-3+b)=1`$ and $`\beta(n-1+\beta)=1`$. Subtracting them gives
```math
b-\beta=\frac{2\beta}{n-3+b+\beta}>0 .
```
Here $`P_T=1+b`$, $`P_H=1+\beta`$, $`R_T=1+b^2`$ and $`R_H=1+\beta^2`$. Both $`1-x`$ and $`(1-x)/\sqrt{1+x^2}`$ decrease on $`[0,1]`$, and $`R_T>R_H`$. This gives the three losses for every $`n\ge4`$. The sum score $`(1-b)/S_T`$ exceeds $`(1-\beta)/S_H`$ exactly if $`g>(b-\beta)S_H/(1-\beta)`$. For $`n\ge64`$, $`b-\beta\le2/((n-1)(n-3))<3/n^2`$, $`S_H\le2+\sqrt{n+1}<2\sqrt n`$ and $`1/(1-\beta)\le4/3`$. So the right side is below $`8/n^{3/2}\le0.125/\sqrt n`$, while $`g>0.14/\sqrt n`$ by the case $`j=n-2`$ above. For $`4\le n\le63`$ the exact computation gives losses for $`4\le n\le12`$ and wins from 13 on. $`\square`$

## 4. Theorem 2: the size of the true maximum

**Theorem 2.** For every connected bipartite $`G`$ and $`v\in P_0`$,
```math
\sqrt2\,C(v,G)\le N-1-\sqrt{n_1/n_0}.
```
For fixed $`n_0\ge2`$ and $`n_1\to\infty`$,
```math
\sqrt2\max_{G,v}C(v,G)=N-\sqrt{n_1/n_0}+O_{n_0}(1),\qquad
\sqrt2\,C(v,H)=N-\sqrt{n_1}+O_{n_0}(1).
```
So $`H`$ falls short of the maximum by $`\bigl(1-n_0^{-1/2}+o(1)\bigr)\sqrt{n_1/2}`$.

**Proof.** *Upper bound.* Each part of $`y`$ has norm $`1/\sqrt2`$ (a known fact, see [Cioabă 2010](https://doi.org/10.13001/1081-3810.1379)), so $`y_v\le1/\sqrt2`$. The entries of $`P_1`$ sum to at least $`\sum_{i\sim v}y_i=\lambda y_v`$, and those of $`P_0`$ to at least $`y_v`$. So $`C(v,G)\le(N-1-\lambda)y_v`$. Let $`B`$ be the $`P_0\times P_1`$ incidence matrix. Testing $`BB^{\mathsf T}`$ on the all-ones vector gives $`\lambda^2\ge\frac1{n_0}\sum_{w\in P_1}\deg(w)^2\ge n_1/n_0`$. Finally $`N-1-\sqrt{n_1/n_0}\ge0`$.

*The value for $`H`$.* $`H`$ contains the star $`K_{1,n_1}`$, so $`\lambda_H\ge\sqrt{n_1}`$ and $`\sqrt2C(v,H)\le N-1-\sqrt{n_1}`$. For $`n_1\ge n_0`$, $`q\beta=O(n_0/n_1)`$, $`\sqrt Z=\sqrt{n_1}+O(1)`$ and $`R_H=1+O(n_0/n_1^2)`$ give the matching lower bound.

*Lower bound for the maximum.* Put $`q=n_0-1`$. Join one vertex $`w\in P_1`$ to all of $`P_0`$. Give each $`u_i\in P_0\setminus\{v\}`$ exactly $`k`$ private leaves and $`v`$ the remaining $`m=n_1-1-qk`$, where $`k=\lfloor(n_1-1-\lceil\sqrt{n_1}\rceil)/n_0\rfloor`$, for $`n_1`$ large enough that $`k\ge0`$. This is a tree with $`d:=m-k\in[\sqrt{n_1},\sqrt{n_1}+1+n_0)`$. Here $`BB^{\mathsf T}=J+\mathrm{diag}(m,k,\dots,k)`$, where $`J`$ is the all-ones matrix. With root value 1, let $`t`$ be the common value of the $`u_i`$, $`\mu=\lambda^2`$ and $`\delta=\mu-m`$. Then $`\delta=1+qt=(\delta+d)t`$. So $`t<1`$, $`\delta\le n_0`$ and $`t\le n_0/\sqrt{n_1}`$. Also
```math
\mu\le m+n_0\le\frac{n_1}{n_0}+\sqrt{n_1}+1+2n_0,\qquad\text{so}\qquad \sqrt\mu\le\sqrt{n_1/n_0}+O_{n_0}(1).
```
The entries of $`P_1`$ sum to $`\bigl(m+1+q(k+1)t\bigr)/\sqrt\mu\le\sqrt\mu\,(1+qt)`$, because $`m+1\le\mu`$ and $`k+1\le\mu`$. For fixed $`n_0`$ and sufficiently large $`n_1`$, the numerator lower bound $`A=N-1-qt-\sqrt\mu(1+qt)=N-O_{n_0}(\sqrt{n_1})`$ is positive. Hence $`\sqrt2 C\ge A/\sqrt{1+qt^2}\ge A(1-qt^2/2)`$, and $`A\le N`$. So
```math
\sqrt2C\ \ge\ N-1-\sqrt\mu-qt-qt\sqrt\mu-\tfrac12Nqt^2 ,
```
and the last three terms are $`O_{n_0}(1)`$ by $`t\le n_0/\sqrt{n_1}`$. $`\square`$

This construction attains the stated bounded-error estimate. We do not determine the exact maximum or classify the maximizers here, see [the later page](../two-mode-exact-maximum/README.md).

## 5. Theorem 3: the largest single score

### The question of 1997

The source is Borgatti and Everett, [*Network analysis of 2-mode data*](https://doi.org/10.1016/S0378-8733(96)00301-2), *Social Networks* 19 (1997), 243–269 ([open scan](https://www.bebr.ufl.edu/sites/default/files/Borgatti%20and%20Everett%20-%201997%20-%20Network%20analysis%20of%202-mode%20data.pdf#page=14)).

On p. 257, including footnote 6, Borgatti and Everett consider the unit Euclidean principal eigenvector of the full adjacency matrix for connected bipartite graphs with fixed part sizes. They conjecture that the same graphs maximize an individual eigenvector score and individual betweenness. The natural reading fixes the vertex's own side, with either side eligible in a separate calculation. On p. 256 they describe a root adjacent to the opposite side and remaining ties spread out. In Theorem 3's range this gives $`H`$, as their smaller-side formula also implies. Their larger-side formula does not in general give the value at balanced $`H`$.

**Why $`H`$ is the graph meant when $`n_0<n_1`$.** The betweenness of $`v`$ adds, over all pairs of other vertices, the fraction of shortest paths between them that pass through $`v`$. There are $`\binom{N-1}2`$ pairs. An edge that avoids $`v`$ is a pair that contributes nothing. Each of the $`q=n_0-1`$ other vertices of $`P_0`$ lies on such an edge, so the betweenness is at most $`\binom{N-1}2-q`$. This is their formula for the smaller side. Equality requires exactly one such edge at each of these $`q`$ vertices. They are then leaves, and connectivity makes $`v`$ adjacent to all of $`P_1`$. Two leaves at one neighbor would lose a further pair, so the leaves have distinct neighbors. That is $`H`$, and $`H`$ attains the bound.

The two choices of side can be exchanged, and nothing in the sentence asks for two maximizing vertices in one graph. If one lets the root vary over both sides, nothing changes in Theorem 3's range. A root on the larger side loses at least $`n_1-1>q`$ pairs, and the root is the largest entry of $`H`$.

For a root on the larger side, $`n_0>n_1`$, the printed formula is $`2(n_0-1)(n_1-1)`$. At (18,14) it gives 442, while balanced $`H`$ gives 445. Indeed a vertex of $`P_1`$ with $`r`$ leaves accounts for $`\binom{r+1}2`$ lost pairs, and here three vertices have two leaves and eleven have one, so the value is $`\binom{31}2-3\cdot3-11=445`$. So the printed larger-side formula is not the maximum at these sizes, and Theorem 3 makes no claim for that side.

**Theorem 3.** Let $`n_0\ge3`$ and $`n_1\ge n_0+2`$. Then $`y_v(T)>y_v(H)`$ except at (3,5), (3,6), (3,7), (3,8), (4,6), (4,7), (5,7) and (6,8), where $`y_v(T)<y_v(H)`$. In particular $`H`$ does not maximize the unit Euclidean score of a vertex of $`P_0`$ for any $`n_0\ge3,\ n_1\ge\max(9,n_0+2)`$.

**Proof.** $`y_v=(2R)^{-1/2}`$, so we need $`Q<q\beta^2`$. As $`\beta\ge1/n`$ and $`D\ge jM`$, it is enough that
```math
\Bigl(\frac nM\Bigr)^2\Bigl[\bigl(1+\tfrac1j\bigr)^2+\frac{q-1}{j^2}\Bigr]<q .
```
For $`n\ge64`$, $`(n/M)^2<1.084`$. If $`q=2`$, then $`j=n-3\ge61`$ and the bracket is below $`1.04`$. If $`q\ge3,\ j\ge3`$, the bracket is at most $`\frac53+\frac q9\le\frac23q`$. If $`j=2`$, then $`q\ge61`$ and it is $`2+\frac q4<\frac q3`$. For $`n\le63`$ all 1770 pairs are decided exactly by `exact_coord.py`. $`\square`$

**Their own data.** Table 2 on [p. 258](https://www.bebr.ufl.edu/sites/default/files/Borgatti%20and%20Everett%20-%201997%20-%20Network%20analysis%20of%202-mode%20data.pdf#page=16) concerns 18 women and 14 events. With an event as root, $`(n_0,n_1)=(14,18)`$, the unit coordinates are $`0.7039244942\ldots`$ for $`T`$ and $`0.6929288588\ldots`$ for $`H`$. The event rows of Table 2 are consistent with the latter denominator. Even allowing for rounding, their implied denominator is below the attainable value for $`T`$. If the last two percentages in a row are $`A`$ and $`B`$, the implied divisor is $`A/(B\sqrt2)`$. Intersecting the rounding intervals of all 14 event rows leaves about $`[0.69290,0.69316]`$.

## 6. Proposition 4: many vertices on the root side

**Proposition 4.** Let $`n_1=2`$ and $`n_0=2\ell+2`$ with $`\ell\ge44`$. Join $`v`$ and one other vertex of $`P_0`$ to both vertices of $`P_1`$, and give each vertex of $`P_1`$ exactly $`\ell`$ leaves. This graph $`D_\ell`$ satisfies $`\lambda^\alpha C(v,D_\ell)>\lambda^\alpha C(v,H)`$ for every $`\alpha\ge0`$, each side with its own $`\lambda`$.

So the conjectured equality fails for $`n_1=2`$ and every even $`n_0\ge90`$. Odd $`n_0`$ is not covered.

**Proof.** Let $`\varphi=\frac{1+\sqrt5}2`$ and $`\kappa=+\sqrt{\frac12+\frac1{\sqrt5}}`$. Solving the $`2\times2`$ problems on $`P_1`$ gives
```math
\lambda_D^2=\ell+4,\quad C(v,D_\ell)=\frac{\ell+2}{\sqrt{\ell+4}}-1,\qquad
\lambda_H^2=\ell+1+\varphi,\quad C(v,H)=\kappa\Bigl(\frac{\ell+2+\frac1{1+\varphi}}{\lambda_H}-1\Bigr).
```
Since $`\lambda_D>\lambda_H`$ and both scores are positive, $`\alpha=0`$ suffices. Let $`u=\sqrt{\ell+4}`$. Because $`2+\frac1{1+\varphi}<1+\varphi`$, $`C(v,H)<\kappa(\lambda_H-1)<\kappa(u-1)`$. Also $`C(v,D_\ell)=u-1-\frac2u`$. So $`(1-\kappa)(u^2-u)>2`$ is enough. As $`1-\kappa>0.0267`$, this holds for $`u^2\ge85`$, that is $`\ell\ge81`$. `exact_two.py` decides $`44\le\ell\le89`$ exactly. It also shows that $`H`$ wins against $`D_\ell`$ at $`\alpha=0`$ for $`1\le\ell\le43`$. $`\square`$

The scalings matter because the ten-vertex example does not survive all of them. At (3,7), $`H`$ beats $`T`$ for both $`\lambda^{1/2}y`$ and $`\lambda y`$, and a double-precision search finds $`H`$ optimal for both scalings at this size. Proposition 4 shows that the general assertion is false for those scalings too.

## 7. Proposition 5: disconnected graphs

Krnc et al., [Conjecture 3.1](https://www.math.cmu.edu/~zyilma/docs/KSSY_ClosenessCentralization.pdf#page=16) display a class of all bipartite graphs with prescribed part sizes. Here we test a literal disconnected interpretation, excluding edgeless graphs and taking any nonnegative unit principal eigenvector. Entries vanish on components of smaller spectral radius and may vanish on tied components.

The maximum below is not new. The R package sna has used a single edge plus isolated vertices as its structure of maximum deviation for undirected eigenvector centrality [since version 0.4 (October 2001)](https://github.com/cran/sna/blob/0.4/R/sna.R#L2162-L2172). The documentation of the network library igraph has named the graph with a single edge as the most centralized undirected graph [since version 0.7.1 (April 2014)](https://github.com/igraph/igraph/blob/2c61d45d9b5afde2fd78126a4f0d48f819c5ac94/src/centrality.c#L3317-L3378), and its code returns $`(N-2)/\sqrt2`$ for unit vectors and $`N-2`$ when the largest entry is one. A single edge fits any two part sizes, so this already implies that $`H`$ loses here. We include a proof for completeness.

**Proposition 5.** Under this reading, over bipartite graphs with at least one edge, $`\max C=(N-2)/\sqrt2`$. It is attained by a single edge at $`v`$ plus isolated vertices. If $`n_0\ge2`$, then $`C(v,H)<(N-2)/\sqrt2`$.

**Proof.** For any such graph $`\lambda\ge1`$, and the argument of Theorem 2 gives $`C\le(N-1-\lambda)y_v\le(N-2)/\sqrt2`$. The single edge attains this. In $`H`$ with $`n_0\ge2`$, $`y_v<1/\sqrt2`$ since another vertex of $`P_0`$ has a positive entry, so the inequality is strict (for $`N\ge3`$). $`\square`$

For $`n_0\ge2`$, the star $`K_{1,n_1}`$ at $`v`$ with $`n_0-1`$ isolated vertices also beats $`H`$. It scores $`(N-1-\sqrt{n_1})/\sqrt2`$, while $`C(v,H)\le(N-1-\lambda_H)y_v`$ with $`\lambda_H>\sqrt{n_1}`$ and $`y_v<1/\sqrt2`$.

For the score over the first part only, the package xucinet [gives the matching bound](https://github.com/StephenBorgatti/xucinet/blob/9b4c640efdcb6ffe2decc54f09d9601370ac50da/R/xcentrality.R#L255-L301) since November 2026. If the entries on $`P_0`$ are scaled to unit length, the maximum is $`n_0-1`$, and the same star with isolated vertices attains it.

So the class with content is that of connected graphs. Allowing disconnected ones cannot rescue the conjecture.

## 8. Proposition 6: nine further sizes

**Proposition 6.** For the Euclidean all-vertex score, the conjectured equality also fails at (5,7), (6,7), (7,7), (9,7), (10,7), (14,8), (20,8), (26,9) and (60,54).

**Proof.** The better trees modify $`T`$. Keep $`e`$ leaves at $`w_{n_1}`$. Distribute the remaining leaves evenly over $`w_1,\dots,w_{n_1-1}`$, assigning $`w_1`$ a minimum load of these leaves. `exact_extra.py` finds suitable $`e`$ (2, 2, 2, 3, 3, 4, 5, 6 and 7, in this order) and certifies the strict inequality with rational arithmetic, by the method of Section 10. $`\square`$

Failure therefore also occurs for $`n_0=n_1`$ and $`n_0>n_1`$.

## 9. Numerical map (not a proof)

`audit-opus/enumerate_graphs.py` enumerates all connected bipartite graphs for given sizes, with every root on either side, in double precision.

* **Euclidean, all vertices.** At ten or fewer vertices the only failure found is (3,7). There $`T`$ is the maximizer found, and the best non-isomorphic competitor is lower by about 0.051. At every other such size $`H`$ is best, with a gap of at least 0.003. Which tree wins is now proved by exact computation, the two gaps are numerical. [The later page](../two-mode-exact-maximum/README.md) covers all sizes with at most nine vertices, and (2,8), (3,7) and (4,6). For (5,5), (6,4), (7,3) and (8,2), run `python3 checks/exhaustive.py 5 5` and so on in the folder of that page. $`H`$ is the unique winner at all four. (Sizes with a part of size 1 contain only a star.)
* **Classification for $`n_1\ge n_0+2,\ n_0\ge2`$.** With Theorem 1 and the tree at (5,7), the search suggests that $`H`$ is optimal exactly at (2,4), …, (2,8), (3,5), (3,6) and (4,6). Failure elsewhere is proved. Optimality at these eight sizes is now proved by exact computation, see [the later page](../two-mode-exact-maximum/README.md).
* **Maximum or sum, all vertices.** The smallest failures found have nine vertices, at (2,7) and (3,6). The failures are proved in Theorem 1(b), their minimality is numerical.
* **First part only.** The smallest failure found again has ten vertices, at (3,7).

The table lists the best Euclidean all-vertex score found at fourteen sizes where $`H`$ fails. The last column gives a maximizer: for each vertex of $`P_1`$, its neighbors in $`P_0=\{0,1,\dots\}`$, with root 0. For example "0 ×5" means five vertices joined only to the root, and "12" means a vertex joined to 1 and 2. The scores of the listed trees are certified to five places by exact arithmetic. That they are the best is numerical.

| Sizes | Best score | Score of $`H`$ | Neighbors of the $`P_1`$ vertices |
|---|---:|---:|---|
| (2,9) | 4.83275 | 4.81191 | 0 ×7, 1, 01 |
| (2,10) | 5.45538 | 5.41969 | 0 ×8, 1, 01 |
| (2,12) | 6.71395 | 6.64300 | 0 ×9, 1 ×2, 01 |
| (3,7) | 4.17652 | 4.12528 | 0 ×5, 01, 12 |
| (3,8) | 4.85296 | 4.75361 | 0 ×6, 01, 12 |
| (3,9) | 5.52648 | 5.37829 | 0 ×6, 1, 02, 12 |
| (3,10) | 6.18903 | 6.00141 | 0 ×6, 1 ×2, 02, 12 |
| (3,12) | 7.53634 | 7.24754 | 0 ×7, 1 ×3, 02, 12 |
| (4,7) | 4.73894 | 4.64711 | 0 ×5, 01, 123 |
| (4,8) | 5.49399 | 5.29868 | 0 ×5, 01, 12, 23 |
| (4,9) | 6.21082 | 5.94207 | 0 ×6, 01, 12, 23 |
| (4,10) | 6.89992 | 6.58043 | 0 ×6, 1, 02, 13, 23 |
| (5,7) | 5.23422 | 5.16822 | 0 ×4, 01, 12, 234 |
| (5,8) | 6.14862 | 5.84190 | 0 ×5, 01, 12, 234 |

No Euclidean failure was found at the following sizes, all searched exhaustively: $`(n_0,2)`$ for $`2\le n_0\le80`$, $`(n_0,3)`$ for $`3\le n_0\le32`$, $`(n_0,4)`$ for $`4\le n_0\le11`$, $`(n_0,5)`$ for $`5\le n_0\le8`$, (2,3), (3,4), (4,5), (5,6), (6,6), and the eight exceptions above.

Unproved patterns are in [CONJECTURES.md](CONJECTURES.md).

## 10. How the exact programs bound a tree

`check.py` and `exact_extra.py` orient each tree away from the root. At a trial $`r`$, compute from the leaves upward
```math
t_i=\frac1{r-\sum_{j\text{ child of }i} t_j}\quad (i\ne\text{root}),
\qquad F=r-\sum_{j\text{ child of the root}} t_j .
```
At a zero of $`F`$, giving the root value 1 and $`x_i=x_{\mathrm{parent}(i)}t_i`$ satisfies every eigenvector equation. Positivity of all nonroot denominators at the lower endpoint suffices throughout the bracket. Inductively each denominator is continuous and strictly increasing, and each ratio positive and decreasing. Hence $`F`$ increases continuously and a strict sign change gives a unique zero there. Products down the tree enclose each coordinate between its values at the upper and lower endpoints, respectively. The programs sum these bounds, square them for the Euclidean norm, and bound square roots with integer square roots. In `check.py`, for example,
```math
\frac{\lfloor\sqrt{\lfloor 10^{32}a\rfloor}\rfloor}{10^{16}}
\le \sqrt a <
\frac{\lfloor\sqrt{\lfloor 10^{32}a\rfloor}\rfloor+1}{10^{16}}\quad(a\ge0).
```
`check.py` requires disjoint score intervals and strict containment in the rounding cells of radius $`5\cdot 10^{-9}`$. No numerical eigensolver or rounding assumption enters the proofs.
