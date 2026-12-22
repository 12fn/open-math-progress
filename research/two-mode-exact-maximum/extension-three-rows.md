# Three vertices on the root side: the best shape for every n >= 7

> **Status.** One AI agent (a Claude session, the referee of the main result) wrote this proof. One other AI agent (a separate Claude session) checked every step and replaced the finite computation, which was in double precision, by a program with exact signs and interval bounds. Nobody else has read that program, but its counts and margins agree with those of the first computation. Both are the same model family, so they may share blind spots. No human expert has read it, and nothing here is in Lean.

Notation is that of [proof.md](proof.md). Take $`m=3`$, $`N=n+3`$, $`R=\sqrt{n/3}`$,
$`\kappa=6/5`$. Let $`w_i=w_{0i}`$ for $`i=1,2`$ and $`w=w_1+w_2`$. "Rows" are the three vertices on the root's side, "columns" the $`n`$ vertices opposite, and a column is private if it has degree one. The *loss* of a graph is
$`N-1-D`$. Let $`b_{01},b_{02},b_{12},b_3`$ count the columns of each non-private type,
so $`w_1=b_{01}+b_3`$, $`w_2=b_{02}+b_3`$, $`w_{12}=b_{12}+b_3`$ and $`\sum d_i=n+E`$ with
$`E=b_{01}+b_{02}+b_{12}+2b_3`$.

**Theorem E.** Let $`m=3`$ and $`n\ge7`$, with the root on the side of size 3. Every maximizer
of $`D`$ is a path (1) of proof.md: rows in the order $`0,1,2`$ with the root first, one
column shared by rows 0 and 1, a different column shared by rows 1 and 2, and all other columns
private. For $`7\le n\le1200`$ the maximizer is unique up to isomorphism.

For $`n>1200`$ the statement about the shape is proved by hand. For $`n\le1200`$ it uses the finite computation in
[three_rows.cpp](checks/three_rows.cpp), described in Step 3. Uniqueness of the *degrees* for $`n>1200`$
is not proved here. Theorem 1 gives it only beyond its threshold, which has not been evaluated.

## Step 0. A path with loss at most R + kappa, for every n >= 27

For $`27\le n\le1200`$ this is computed (Step 3). The largest value of loss$`{}-R`$ of the best path is about $`1.1732`$, at $`n=28`$.

Let $`n>1200`$, so $`R>20`$. Put $`s_2=\lceil1.3\sqrt R\rceil\ge6`$ and let $`s_1`$ be the least integer
$`\ge3.3R`$ with $`n+2+s_1+s_2\equiv0\pmod 3`$, so $`s_1\le3.3R+3`$. The path with
$`d_0=(n+2+s_1+s_2)/3`$, $`d_i=d_0-s_i`$ exists. The eigenvector equations are
$`t_1(s_1+t_1)=1+t_2`$ and $`t_2(s_2+t_1)=t_1`$. Hence $`t_2\le t_1/s_2\le t_1/6`$,
$`t_1\le1/(s_1-\frac16)\le0.304/R`$ and $`t_2\le0.234/R^{3/2}`$. The gaps $`g_i=\mu-d_i`$ sum to
$`s_1+s_2+3t_1`$. Thus

* $`\lambda-R=\dfrac{2+s_1+s_2+3t_1}{3(\lambda+R)}\le0.55+\dfrac{0.2167}{\sqrt R}+\dfrac{1.01}R\le0.650`$;
* $`U\le(t_1+t_2)(1+\lambda)\le\left(0.304+\dfrac{0.234}{\sqrt R}\right)\left(1+\dfrac{1.7}R\right)\le0.388`$;
* $`D(\sqrt{1+T}-1)\le\frac12NT\le\dfrac{3R^2+3}{2}\cdot\dfrac{0.0952}{R^2}\le0.144`$.

By (4) the loss is at most $`R+1.182<R+\kappa`$.

## Step 1. The root meets the other rows in one column

Let $`n\ge27`$ and let $`G`$ be a maximizer. By Step 0 its loss is at most $`R+\kappa`$. Since
$`\mu\ge\frac13\sum d_i\ge n/3`$, we have $`\lambda\ge R`$. Also $`U\ge0`$, so (4) gives
$`D(\sqrt{1+T}-1)\le\kappa`$ and
```math
 T\le\tau:=\frac{2\kappa}{D_-}+\frac{\kappa^2}{D_-^2},\qquad D_-=n+2-R-\kappa .
```
In particular $`T<0.1`$, so $`t_1,t_2<1`$ and $`t_1+t_2<1`$.

Suppose $`w=1`$. Then $`b_3=0`$ and, after naming the rows, $`w_1=1`$, $`w_2=0`$, $`w_{12}=b_{12}=h\ge1`$.
Suppose $`h\ge2`$. Make one of the $`h`$ columns private to row 1. The graph stays connected,
$`d_0,d_1,n`$ do not change, and $`d_2,h`$ drop by one. Use primes for the new quantities. We show $`D'>D`$.

* $`J'\le J`$ entrywise with irreducible $`J`$, so $`\mu'<\mu`$. By Rayleigh's principle with the old vector,
  $`\Delta:=\mu-\mu'\le(2t_1t_2+t_2^2)/(1+T)\le1`$, because $`2t_1t_2\le1+t_1^2`$.
* $`t_1=\mu-d_0`$, so $`t_1'=t_1-\Delta`$.
* $`t_2=ht_1/(\mu-d_2)`$ and $`t_2'=(h-1)t_1'/(\mu'-d_2+1)`$. Since $`\Delta\le1`$ the new denominator is
  at least the old one, so $`t_2'<t_2`$. Hence $`T'<T`$.
* The numerator is $`N-\sum_i(1+d_i/\lambda)t_i`$. At fixed $`\lambda`$ the three changes ($`t_1`$ and $`t_2`$
  drop, $`d_2`$ drops) raise it by at least $`(1+d_1/\lambda)\Delta`$. Replacing $`\lambda`$ by $`\lambda'`$ costs
  ```math
   \sum_i d_i't_i'\left(\frac1{\lambda'}-\frac1\lambda\right)
   \le\mu'(1+t_1'+t_2')\frac{\Delta}{\lambda\lambda'(\lambda+\lambda')}
   \le\frac{(1+t_1'+t_2')\Delta}{2\lambda}<\frac{\Delta}{\lambda},
  ```
  using $`d_i'\le\mu'`$ and $`\lambda'<\lambda`$. This is less than the gain since $`\lambda>1`$.

The numerator is positive and rises, and the norm falls. So $`D'>D`$, a contradiction. Hence $`h=1`$
and $`G`$ is the stated path.

## Step 2. The root cannot have w >= 2 when n >= 300

Now $`R\ge10`$. Suppose $`w\ge2`$. Put $`y_i=Rt_i`$.

*First term.* The equations of rows 1 and 2 give $`g_i\ge w_i/t_i`$ (read as 0 when $`w_i=0`$), and $`g_0\ge0`$.
Since $`b_3\le w/2`$ we have $`E=w+w_{12}-b_3\ge w/2+w_{12}`$. As $`\lambda+R\le2R+\kappa`$ and $`6R+3.6\le6.36R`$,
```math
 \lambda-R=\frac{E+\sum g_i}{3(\lambda+R)}\ge\frac1{6.36R}\left(\frac w2+w_{12}+\sum\frac{w_i}{t_i}\right).
```
*Second term.* Substituting $`d_it_i=\mu t_i-w_i-w_{12}t_j`$ and $`g_0=\sum w_it_i`$ in $`U`$,
```math
 U=(t_1+t_2)(1+\lambda)-\frac{w+\sum w_it_i+w_{12}(t_1+t_2)}\lambda .
```
For $`R\ge10`$, $`\tau<0.0083`$, so $`t_i<0.0912`$ and $`t_1+t_2\le\sqrt{2\tau}<0.129<1/6.36`$. With $`\lambda\ge R`$, the
$`w_{12}`$ terms of the two displays add to a nonnegative amount, and the $`w`$ terms add to at least
$`-(1.0912-0.0786)w/R\ge-1.1w/R`$.

*Third term.* $`\sqrt{1+T}-1\ge\frac T2(1-\frac T4)`$ and $`D\ge D_-\ge2.9R^2`$, so it is at least $`1.44R^2T`$.

Adding, with $`\phi_i=\dfrac{w_i}{6.36y_i}+y_i+1.44y_i^2+\dfrac{y_i-1.1w_i}R`$,
```math
 \text{loss}-R\ \ge\ \phi_1+\phi_2 .
```
For $`w_i=0`$ clearly $`\phi_i\ge0`$. Let $`w_i\ge1`$. If $`y_i\ge1.1w_i`$, the last fraction is nonnegative and
$`\phi_i\ge1.1+1.44(1.1)^2>2.8`$. If $`y_i<1.1w_i`$, the last fraction is negative and least at $`R=10`$, so
$`\phi_i\ge G(w_i)`$, where
```math
 G(x)=\min_{y>0}\left(\frac x{6.36y}+1.1y+1.44y^2-0.11x\right),
```
The function $`G`$ is concave, being an infimum of affine functions, and $`G(0)=0`$. Hence it is subadditive on $`[0,\infty)`$.

*Range of $`w`$.* From $`\mu\le(R+\kappa)^2`$, $`E+\sum g_i=3\mu-n\le6\kappa R+3\kappa^2\le7.632R`$. The left side is at least
$`w/\sqrt\tau\ge1.09wR`$, since $`R\sqrt\tau`$ decreases in $`R`$ and is below $`0.91`$ at $`R=10`$. So $`w<8`$, that is $`w\le7`$.

*Values.* The function minimized in $`G(x)`$ is convex in $`y`$. At $`x=2`$, $`y=0.375`$ its value exceeds $`1.233`$ and its slope is
in $`(-0.06,0)`$. At $`y=0.3`$ and $`y=0.45`$ it exceeds $`1.26`$. So the tangent line and convexity give $`G(2)>1.22`$. At $`x=8`$, $`y=0.68`$ the value exceeds
$`2.38`$ and the slope is in $`(0,0.34)`$. At $`y=0.6`$ it exceeds $`2.39`$. So $`G(8)>2.35`$.
Concavity gives $`G>1.22`$ on $`[2,8]`$ and $`G\ge0`$ on $`[0,8]`$.

If $`\phi_i\ge G(w_i)`$ for both $`i`$ (with $`G(0)=0`$), then loss$`-R\ge G(w_1)+G(w_2)\ge G(w)>1.22>\kappa`$. Otherwise one
$`\phi_i`$ exceeds $`2.8`$ and the other is at least $`0`$. Either way the loss exceeds $`R+\kappa`$, a contradiction. So $`w=1`$, and Step 1 applies.

## Step 3. The remaining sizes

The score of a graph depends only on the matrix $`J`$, that is on $`d_0,d_1,d_2,w_{01},w_{02},w_{12}`$. The program
[three_rows.cpp](checks/three_rows.cpp) runs through these integers. For a given graph it picks a dyadic number $`z`$ close to $`\mu`$ and decides
by exact integer arithmetic on which side of $`\mu`$ it lies. The vector $`(z-J')^{-1}(w_{01},w_{02})^T`$, with $`J'`$ the matrix $`J`$ without the root row,
decreases in $`z`$, so a $`z`$ above $`\mu`$ gives an upper bound for the score and a $`z`$ below gives a lower bound. These bounds
are computed in intervals with every operation rounded outward. No eigenvalue routine is used.

* **$`27\le n\le1200`$, Step 0.** The best path has loss at most $`R+\kappa`$, with at least $`0.0268`$ to spare.
* **$`27\le n\le299`$.** A maximizer with $`w\ge2`$ must satisfy $`d_i<(R+\kappa)^2`$ and
  $`E+w/\sqrt\tau\le3(R+\kappa)^2-n`$, as in Steps 1 and 2. All 198,919,297 such parameter sets (each a rooted graph,
  mirror images repeated) were scored. The best of them is below the best path by at least $`0.354`$ (least at $`n=46`$).
  So $`w=1`$, and Step 1 applies.
* **$`7\le n\le26`$.** All connected graphs were scored. The best of the 4,190,107 that are not an endpoint path with distinct single
  shared columns is below the best path by at least $`0.0724`$ (least at $`n=7`$).
* **Uniqueness, $`7\le n\le1200`$.** All paths with $`d_i<(R+\kappa)^2`$ (all paths if
  $`n\le26`$) were scored. The least margin between the best and the second best is
  about $`4.84\cdot10^{-7}`$, at $`n=631`$.

This proves the theorem, given the computation. The referee's first version of the computation,
[ext_m3.py](audit-opus/ext_m3.py), works in double precision with an error check on each eigenvector. It gave the same counts and the same margins.

## Consequences and checks

* The best networks for $`7\le n\le1200`$ are listed in [three_rows.txt](checks/three_rows.txt).
* At $`(3,1000)`$ the unique best degrees are $`(358,292,352)`$. So the winner of the four-tree list
in [examples.txt](checks/examples.txt) is the best of all connected networks of this size.
* The rule for large $`n`$, as programmed in [candidates.py](checks/candidates.py), finds the winner at every $`n`$ from 7 to 1200 except
$`n=7,\ldots,14,16,18,20,22,24,54`$ ([three_rows_check.py](checks/three_rows_check.py)). This does not contradict
Theorem 1, which speaks only about $`n`$ beyond its threshold. The program approximates the real optimum a little differently from the referee's, which
missed at $`n=13,\ldots,22,24,26`$.
* [ext_check.py](audit-opus/ext_check.py) tests the hand estimates in floating point: Step 1 on 62,558 random graphs, Step 0 on 7,800 sizes, and the
lower bound of Step 2 on 100,000 random graphs, with no violation.
