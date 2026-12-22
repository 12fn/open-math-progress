# Proofs: the most centralized two-mode network

This file proves Theorems 1 to 3 and Proposition 4 of the [README](README.md), which explains the terms in plain words. "The earlier result" and "the base case" are our page [The balanced tree is not the most centralized two-mode network](../two-mode-centralization/README.md). The proofs were written by an AI agent and read by one AI referee ([report](audit-opus/AUDIT.md)). No human expert has checked them.

## 1. Statement and rule for the maximum

Consider finite simple connected bipartite graphs on labelled parts
$`A,B`$ of sizes $`m,n`$. Write $`N=m+n`$. Use the positive adjacency
Perron vector $`y`$ of Euclidean length 1 and maximize
$`C=Ny_v-\sum_{u\in A\cup B} y_u`$ with $`v\in A`$. We report the
maximum in units of $`D=\sqrt2 C`$. The distinction between this and
other objectives is discussed in [the base case](../two-mode-centralization/proof.md).
Theorem 2 there gives $`\max D=N-\sqrt{n/m}+O_m(1)`$.

**Theorem 1.** For each $`m\ge2`$ there is an effectively computable
$`n_*(m)`$ such that for every $`n\ge n_*(m)`$ there is a unique maximizing
rooted graph up to part-preserving isomorphism. The following rule
gives the maximum and all the labelled solutions. It uses at most
$`2^{m-1}`$ candidate trees and real algebraic operations and rounding.
The maximizers are unchanged if the root is allowed on either side.

Set $`q=m-1`$, $`R=\sqrt{n/m}`$, $`L_1=R`$ and $`L_{i+1}=\sqrt{L_i}`$.
Define positive constants by
```math
  1=\frac{2m}{c_1^2}+\frac{2m^2}{c_1^3},
  \qquad c_i^2=\frac{2m}{c_1\cdots c_{i-1}}\quad (2\le i\le q).
```
The first right hand side decreases from infinity to zero. Write
$`a=4m/c_1^2+6m^2/c_1^3`$. Use a path on $`0,\ldots,q`$ in order on
$`A`$, rooted at 0. Subdivide each edge once using distinct vertices of
$`B`$. Give each $`i`$ private neighbors in $`B`$ to bring its total degree to
```math
 d_0=\frac{n+q+\sum_{i=1}^q s_i}{m},\qquad
 d_i=d_0-s_i\quad(1\le i\le q).                                      \tag{1}
```
The gaps $`s_i`$ are chosen by the rule below. The path already uses
$`q`$ vertices of $`B`$ and contributes $`2q`$ to the total degrees in $`A`$,
so the resulting sizes are correct.

For **real** gaps, form the matrix $`J`$ with these diagonal entries and
with 1 on the two adjacent diagonals, 0 elsewhere. Take its top
eigenvalue $`\mu`$ and positive eigenvector $`t`$ scaled to $`t_0=1`$. Use
```math
 D(s)=\frac{N-\sum_{i=0}^q (1+d_i/\sqrt\mu)t_i}{\sqrt{\sum_{i=0}^q t_i^2}}.
                                                                    \tag{2}
```
All uses of this formula for real gaps are at positive degrees. For integer candidates the actual score is $`D(s)/\sqrt2`$.
Let $`p`$ be the unique continuous maximizer of (2) on
```math
 \mathcal B=\prod_{i=1}^q [c_i L_i/2,2c_i L_i].
```
Equivalently, take the unique interior critical point there. This is
a fixed-size algebraic prescription for each $`m`$, for instance by
real quantifier elimination. It does not require any integer optimization.

* In order $`i=q,q-1,\ldots,2`$, branch over the floor and ceiling of
  $`p_i-\tfrac12\sum_{j>i}(s_j-p_j)`$.
* For $`i=1`$ take the two roundings of
  $`p_1-a^{-1}\sum_{j>1}(s_j-p_j)`$ in the progression
  $`s_1\equiv -n-q-\sum_{j>1}s_j\pmod m`$. In either step an exact
  member needs only one copy.
* The largest of (2) on the resulting list is $`\max D`$.
  Use the winning tuple in (1) and take all labellings of this rooted
  tree, respecting the parts and any prescribed root.

For the winning gaps $`s_i\sim c_i L_i`$. In particular,
```math
 \max D=N-1-R-
 \frac{c_1+2m/c_1+m^2/c_1^2}{2m}
 -\begin{cases}
  \dfrac{c_2}{m\sqrt R}+O_m(R^{-3/4}) & (m\ge3),\\[4pt]
  O_m(R^{-1}) & (m=2).
 \end{cases}                                                        \tag{3}
```
Here and through Section 7, limits are for fixed $`m`$. We prove the
claims with an effective threshold, without estimating its practical
size. Section 9 replaces the continuous optimization by a single
monotone scalar recurrence. Section 8 treats growing parts and
Section 10 gives the full answer at $`m=2`$.

The reason for the hierarchy of scales is that there are two costs
to making a row less prominent. A degree deficit helps suppress
its entry but increases the degree required at the root. At the
first row after the root both the entry and its square affect the
leading tradeoff. Thereafter the linear cost predominates, and
each new balance takes a square root of the preceding scale.
Comparing with paths that match all previous deficits lets us
apply this tradeoff even to the last row.

## 2. Compressing arbitrary graphs

Let $`M`$ be the incidence matrix with row set $`A`$, with 0 the designated
root. The matrix $`J=MM^{\mathsf T}`$ has diagonal degrees $`d_i`$ and
off-diagonal common-neighbor counts $`w_{ij}`$. Its off-diagonal support
is connected, since paths project to walks. Put $`\mu=\lambda^2`$,
where $`\lambda`$ is the Perron eigenvalue of the original graph.
With root value 1 the vector on $`A`$ is $`t`$ as in (2), and that on
$`B`$ is $`M^{\mathsf T}t/\lambda`$. The latter has squared norm
$`t^{\mathsf T}Jt/\mu=\|t\|^2`$. Thus (2) gives the exact score for
arbitrary graphs as well. We may take $`J`$ itself as data. Set
```math
 g_i=\mu-d_i,\quad E=\sum_i d_i-n,\quad T=\sum_{i>0}t_i^2,\quad
 U=\sum_{i>0}\left(1+\frac{d_i-w_{0i}}{\lambda}\right)t_i .
```
We have $`E\ge0`$, $`d_i\ge w_{0i}`$ for $`i>0`$ and
```math
 g_i t_i=\sum_{j\ne i}w_{ij}t_j,\qquad
 m(\mu-R^2)=E+\sum_{i=0}^q g_i,\qquad
 D=\frac{N-1-\lambda-U}{\sqrt{1+T}}.                               \tag{4}
```
In particular $`g_i>0`$, $`\lambda\ge R`$ and $`U\ge0`$. The last identity
uses the root row of $`Jt=\mu t`$. These formulas also hold for the
real path (1), with $`E=q`$ and $`g_0=t_1`$.

Minimize the rescaled loss
```math
 \Phi=2mR(N-1-R-D).
```
This loss is nonnegative by (4) for large $`R`$, since either $`D<0`$
or $`D\le N-1-\lambda`$. We use $`O`$ with constants allowed to depend on $`m`$, and on fixed
compact coordinate ranges when specified. If $`\Phi=O(R)`$, then
$`D=N-1-R-O(1)>0`$, so (4) gives
```math
 \lambda=R+O(1),\quad T=O(R^{-2}),\quad
 E+\sum g_i=O(R),\quad d_i=R^2+O(R),\quad w_{ij}=O(R).
```
Indeed $`D(\sqrt{1+T}-1)\le N-1-R-D`$, and $`w_{ij}\le E`$ since
each common column contributes at least one excess incidence.
Using $`N=mR^2+m`$, (4) now gives uniformly
```math
 \Phi= E+\sum_{i=0}^q g_i+
       2mR^2\sum_{i>0}t_i + m^2 R^3\sum_{i>0}t_i^2+O(1).           \tag{5}
```
To see the error directly, multiply
$`\lambda-R+U+D(\sqrt{1+T}-1)`$ by $`2mR`$.
The first term contributes $`m(\mu-R^2)-m(\lambda-R)^2`$,
the coefficients in $`U`$ are $`R+O(1)`$, and the last term uses
$`D=mR^2+O(R)`$ and $`\sqrt{1+T}-1=T/2+O(T^2)`$.

## 3. A path as a comparison graph

All products and sums of indexed path gaps, scales or their functions
start at 1 unless specified otherwise. An empty product equals 1.
For positive coordinates $`s`$ write $`P_i=s_1\cdots s_i`$ and define
```math
 F_1(s)=s_1+2mR^2/s_1+m^2R^3/s_1^2,\qquad
 F_i(s)=s_i+2mR^2/P_i\quad (i>1),\qquad F=\sum_i F_i .
```
On the real path (1), uniformly for $`z_i=s_i/L_i`$ in a fixed compact
box inside the positive orthant, we have
```math
 \Phi(s)= F(s)+B_R(z),\qquad \|B_R\|_{C^2}=O(1).                  \tag{6}
```
Thus the bound holds also for first and second derivatives in **scaled**
coordinates. Notice that $`R^2/P_i=L_i/(z_1\cdots z_i)`$, so each
$`F_i`$ is $`L_i`$ times a smooth function of $`z_1,\ldots,z_i`$.

Here are details of the error estimate. Put $`\delta=\mu-d_0=t_1`$
and $`r_i=t_i/t_{i-1}`$, $`r_{q+1}=0`$. Then
```math
 r_i=(s_i+\delta-r_{i+1})^{-1},\qquad \delta=r_1 .
```
For large $`R`$ the solution has $`r_i=b_i/L_i`$, with $`b_i`$ smooth
in $`z`$ and $`u=1/L_q`$ up to $`u=0`$ and $`b_i(z,0)=1/z_i`$.
Indeed the equations
$`b_i(z_i+(b_1/R-b_{i+1}/L_{i+1})/L_i)=1`$ (omit the last
successor) involve integer powers of $`u`$ and have invertible
diagonal Jacobian in $`b`$ at zero. The implicit function theorem and
compactness give uniform smooth bounds, and the constructed solution
is positive, so it gives the Perron vector. Consequently
```math
 t_i=P_i^{-1}
 \left(1+O\left(\sum_{h\le i}
   \left(\frac1{R L_h}+\frac{\mathbf1_{h<q}}{L_h L_{h+1}}\right)
 \right)\right).                                                   \tag{7}
```
This follows by multiplying the formulas for $`s_h r_h`$, and the
error inside the parentheses is valid through two $`z`$ derivatives.

In particular $`t_i=O(L_i/R^2)`$, $`\delta=O(1/R)`$, and (1) gives
$`\mu=R^2+O(R)`$ and $`\lambda=R+O(1)`$, with the same derivative
convention. Formula (4) yields $`D=mR^2+O(R)`$. The calculation
of (5) therefore applies in $`C^2`$ as well, by products and smooth
Taylor remainders at $`T=0`$. In (5) the first two terms are
$`q+\sum_{i>0}s_i+m\delta`$. Replacing $`t_i`$ by $`1/P_i`$ in the linear
terms costs $`O(1)`$ by (7) and $`L_i\le L_h`$ for $`h\le i`$. The same
is true in the first square term. All later square terms are
$`O(L_i^2/R)=O(1)`$. This proves (6).

Any fixed such positive box permits rounding to a genuine tree for
large integer $`n`$. Round each $`s_i`$ for $`i>1`$ to a nearest integer
and $`s_1`$ to the nearest admissible residue in (1). The changes
are at most $`m`$ and the degrees are $`R^2+O(R)`$, large enough to
supply all path incidences. These changes cost $`O(1)`$ in $`F`$,
since $`\partial F_i/\partial s_h=O(L_i/L_h)`$ for $`h\le i`$.
In particular the trial $`z_i=c_i`$ shows that the minimum loss is
$`O(R)`$. It follows that (5) applies to every optimizer. This
argument does not assume the designated root has a maximum entry.

## 4. One vertex at each distance

Work in the support graph on $`A`$, with edge weights $`w_{ij}`$. Use
distances from 0 in this graph. We prove by induction for each
$`k=1,\ldots,q`$ that eventually level $`k`$ consists of a single vertex,
joined to the preceding one with weight 1, and its gap $`g_k`$ satisfies
$`g_k/L_k\to c_k`$. Relabel singleton levels by their distance.

Assume the assertion through $`k-1`$. There must be vertices at level
$`k`$, since there are still $`m-k`$ vertices and the support is connected.
Along the prefix (4) gives $`t_i\ge1/(g_1\cdots g_i)`$. For each
vertex $`v`$ at level $`k`$ write $`w_v=w_{k-1,v}`$. This is positive,
and
```math
 t_v\ge\frac{w_v}{g_1\cdots g_{k-1}g_v}.
```
For $`x>0`$ put
```math
 f_1(x,w)=x+\frac{2mw}{x}+\frac{m^2w^2}{x^2},\qquad
 f_k(x,w)=x+\frac{2mw}{x\prod_{i<k}(g_i/L_i)}\quad(k>1).
```
Using (5), keeping the first square at level 1 and dropping unnecessary
nonnegative terms, yields
```math
 \Phi\ \ge\ \sum_{i<k} F_i(g)+
 L_k\sum_{v\text{ at level }k} f_k(g_v/L_k,w_v)-O(1).               \tag{8}
```
Here and below the prefix sums start at 1. Use a comparison path
with prescribed real gaps $`s_i=g_i`$ for $`i<k`$ and $`s_i=c_i L_i`$ for
$`i\ge k`$, then round as in Section 3. Its loss bounds the optimal
loss above by
```math
 \sum_{i<k}F_i(g)+L_k f_k(c_k,1)+o(L_k).                           \tag{9}
```
Indeed each subsequent $`L_i=o(L_k)`$ and the rounding and expansion
errors are bounded. Thus previously chosen terms cancel without
needing a rate for their convergence.

The coefficients of $`f_k`$ have positive limits. At $`w=1`$ the
limiting function diverges at either end of $`(0,\infty)`$ and has its
unique minimum at $`c_k`$, by differentiation. The minimum is positive
and increases strictly for $`w=2`$, by evaluation at the new minimum.
The bound from (8) and (9) confines all the arguments $`g_v/L_k`$ to
a compact subinterval of $`(0,\infty)`$, since both $`x`$ and a fixed
positive multiple of $`1/x`$ are bounded above. Each weight is either
1 or at least 2. Consequently two or more vertices, or a weight at
least 2, are impossible for large $`R`$. For the one remaining vertex
every subsequential limit of its scaled gap must minimize the
limiting function. This proves the induction.

All edges in the support now join consecutive levels and all have
weight 1. A column incident with three rows would give a triangle,
so the only nonprivate columns are precisely the $`q`$ distinct
subdividers. The graph is exactly (1), with
$`s_i=g_i-g_0`$ and $`g_0=t_1=O(1/R)`$. In particular all optimal
gaps are interior to $`\mathcal B`$ and have the claimed asymptotics.
This excludes cycles of arbitrary length and multiplicity of shared
neighbors in the original problem.

## 5. Rounding

All derivatives in this section are in the unscaled variables $`s_i`$.
Write $`H`$ for the Hessian of $`\Phi`$. On $`\mathcal B`$ the diagonal
entries are bounded above and below by positive constants times
$`1/L_i`$, and $`H_{ij}=O(1/L_i)`$ for $`i<j`$. In fact the contribution
of $`F_i`$ to the diagonal is a positive continuous function of the
scaled coordinates divided by $`L_i`$, later $`F_h`$ contribute
$`O(L_h/L_i^2)`$, and (6) gives a remainder $`O(1/L_i^2)`$.
For mixed derivatives only $`h\ge j`$ contribute to $`F`$, with
bound $`O(L_h/(L_iL_j))`$ and the remainder is $`O(1/(L_iL_j))`$.
After multiplying row and column $`i`$ each by $`\sqrt{L_i}`$ the
off-diagonal entries tend to zero uniformly. Thus the Hessian is
positive definite throughout the box for large $`R`$.

A continuous minimum of $`\Phi`$ exists in the box. It has
$`p_i/L_i\to c_i`$, by successively comparing its coordinates
from $`i`$ onwards to $`c_j L_j`$, keeping its preceding coordinates
fixed. Explicitly, (6) cancels the prefix exactly, and division by
$`L_i`$ leaves only the comparison at level $`i`$ up to $`o(1)`$, with
the same unique limiting minimum as in Section 4. Thus the minimum
is interior, and strict convexity proves the assertions about $`p`$.

Whenever $`s_i/L_i\to c_i`$ for all $`i`$, row scaling gives
```math
 c_i L_i H_{ij}\ \longrightarrow\
 K_{ij}=
 \begin{cases}
  0& j<i,\\
  a& j=i=1,\\
  2& j=i>1,\\
  1& j>i .
 \end{cases}                                                       \tag{10}
```
For $`i<j`$ the only surviving term comes from
$`(2mR^2/P_j)/(s_i s_j)`$ since $`2mR^2/P_j\sim s_j`$. The other
entries follow from the diagonal derivatives above and symmetry.
This convergence holds uniformly on segments whose endpoints both
have the indicated limits, including bounded perturbations.

For any optimal integer tuple $`s`$, moves in either direction by
$`m e_1`$ and by $`e_i-e_1`$ for $`i>1`$ preserve the residue and give
valid trees for large $`R`$. Taylor's formula along both signs of each
move and (10) give
```math
 c_1 L_1|\partial_1\Phi(s)|\le ma/2+o(1),\qquad
 c_i L_i|\partial_i\Phi(s)|\le1+o(1)\quad(i>1).                    \tag{11}
```
For the second inequality the first bound absorbs the term
$`\partial_1\Phi`$ since $`L_i/L_1\to0`$, and in the second directional
derivative the terms involving row 1 also vanish after scaling.
Now $`\nabla\Phi(p)=0`$. Integrate the Hessian from $`p`$ to $`s`$ and
multiply each row by $`c_i L_i`$. The resulting matrix tends to the
invertible triangular matrix $`K`$, so (11) first implies
$`h=s-p=O(1)`$ and then
```math
 |a h_1+\sum_{j>1}h_j|\le ma/2+o(1),\qquad
 |2h_i+\sum_{j>i}h_j|\le1+o(1)\quad(i>1).                          \tag{12}
```
Thus the distance to each indicated rounding center is strictly
less than the spacing of the corresponding progression. This
proves the candidate rule. All generated candidates are within
$`O(1)`$ of $`p`$ by backward substitution, hence valid for large $`R`$.

For later use, a more precise first gap follows from $`\partial_1\Phi(p)=0`$.
Write $`b(z)=z+2m/z+m^2/z^2`$. By (6),
```math
 b'(p_1/R)=\sum_{j>1}\frac{2mR^2}{P_j(p)p_1}+O(1/R).
```
Here $`b'(c_1)=0`$ and $`c_1 b''(c_1)=a`$. For $`q\ge2`$ the leading
term on the right is $`(c_2/c_1)R^{-1/2}(1+o(1))`$. Hence
```math
 s_1=c_1R+(c_2/a)\sqrt R+o(\sqrt R)\quad(q\ge2),                    \tag{13}
```
and $`s_1=c_1R+O(1)`$ for $`q=1`$. To verify (3), (6) now gives
$`F_1=Rb(c_1)+O(1)`$ and for $`q\ge2`$
$`F_2\ge2\sqrt{2mR^2/s_1}=2c_2\sqrt R+O(1)`$.
For $`q>2`$ subsequent terms are positive of order $`R^{1/4}`$ or less, and
the same trial $`z=c`$ with rounding gives the matching upper
bound through that error. For $`q=2`$ there are no subsequent terms.

## 6. Why there are no eventual ties

We prove uniqueness even among the generated candidates. All have
$`s_i/L_i\to c_i`$ and satisfy (13) when applicable. The estimates
below apply to any tuples with those properties. In this section
the degrees are integers when we use algebraic integrality.

### 6.1. Irreducibility

Denote the eigenvalue of $`J`$ near $`d_i`$ by $`\theta_i`$. All pairwise
diagonal separations tend to infinity. In fact $`\theta_i=d_i+o(1)`$,
and the associated real unit eigenvector $`u^{(i)}`$, chosen positive
in position $`i`$, tends to $`e_i`$. These facts hold uniformly also
when any path edges are reduced to weights in $`[0,1]`$. To see this,
the off-diagonal matrix has operator norm at most 2 by its absolute
row sums, so by the min-max principle there is one simple eigenvalue
within 2 of each diagonal entry. The eigenvector equations away
from $`i`$ give entries $`o(1)`$, then the $`i`$-th equation gives the
eigenvalue estimate.

For every nonempty proper subset $`I`$ of indices we claim
```math
 0<\left|\sum_{i\in I}(\theta_i-d_i)\right|<1                       \tag{14}
```
eventually. Reduce all edges crossing the cut to a common weight
$`t\in[0,1]`$, and let $`P`$ be the orthogonal projection onto the
eigenvectors indexed by $`I`$ at this weight. The derivative of the
eigenvalue sum is $`2\sum_{\{i,j\}\text{ crossing}} P_{ij}`$, by
differentiating the normalized simple eigenvalue equations. They
are smooth locally by simplicity. For each such edge orient $`i\in I`$.
Commuting $`P`$ with this weighted matrix gives
```math
 (d_i-d_j)P_{ij}=t+o(1)
```
uniformly, since $`P`$ tends to the diagonal indicator of $`I`$ and
the off-diagonal weights are bounded. At $`t=0`$ the sum is the trace
on $`I`$ by the block decomposition. Integration gives for the signed
sum in (14) the expression
$`\sum_{\mathrm{crossing}}(1+o(1))/(d_i-d_j)`$.
For $`q\ge2`$ the first two edge gaps have comparable size, both
asymptotic in magnitude to $`s_1`$. If both edges cross, their
contributions have the **same sign**, since $`d_1`$ is smaller than
both neighbors and the two neighbors lie on the same side of the cut.
Every successive edge $`(j,j+1)`$ for $`j\ge2`$ has absolute gap
asymptotic to $`s_j`$, of strictly smaller order than the preceding
gap. Thus the last crossing dominates unless only the first two
edges are involved, when the sign observation suffices. A single
edge is immediate. This proves (14) since there are finitely many
cuts. A proper monic rational factor of the characteristic polynomial
would be integral by Gauss's lemma and have an integer sum of roots,
contradicting (14). Thus the characteristic polynomial is irreducible.

### 6.2. Distinguishing eigenvalues using the score

For each $`i`$ and either sign $`\epsilon=\pm1`$ set, with $`u=u^{(i)}`$,
```math
 Z_{i,\epsilon}
 =\left|N u_0-\sum_j u_j-\frac{\epsilon}{\sqrt{\theta_i}}
                   \sum_j d_j u_j\right| .
```
We show that for two candidate tuples at the same sizes a match
of $`Z`$ values forces the same index $`i`$, regardless of the signs.
All estimates here use only real matrices. Put $`k=m/c_1`$, so
$`m=2k^2(1+k)`$.

First, $`Z_{0,\epsilon}\sim N`$, since $`u^{(0)}\to e_0`$ and
$`d_j/\sqrt{\theta_i}=R+O(1)`$. For $`i>0`$ we need greater precision.
The coordinate at 0 satisfies
```math
 u^{(i)}_0=-\frac{1+o(1)}{s_1\cdots s_i}.
                                                                    \tag{15}
```
Indeed solve the left segment of the tridiagonal equations by
$`u_j/u_{j+1}=(\theta_i-d_j-u_{j-1}/u_j)^{-1}`$ starting at $`j=0`$
with the preceding ratio zero. Equivalently define the multipliers
by this recursion and substitute $`u_j`$ as the multiplier times
$`u_{j+1}`$. All denominators grow in magnitude, the first is
asymptotic to $`-s_i`$, and for $`1\le j<i`$ they are asymptotic to
$`s_j`$. The analogous recursion from the right has denominators
asymptotic to $`-s_i`$ for $`j>i`$. In particular for $`i=1`$ all
entries away from 1 are $`O(1/R)`$, $`u_1=1+O(R^{-2})`$ and
$`u_0=-1/s_1+O(R^{-2})`$. Thus
```math
 Z_{1,\epsilon}=R\,|mR/s_1+\epsilon|+O(1).                         \tag{16}
```

For $`i\ge2`$ the ratios give
```math
 \sum_j u^{(i)}_j =
 \begin{cases}
  1-(1+o(1))/s_i & i<q,\\
  1+(1+o(1))/s_{q-1} & i=q.
 \end{cases}                                                       \tag{17}
```
For the first row the right neighbor gives the displayed correction,
the left neighbor contributes $`O(1/s_{i-1})=o(1/s_i)`$, and entries
farther away have another vanishing factor. For the second row only
the left neighbor contributes at the displayed order. In both cases
unit normalization changes the main entry by at most the order of
the squared largest correction.

By (15), $`Nu^{(i)}_0\sim-mL_i/(c_1\cdots c_i)`$ for $`i>0`$.
Thus $`Z_{i,\epsilon}\sim R`$ for $`i\ge2`$ and more precisely
$`Z_{i,\epsilon}=R\sum_j u^{(i)}_j-\epsilon Nu^{(i)}_0+O(1)`$.
The signs here follow by taking the absolute value of a quantity
with leading term $`-\epsilon R`$. Consequently
```math
 Z_{i,\epsilon}-R =
 \begin{cases}
  (-\mathbf1_{2<q}+\epsilon k)\sqrt R/c_2+o(\sqrt R) & i=2,\\
  -(1+o(1))R/s_i & 3\le i<q,\\
  (1+o(1))R/s_{q-1} & i=q\ge3 .
 \end{cases}                                                       \tag{18}
```
In the last line $`L_q=o(R/L_{q-1})`$ for $`q\ge3`$.
For $`q\ge4`$ the indices from 3 onwards are distinguished by the
orders and signs in (18), all of magnitude larger than $`\sqrt R`$.
For $`q=3`$, $`m=4`$ and $`k=1`$, the coefficients of $`\sqrt R/c_2`$
at index 2 are 0 and $`-2`$ while at index 3 the coefficient is 1.
For $`q\le2`$ there is at most one index in (18).

Finally (16) has limiting ratio to $`R`$ different from 1 unless
$`k=2`$ and $`\epsilon=-1`$. In that case $`m=24`$,
$`c_1=12,\ c_2=2,\ a=8/3`$, and (13) gives
$`Z_{1,-1}-R=-(1/8)\sqrt R+o(\sqrt R)`$. At index 2 the coefficients
of $`\sqrt R`$ are $`1/2`$ and $`-3/2`$. This finishes the claimed
separation, including all sign choices.

### 6.3. Recovering the gaps

Suppose two candidates give identical scores. Use primes to distinguish
their data, and let $`\alpha=\theta_0-\theta'_0`$. Take a common finite
normal extension of the rationals containing all roots of the two
characteristic polynomials and their square roots. Every automorphism
sends the two top eigenvalues to some $`\theta_i,\theta'_j`$. The
**squared** scores map to $`Z_{i,\epsilon}^2,Z'_{j,\epsilon'}{}^2`$
for some signs. Indeed we can use the eigenvector with coordinate
0 equal to 1 from the path recurrence, rational in the eigenvalue
(the first coordinate cannot vanish by the recurrence), and divide
the squared numerator of (2) by its squared norm. This identity is
preserved under the automorphism, and all the eigenvalues are positive.
Hence $`i=j`$ by Section 6.2.

By (12) and the rounding rule the degree differences at each index
are bounded independently of $`n`$. Choose a fixed integer $`B_0`$
larger than their absolute values. Each conjugate of $`\alpha`$
therefore differs by $`o(1)`$ from an integer in $`[-B_0,B_0]`$.
The algebraic integer
```math
 \prod_{\ell=-B_0}^{B_0}(\alpha-\ell)
```
has every conjugate of absolute value less than 1 for large $`R`$,
so it is zero by the integer norm. Thus $`\alpha`$ is an integer.
Irreducibility from Section 6.1 and transitivity on roots imply
$`\theta_i-\theta'_i=\alpha`$ for every $`i`$. The traces agree by
(1), so $`\alpha=0`$. Finally $`d_i-d'_i=o(1)`$ is integral, whence
all degrees agree. This proves uniqueness.

## 7. Effectivity and choice of side

We detail why the threshold is computable. In particular, there is no
need to decide an eventual statement with unbounded integer quantifiers.
Use the standard quantifier elimination theorem for real closed fields
in the following algorithm. For each fixed input $`m`$, search increasing
integer cutoffs until all the tests below hold for every **real** $`n`$
at or above the cutoff. Each test is a first-order real sentence with rational
or specified real algebraic coefficients. The search terminates by the
preceding arguments as detailed below.

1. Require (1) to have degrees greater than 2 throughout $`\mathcal B`$
   enlarged by $`2m`$ in each direction. Require a unique maximizer $`p`$
   of (2) on $`\mathcal B`$, interior and the only interior critical
   point. These conditions hold by Sections 3 and 5. Eigenvectors in
   (2) are specified by their equations and positivity. Derivatives
   can equivalently be defined by the real limit formula.
2. To test the structural and rounding conclusions, use a real variable
   $`b_S`$ for each nonempty subset $`S\subseteq A`$. It counts columns of
   type $`S`$. Require nonnegativity and sum $`n`$. For $`|S|\ge2`$ require
   $`b_S=0`$, $`b_S=1`$ or $`b_S\ge2`$. Form
   $`J=\sum_S b_S\mathbf1_S\mathbf1_S^{\mathsf T}`$ with connected support
   (a finite cut test). Evaluate $`D`$ by (2) for this matrix.
   Restrict attention to data passing both of the following tests.
   * For every $`s\in\mathcal B`$ there exists $`s'`$ within $`m`$ in
     sup norm with $`D(s')\le D`$.
   * If the data describe a path (1) in any order starting at 0
     with gaps in $`\mathcal B`$, no move of either sign from Section 5
     increases $`D`$.

   Every integer optimizer passes by rounding and optimality.
   Require that **all** such real data describe a path (1) rooted
   at an endpoint with gaps in $`\mathcal B`$, and satisfy
   ```math
    |s_i-p_i+\tfrac12\sum_{j>i}(s_j-p_j)|<1\quad(i>1),\qquad
    |s_1-p_1+a^{-1}\sum_{j>1}(s_j-p_j)|<m .
   ```
   These tests eventually hold. Indeed (4) and (5) are valid for
   the stated real data, including $`w_{ij}\le E`$. All nonzero
   weights are 1 or at least 2. The first test supplies all the
   comparisons used in Sections 3 and 4, with the same $`O(1)`$ error,
   since every scaled comparison point used there lies eventually in the box
   by the prefix induction. The second test supplies (11). Thus the
   proofs through (12) apply along every sequence of these real data
   with $`n\to\infty`$, proving eventual validity.
3. Set $`M_0=m(2^q-1)`$. Every rounding output satisfies
   $`\sum |s_i-p_i|\le M_0`$ by backward substitution, as each new
   absolute error is at most $`m`$ plus the sum so far. Require for
   **all real tuples** in this larger neighborhood that the degrees
   exceed 2 and the gaps exceed 3. Require also that the eigenvalues
   be simple and positive with distinct nearest-diagonal matching,
   that $`\theta_0`$ be the largest, that (14) hold, and that the $`Z`$ values for
   any two tuples at distinct indices be unequal for both choices
   of each sign. Take $`B_0=4M_0+1`$ and additionally require
   ```math
     |\theta_i-d_i|<\tfrac14(2B_0+2)^{-2B_0-1}.
   ```
   These conditions hold eventually by Sections 5 and 6.1–6.2,
   since (13) follows for the whole neighborhood from the estimate
   for $`p`$. For two integer candidates each degree difference has
   magnitude $`<B_0`$ by (1). The last display ensures the small
   conjugate bound used in Section 6.3, since one factor is at most
   twice this error and the remaining $`2B_0`$ factors are each at
   most $`2B_0+2`$ in magnitude.
4. For a vertex in $`B`$ the entry of $`\sqrt2 y`$ is at most
   $`\sqrt m/\lambda\le\sqrt m/R`$ by Cauchy–Schwarz on the normalized
   vector in $`A`$. Require $`D(s)>N\sqrt m/R`$ throughout the rounding
   neighborhood of step 3, and that the root value 1 in (2)
   strictly exceed the other $`t_i`$ there. These follow from (6)
   and (7). This proves also the assertion for a free choice of side.

All disjunctions over path orders, neighbor sets or eigenvalue indices
are finite for given $`m`$. In step 2 the phrase “describe a path”
means precisely one column of each consecutive pair type, no other
shared columns, and singleton counts given by the degrees less the
path incidences. No integrality is imposed in the real tests. For
integer input sizes, the algebraic data $`p`$ and all the candidate
scores can likewise be isolated and compared exactly. This completes
Theorem 1.

## 8. When both parts grow

Here $`m`$ need not be fixed. Put $`A_*=(2N)^{1/5}`$ and $`b=\min(m,n)`$.
We use $`A_*`$ to avoid confusing this scale with the part $`A`$.
The following theorem applies in particular at every fixed positive
limiting ratio $`n/m`$.

**Theorem 2.** Suppose $`b/N^{3/5}\to\infty`$. For all sufficiently
large members of such a sequence, every maximizer has the same
root degree $`d`$, given below. All but one neighbor of the root are
leaves. Starting with the remaining edge there is a path with no
branching at its internal vertices for at least
$`2b-O(N^{3/5})`$ edges. In the units of Section 1,
```math
 \begin{split}
 \max D &= D_\infty(d)+O\left(e^{-(2/5-o(1))b\log N}\right),\\
 D_\infty(d)&=\left(N-1-x-\frac1{x-1}\right)\sqrt{1-x^{-4}},
                 \qquad x=\sqrt{d-2},\\
 \max D &= N-1-\tfrac54 A_* - A_*^{-1}- A_*^{-2}+O(A_*^{-3}).
 \end{split}                                                       \tag{19}
```
To get $`d`$, maximize the middle expression first over real
$`x\in[A_*/2,2A_*]`$. The unique maximizer $`x_*`$ has
$`x_*^2=A_*^2+2/5+O(A_*^{-1})`$. Take for $`d-2`$ whichever of
$`\lfloor x_*^2\rfloor,\lceil x_*^2\rceil`$ gives the larger
$`D_\infty`$, counting coincident choices once. The assertions hold
with either prescribed side, and hence also with a free root.
They do not classify the possibly branching far end.

### 8.1. Reference values and realizations

Use the root-normalized eigenvector on the original graph, calling
its entries $`X_v`$ with root entry 1. In (4), $`U`$ is exactly the
sum of entries at distances at least 2 from the root and $`T`$ the
sum of squares at positive even distances. For $`\lambda>2`$ write
$`r=r(\lambda)=(\lambda-\sqrt{\lambda^2-4})/2`$, so
$`r+r^{-1}=\lambda`$ and $`0<r<1`$. A root with $`d-1`$ leaves and
one infinite path with entries $`r^i`$ at distances $`i\ge1`$ has
the formal root equation $`\lambda=(d-1)/\lambda+r`$, so $`d-1=\lambda/r=1+r^{-2}`$ and
```math
 r_d=(d-2)^{-1/2},\quad \lambda_d=r_d+1/r_d,\quad
 U_d=r_d^2/(1-r_d),\quad T_d=r_d^4/(1-r_d^4).
```
Substitution in (4) gives $`D_\infty`$. Only these geometric series
are needed, with no spectral assumption on infinite graphs.

For every integer $`d`$ with $`A_*/2\le\sqrt{d-2}\le2A_*`$ we can
realize a finite tree with
```math
 |D-D_\infty(d)|\le C N^2 r_d^L,\qquad
 L=2\lfloor b-200N^{3/5}\rfloor .                                  \tag{20}
```
Start with the root, $`d-1`$ leaves and a path of $`L`$ edges at the
root, ending in $`A`$. Each remaining count
$`m-1-L/2,\ n-d+1-L/2`$ exceeds $`100N^{3/5}`$ eventually. Make the
remaining graph a path starting in $`B`$ alternating through equal
numbers from both parts until the smaller is exhausted, adding
the excess as private leaves spread evenly at the vertices of the
smaller part. Join the start by one edge to the end of the prefix.
In this remaining graph the two within-part degree maxima are bounded by
2 and $`3+N^{2/5}/100`$, ordering the larger part first. Its adjacency
matrix $`W`$ has norm at most the square root of the product by
bounding the row sums of the squared matrix. In particular
$`\|W\|\le\sqrt d/2`$ for large $`N`$.

Here is the estimate behind (20), also valid with no remaining
graph and any path length $`L\ge2`$. Write $`X_i`$ for the entries on
the path, $`a_i=X_i/X_{i-1}`$. The eigenvalue satisfies
$`\lambda\ge\sqrt d`$ by (4). The vector in the remaining graph is
$`X_L(\lambda I-W)^{-1}e`$ for the joining coordinate vector $`e`$.
Its norm is at most $`2X_L/\lambda`$. Thus
```math
 a_i=(\lambda-a_{i+1})^{-1},\quad 1\le i\le L,\qquad
 0\le a_{L+1}\le2/\lambda ,
```
where $`a_{L+1}`$ is the joining entry divided by $`X_L`$, or 0.
Induction gives $`a_i\le2/\lambda`$. The identity
$`a_i-r=a_i r(a_{i+1}-r)`$ gives
$`|a_i/r-1|\le C(4/\lambda^2)^{L+1-i}`$.
Since these errors sum to $`O(\lambda^{-2})`$, every product of
consecutive $`a_i/r`$ is bounded by 2. Iterating the identity again
therefore gives $`|a_i/r-1|\le C r^{2(L+1-i)}`$. Multiplication yields
```math
 |X_i-r^i|\le C r^{2L+2-i}\quad(1\le i\le L).
```
At the root $`\lambda^2=d+X_2`$. As
$`\lambda_d^2=d+r_d^2`$ and $`r(\lambda)`$ is decreasing, this gives
$`|\lambda^2-\lambda_d^2|\le C r^{2L}`$.
We can replace $`r^L`$ by $`O(r_d^L)`$ in the bounds, since
$`|(\log r)'|=1/\sqrt{\lambda^2-4}`$ and
$`L(2/\sqrt d)^{2L}=o(1)`$ uniformly. Summing path errors and geometric
tails and using Cauchy–Schwarz for the remaining graph gives
$`|U-U_d|+|T-T_d|\le C N r_d^L`$ by the geometric formulas
(their derivatives in $`\lambda`$ are bounded). Formula (4) gives
(20). For a finite path without further vertices the same argument
uses its actual length, including when that length is odd.

### 8.2. Localizing the optimum

In the rest of Section 8 abbreviate $`A_*`$ by $`u`$. The trial with $`d-2`$
nearest $`u^2`$ gives $`N-1-D\le(5/4+o(1))u`$ by (20) and expansion
of $`D_\infty`$. For any optimizer (4) implies
```math
 N-1-D=\lambda+U+D(\sqrt{1+T}-1).
```
Thus $`D\sim N`$, $`\lambda=O(u)`$ and $`T=O(u/N)=O(u^{-4})`$.
For $`i>0`$, (4) gives $`t_i\ge w_{0i}/\lambda^2`$, and at least one
such common-neighbor count is positive. Hence $`\lambda\gtrsim u`$
(that is, bounded below by a positive constant times $`u`$), and
```math
 (5/4+o(1))u\ \ge\ \lambda+
 (1-o(1))\,\frac{N}{2\lambda^4}\sum_{i>0}w_{0i}^2 .
```
Dividing by $`u`$ and putting $`z=\lambda/u`$ gives a term
$`z+(1-o(1))\sum w_{0i}^2/(4z^4)`$. For positive $`z`$ the minimum of $`z+K/(4z^4)`$ is
$`5K^{1/5}/4`$ at $`z=K^{1/5}`$. Since the sum of squares is a positive
integer, it is eventually 1 and $`\lambda/u\to1`$. There is exactly
one distance-2 vertex, reached through one neighbor. Thus $`d-1`$
neighbors are leaves, $`\lambda^2=d+X_2`$, and
$`X_2=O(u^{-2})`$. In particular $`d\sim u^2`$, inside the range
of (20).

### 8.3. The first branch costs more than truncating a long path

If each nonempty distance level starting at 2 is a singleton, the
graph is the finite path with root leaves already discussed, of path
length $`N-d\ge L`$ for large $`N`$. Indeed bipartiteness forces every
edge to join consecutive levels. Otherwise let $`j\ge3`$ be the first
distance with at least two vertices, all adjacent to the sole
predecessor. For the singleton prefix include as $`X_1`$ the unique
nonleaf neighbor's entry. Every vertex at level $`j`$ has entry
at least $`X_{j-1}/\lambda`$. The equation one step back gives
```math
 X_{j-1}/X_{j-2}\ge(\lambda-2/\lambda)^{-1}
   = r\,\frac{1+r^2}{1+r^4}\ge r(1+r^2/2).
```
The same recurrence as in Section 8.1 now gives $`X_i\ge r^i`$
for all $`1\le i<j`$. Put $`\Delta=X_2-r^2\ge0`$. Then
$`\lambda\ge\lambda_d`$ and
$`\Delta\ge\lambda^2-\lambda_d^2`$ by the root equation.

The prefix and the two vertices at level $`j`$ give
```math
 U\ \ge\ \frac{r^2}{1-r}+\Delta+\tfrac12 r^j,\qquad
 T\ \ge\ \frac{r^4}{1-r^4}+r^2\Delta .                            \tag{21}
```
For the first inequality the two entries contribute at least
$`2r^j/(1+r^2)`$, exceeding $`r^j/(1-r)+r^j/2`$ for small $`r`$.
For the second, reserve half of $`X_2^2-r^4`$ for the term
$`r^2\Delta`$. If $`j`$ is even the two squares at that level cover
$`r^{2j}/(1-r^4)`$. If $`j`$ is odd, even half of the surplus at
$`j-1`$ is at least $`r^{2j}/2`$ by the strengthened ratio above.
This covers the missing $`r^{2j+2}/(1-r^4)`$ even if $`j=3`$.

The derivatives in $`\lambda`$ of $`r^2/(1-r)`$ and $`r^4/(1-r^4)`$
are respectively $`O(u^{-3})`$ and $`O(u^{-5})`$ in magnitude between
$`\lambda_d`$ and $`\lambda`$, since both endpoints are asymptotic
to $`u`$. As $`\Delta\ge(\lambda+\lambda_d)(\lambda-\lambda_d)`$,
(21) implies $`U\ge U_d+r^j/2`$ and $`T\ge T_d`$ for large $`N`$.
Consequently
```math
 D\le D_\infty(d)-r^j/3 .
```
Comparison with (20) for this very degree gives $`r^j\le3CN^2r_d^L`$.
Also $`0\le\lambda^2-\lambda_d^2\le X_2=O(u^{-2})`$ gives
$`\log(r_d/r)=O(u^{-4})`$. Taking logarithms and using $`j\le N`$,
we get $`(L-j)\log(1/r_d)\le O(\log N+Nu^{-4})`$. This proves the
claimed length of the unbranched segment, up to the vertex at
distance $`j-1`$. It also bounds the optimal score above by
$`D_\infty(d)+O(N^2 r_d^L)`$, as in the case without a branch.

### 8.4. Choosing the integer degree

On $`[u/2,2u]`$ minimize
```math
 H(x)=N-1-\left(N-1-x-1/(x-1)\right)\sqrt{1-x^{-4}} .
```
Taylor expansion gives
```math
 H(x)=x+\frac{N}{2x^4}+\frac1{x-1}+O(u^{-3}),
```
where the error has derivatives of order $`h=1,2`$ bounded by
$`O(u^{-3-h})`$. Indeed the omitted terms are
$`-(1+x+1/(x-1))/(2x^4)`$ and a smooth Taylor remainder of order
$`O(Nx^{-8})`$, with these derivative bounds by rescaling $`x/u`$.
Hence $`H''(x)=10N/x^6+O(u^{-3})>0`$ and $`H'`$ changes sign.
Since $`H'(u)=-u^{-2}+O(u^{-3})`$, the zero is
$`x_*=u+1/(5u)+O(u^{-2})`$ by the mean value theorem, first using
$`H''\gtrsim1/u`$, then $`H''=5/u+O(u^{-3})`$ within $`O(1/u)`$ of $`u`$.
This proves the rounding claim for the reference values, except
for possible ties. Both rounded values of $`x`$ are $`u+O(1/u)`$.
The Taylor estimate at $`u`$ gives the last line of (19).

To transfer the integer optimum to actual graphs, write $`k=d-2`$.
The reference value is
```math
 \left(N-1-\frac{1}{k-1}-\frac{k}{k-1}\sqrt k\right)
 \frac{\sqrt{k^2-1}}{k}.
```
Its square has the form $`A_k+B_k\sqrt k`$ with rational coefficients
and $`B_k\ne0`$ in our range. Consecutive integers $`k,k+1>1`$ have
distinct squarefree parts, since they are coprime and cannot both
be squares. Thus their squared reference values differ, by linear
independence of 1 and the distinct irrational square roots when
both are irrational (or by irrationality if only one is). The best
and second best on the integer interval are adjacent by strict
monotonicity on each side of the continuous maximum. Their gap
is at least $`N^{-O(1)}`$. Indeed multiply the difference by the
product of the two denominators $`k(k-1)`$ and $`(k+1)k`$. This gives
a nonzero algebraic integer in an extension generated by four square
roots, of degree at most 16, with all conjugates polynomially bounded
in $`N`$. The absolute norm is at least 1, giving the bound after
division. This dominates the errors in (20) and Section 8.3,
uniformly since $`\log(1/r_d)=\frac15\log N+O(1)`$. Therefore the
prescribed integer degree is forced, and those same errors imply
(19). This completes Theorem 2.

## 9. A one-variable implementation of Theorem 1

Here is a practical alternative to computing $`p`$. The threshold in
Theorem 1 may be increased effectively for this version. Use
$`k=m/c_1`$ as in Section 6, so $`2k^2(1+k)=m`$, $`a=2+k/(1+k)`$.
Define constants with indices $`1,\ldots,q+1`$ by
```math
 \gamma_1=-(1+k)-2k+\frac1{1+k}-\mathbf1_{q\ge2}k,\qquad
 \gamma_2=-k\ \ (q\ge2),
```
with all other entries zero, including $`\gamma_{q+1}`$. Starting from
one positive unknown $`v_1`$, form
```math
 v_{i+1}=v_i+\gamma_i-\gamma_{i+1}
          -\frac{2n}{v_1\cdots v_i}
          -\mathbf1_{i=1}\frac{2m^2R^3}{v_1^2}\quad (1\le i\le q).
                                                                    \tag{22}
```
Require $`v_i>0`$ through $`q`$ and $`v_{q+1}=0`$. There is a unique
solution. On the ray where all preceding iterates are positive the
next iterate is strictly increasing from minus infinity to infinity.
Indeed this holds first for $`v_2`$, and at every later left endpoint
the last denominator product tends to zero. This proves the claim
by induction. Use $`v`$ in place of $`p`$ in Section 1. Even rounding
centers evaluated with absolute error $`\le1/16`$ relative to this new
rule suffice.

For the proof we need only the bounded term in (6). Uniformly on
the scaled box, including one derivative,
```math
 B_R(z)=q-\frac{z_1^2}{4m}+\frac{2m}{z_1}+1-2m
              -\frac{m}{z_1^2}
              +\mathbf1_{q\ge2}\frac{m^2}{z_1^2z_2^2}+o(1)
          =:B(z)+o(1),                                              \tag{23}
```
where the last summand is omitted entirely for $`q=1`$. To verify
this, in the calculation of (5) use
$`\lambda-R=z_1/(2m)+o(1)`$. The first contribution beyond $`\sum s_i`$
is $`q-m(\lambda-R)^2+m\delta`$. In $`U`$ the coefficient of $`t_1`$
is $`R`$ plus $`1+z_1/(2m)-z_1+o(1)`$, while the corresponding
bounded differences for later terms contribute $`o(1)`$ after scaling.
In the square term $`D=mR^2-R+O(1)`$ yields the correction
$`-m/z_1^2`$ and the second square, when present, contributes
$`m^2/(z_1^2z_2^2)`$. The remaining squares and $`O(R^3T^2)`$ vanish.
The substitution errors from (7) are $`o(1)`$ here since each
$`L_h`$ tends to infinity, also after scaled differentiation.

In particular $`c_i\partial_i B(c)=\gamma_i`$, using
$`c_1^2=2m(1+k)`$ and $`c_2^2=2k`$ if present. Minimize
$`F(s)+\sum_i\gamma_i\log(s_i/L_i)`$ on $`\mathcal B`$.
The bounded perturbation permits exactly the successive comparisons
of Section 5, so every such minimizer has $`s_i/L_i\to c_i`$ and is
interior. Its stationary equations after multiplication by $`s_i`$ are
```math
 s_i+\gamma_i=\sum_{j\ge i}2mR^2/P_j+
                   \mathbf1_{i=1}2m^2R^3/s_1^2 .
```
Consecutive differences and the last equation give (22), proving
the minimizer is $`v`$. By (23) each $`c_iL_i\partial_i\Phi(v)=o(1)`$
(the derivative of $`\Phi`$ is now in unscaled coordinates). The
integrated matrix in (10) therefore gives $`v-p=o(1)`$.
The spacing margins in (12) exceed the resulting changes and the
stated tolerance. For an effective threshold one can add the tests
$`\|v-p\|_\infty<1/(32m)`$ and replace the strict bounds in step 2
of Section 7 by $`3/4`$ and $`3m/4`$, and double $`M_0`$ throughout
steps 3 and 4 to cover the approximate rule. All are eventually
valid by the same arguments. This reduction needs only bisection
and certified arithmetic to evaluate a constant-size list for
each fixed $`m`$.

## 10. Two vertices on the root side, all opposite sizes

**Theorem 3.** For $`m=2`$ and any $`n\ge1`$ there is a unique maximizing
rooted graph up to part-preserving isomorphism. Use a single shared
column and degrees $`d_0=(n+1+s)/2,\ d_1=(n+1-s)/2`$. For $`n=1,2`$
take $`s=n-1`$. Otherwise maximize the function
```math
 D(\theta)=N\cos\theta-(\cos\theta+\sin\theta)
                       (1+\sqrt\nu-1/\sqrt\nu),\qquad
 \nu=(n+1)/2+\csc(2\theta),\qquad s=2\cot(2\theta)
```
on the closed interval corresponding to $`0\le s\le n-1`$ in
$`0<\theta\le\pi/4`$. Round the maximizing real $`s`$ both ways to
the progression $`n-1,n-3,\ldots\ge0`$, discarding out-of-range
choices. Use the choice with larger $`D`$. This calculation can use
only real algebraic operations by parameterizing with $`\tan\theta`$.
It gives $`\max C=D/\sqrt2`$ for a prescribed root side.

**Reduction to trees.** The cases through $`n=2`$ are immediate by
enumeration, also checked below. Suppose $`n\ge3`$. Let $`h\ge1`$
columns be shared and $`b=n-d_0`$ private to the second row. At an
optimum $`d_0\ge b+h`$ since otherwise the second row has a larger
entry and switching roots improves the score, allowing a relabelling
if needed. Indeed the second entry $`t`$ at root normalization satisfies
```math
 1/t-t=(d_0-b)/h-1,\qquad
 \lambda^2=d_0+ht,\qquad
 D=(N-1-\lambda-t-bt/\lambda)/\sqrt{1+t^2}.
```
For a tree ($`h=1`$) with $`d_0\ge d_1`$, put $`t=\tan\theta`$.
The eigenvalue formula for this two by two matrix gives
$`\lambda^2=\nu`$, and summing the two eigenvector equations gives
$`d_0+d_1 t=(\nu-1)(1+t)`$. This proves the displayed objective.
Throughout the continuous interval $`\nu\le n+1`$, and
$`2(1+\sqrt{n+1}-1/\sqrt{n+1})\le n+2`$, by equality at $`n=3`$
and comparison of derivatives thereafter. Equality in the bound
on the subtracted term after division by $`\cos\theta`$ would
also require $`\theta=\pi/4`$ and $`\nu=n+1`$ simultaneously, which
is impossible. Hence all these tree scores are positive.

If an optimizer had $`h>1`$, make one shared column private to the
root. This keeps $`d_0,b`$ fixed and strictly decreases $`t\le1`$ and
$`\lambda`$. The numerator in the formula with $`t`$ strictly increases,
since $`bt\le b<d_0\le\lambda^2`$ throughout and the numerator is
strictly decreasing in each of $`t,\lambda`$. The denominator decreases
and the old score was positive, a contradiction.

**Concavity.** Write $`P=\cos\theta+\sin\theta`$,
$`f(\nu)=1+\sqrt\nu-1/\sqrt\nu`$, $`z=\csc(2\theta)`$ and
$`w=\cot(2\theta)`$. Then $`\nu'=-2zw`$, $`\nu''=4z+8zw^2`$,
$`0\le P'/P\le w`$, and
$`f_{\nu\nu}/f_\nu=-(\nu+3)/(2\nu(\nu+1))\ge-1/\nu`$
since $`\nu\ge1`$. Therefore, using $`\nu\ge z`$ and $`f_\nu>0`$,
```math
 \frac{(f(\nu))''+2(P'/P)(f(\nu))'}{f_\nu}
 \ \ge\ 4z+8zw^2-4zw^2-4zw^2=4z>0 .
```
It follows that $`D''<-D<0`$. The real maximum is unique and the
discrete maximum is among the indicated roundings.

**No discrete tie.** Section 11 certifies uniqueness through $`n=32`$.
For $`n\ge33`$ suppose adjacent admissible gaps $`s,s+2`$ tie.
Write $`l=s+2\ge2`$. Then
```math
 (s^2+4)(l^2+4)=(s^2+2s+4)^2+16
```
is not a square, by direct inspection for $`s=0,1`$ and comparison
with the next square for $`s\ge2`$. Also $`l^2+4`$ is not a square.
Thus in a common normal extension there is an automorphism negating
$`\sqrt{l^2+4}`$ while fixing $`\sqrt{s^2+4}`$. Indeed the field generated
by the second radical excludes the first by the nonsquare product
test, and the quadratic automorphism extends to the normal closure.

At gap $`s`$ the top squared eigenvalue
$`\nu=(n+1+\sqrt{s^2+4})/2`$ stays fixed, so the squared score maps
to itself or a larger number. This follows as in Section 6.3 using
the root-normalized eigenvector, since only the sign of $`\sqrt\nu`$
can change and $`\sqrt\nu-1/\sqrt\nu>0`$. At gap $`l`$ the top squared
eigenvalue changes to the other one, $`\nu'_{\rm low}`$. Write
$`c=\cos\theta,\ t_*=\sin\theta`$ at gap $`l`$. The unit vector of
this other eigenvalue is $`(-t_*,c)`$ up to sign, so the transformed
squared score is bounded by
```math
 \bigl(Nt_*+(1+\sqrt{n+1})(c-t_*)\bigr)^2 .
```
Here $`1/2\le\nu'_{\rm low}\le n+1`$ since $`l\le n-1`$, and either
sign in front of $`\sqrt{\nu'_{\rm low}}-1/\sqrt{\nu'_{\rm low}}`$
is allowed. This bound is strictly below the original squared score.
Indeed
```math
 \frac{c-t_*}{c+t_*}=\frac{l}{\sqrt{l^2+4}+2}
 \ge\frac1{1+\sqrt2},\qquad
 N>(2+\sqrt2)(1+\sqrt{n+1})
```
for $`n\ge33`$, so
$`N(c-t_*)>(1+\sqrt{n+1})((c-t_*)+(c+t_*))`$.
The original score is at least $`Nc-(1+\sqrt{n+1})(c+t_*)`$.
Equality of the two squared scores cannot be preserved under the
automorphism, which proves uniqueness.

## 11. Certified computations

**Proposition 4.** For $`2\le m\le6`$ and respectively
$`1\le n\le32,12,6,4,3`$ there is a unique maximizing rooted graph
up to part-preserving isomorphism. The graph at each pair is specified
by the column masks in [small.txt](checks/small.txt). In particular, the
balanced tree $`H`$ of [the earlier result](../two-mode-centralization/proof.md) wins at
$`(2,4),\ldots,(2,8),(3,5),(3,6),(4,6)`$. These are precisely its
wins for $`m\ge2,\ n\ge m+2`$ by Theorem 1 and Proposition 6 of the
earlier result. The uniqueness here concerns the designated root
side and the Euclidean, all-vertex score only.

**Verification.** Run `bash verify.sh` from this directory. Python's
standard library suffices for this part. The checks in [exhaustive.py](checks/exhaustive.py) enumerate all
multisets of $`n`$ masks from $`1,\ldots,2^m-1`$. Mask bit $`i`$ indicates
incidence with row $`i`$, with bit 0 for the root. This enumerates
labelled rows and unordered columns, which suffice by column symmetry.
The code checks the binomial count, forms $`J`$ by bit intersections,
and filters by connectivity of its support. Every column is nonempty,
so this connectivity is equivalent to connectivity of the original
graph. [small.txt](checks/small.txt) lists $`m,n`$, the count after filtering,
the lexicographically least winning sorted mask tuple under all
permutations of the nonroot rows, and outward decimal bounds for $`D`$.
There are 57 pairs and 146805 connected multisets in total.

To enclose $`t`$ take $`P=J^h`$ by repeated squaring with $`h\ge m-1`$.
All entries are positive, since a walk of length at most $`m-1`$
can be padded using the positive diagonal. For each $`i`$,
```math
 \min_j P_{ij}/P_{0j}\le t_i=\frac{(Pt)_i}{(Pt)_0}
                         \le\max_j P_{ij}/P_{0j}.
```
This is a weighted mean with positive weights. Evaluate
$`\mu=(Jt)_0`$ and (2) by inclusion intervals. Discard only when
a score upper endpoint is strictly below some attained lower bound.
Refine survivors by doubling $`h`$ until every remaining multiset is
in the same orbit, checked by explicit permutations. Failure to
separate distinct orbits raises an error. Thus no equality of
approximate scores is used to infer isomorphism.

The arithmetic in [candidates.py](checks/candidates.py) uses integer endpoints
with a common power-of-two denominator. Multiplication takes the
extrema of all endpoint products. Division is by positive intervals
with endpoint selected according to numerator sign. Lower bounds
round down, upper bounds up. Square roots use integer square root
and an exact square test. The exhaustive check uses 192 fractional
bits. The certificates can be regenerated without reading the output
files and are checked by byte comparison.

**Other reproducible checks.** [examples.py](checks/examples.py) runs the
one-variable rule in Section 9 for five inputs, with output in
[examples.txt](checks/examples.txt). Bisection brackets $`k`$ via its cubic.
At any trial for $`v_1`$ a certified nonpositive intermediate iterate
places the trial below the root of (22), by the nested positivity
rays in Section 9. Otherwise use the sign of the last iterate.
An inconclusive interval never discards part of the bracket.
The midpoint rounding centers are checked within $`1/16`$. To score
a tuple the implementation requires $`s_i\ge3`$ and $`d_i\ge2`$.
For $`0\le\delta\le1`$ the ratios in Section 3, evaluated backwards,
lie in $`(0,1)`$ and are decreasing in $`\delta`$ by induction. Thus
$`\delta-r_1(\delta)`$ has a unique zero there, with a positive
eigenvector. At dyadic test points the ratios are computed as exact
rational numbers for the sign, and the final bracket is used to
enclose (2). An overlapping comparison reports failure. These five
runs prove the winner **within each generated list**. No numerical
threshold from Section 7 has been established for those inputs.

[crosscheck.py](checks/crosscheck.py) checks intersection of the path score
enclosures with independent matrix-power enclosures on ten trees.
It also checks (20) with constant 1 for three particular finite
paths with root leaves, using the actual path length. These tests
are auxiliary. Theorems 1 and 2 do not rely on computation.

