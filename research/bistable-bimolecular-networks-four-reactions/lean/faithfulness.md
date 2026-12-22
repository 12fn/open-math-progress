# What the kernel checks

Run from the task root with the installed Lean 4.33.1 and Mathlib.

```bash
(cd lean && FC=~/lean/formal-conjectures systemd-run --user --scope -q -p MemoryMax=6G bash run.sh)
```

The script takes the toolchain identifier and existing package libraries
from FC. It runs Lean directly in this directory, without building in FC.
The files are independent. Printed axiom dependencies are transitive.
The proof of the finite table uses `decide +kernel`.

## Correspondence

The source is [Banaji, Boros and Hofbauer, §§2.1–2.2 and Table 1](https://arxiv.org/pdf/2406.13451).
The section numbers below refer to [our proof](../proof.md).

### Algebra.lean

* In §1, `eliminant` treats the values of $U,V,U',V'$ at the
  zero as pairs of reals. It verifies the determinant identity by the
  product rule expansion. `P` and `slope` are the cubic and its derivative
  with sign convention $A-Br+Cr^2-Dr^3$. `badRoots` applies
  also to degree at most two. `columnBound` and `oppositeSigns`
  use the four columns $(a,c),(b,d),(-p,g),(f,-q)$ including the positive
  rates. The hypotheses xa and yd are exactly the implications about
  one mixed-source arrow after padding to total two.
* In §2, `axisTest` uses $k=h_0/u+h_2p>0$, $l=\ell(p)$ after all
  four arrows have been forced. It proves the line condition or the
  strict saddle determinant inequality.
* In §3.1, `SmallPaths` encodes only consequences of relative asymptotic
  stability at zero. For any small upper bound on $x$ and any upper
  bound on the starting slope, choose an interior start in the basin
  and in the stability neighborhood with these bounds. Use $r=y/x$,
  $W=mx+y$, $N(r)=Q_2(1,r)-r Q_1(1,r)$ and extend the functions
  constantly for negative time. Derivatives are required only for
  positive times. `InteriorPath` needs just one path converging in
  $W$ from an initial value below the interior equilibrium value. The
  paper proves why these properties hold and computes the derivatives.
  `barrier` proves the first-hit argument. `wedge` proves existence of a
  strictly negative value of $H$ at a smaller positive slope.
  `singularRestriction` combines these path arguments with the two
  equilibrium equations and the weak determinant inequality for
  $(\dot x,\dot W)$ in $(x,r)$. Here Q and Q' are $`Q_1(1,r_*)`$
  and its slope derivative, and $H(t)=A+Bt+Ct^2$. The conclusion is
  $`A<0<B`$ and $`C<0`$. The path predicates are weaker than full stability,
  so this implication is sufficient in the necessity direction.
* In §3.2, `singleSource` expands the determinant for an arbitrary
  linear matrix with entries $a,b,c,d$ and the two logarithmic partials
  of a quadratic monomial. `weightDet` checks (1).
  `invertibleRestriction` uses $l=\lambda$ and the two contributions
  $u,v$ to $T$ and $s,t$ to $S$. The indices $i,j$ are treated as reals,
  which suffices for the ordered integer exponents. The derivative
  identities follow by the power rule. The gain premise follows by
  inspecting products of weight greater than the source with weights
  $(1,2)$ and total count at most two. The weak determinant inequality
  yields $u>0$, $s=0$, $t>0$.

### Tables.lean

`Complex` represents $0,X,Y,2X,X+Y,2Y$ by O, X, Y, A, M, B.
`diff` is a column of BBH's stoichiometric matrix. `pool` lists each
choice of non-self products on the four remaining ordered source tuples
$(A,Y,M,B),(X,Y,A,M),(X,Y,A,B),(X,Y,M,B)$. The species are oriented as in
§3. The order of the four fields is row arrow, arrow from $Y$, increasing
arrow, last arrow. These are also the columns in the witness file.

In `eligible` the signed integer components of the $Y$ arrow are
$(b,d)$, without the rate. Thus its weight functional on $(u,v)$ is
$bv-du$. For singular $L$ this is a positive multiple of $mu+v$ in §3.1.
For invertible $L$ it cancels the $Y$ arrow and the determinant uses the
actual signed columns, with positive rates removed. The only viable $Y$
arrow is $Y\to2X$, which gives $u+2v$. `ray` checks common source,
zero cross product and positive dot product. `same` compares slots since
the ordering is fixed. `verify` uses integer rates, sums the vector
coefficients and their monomial derivatives at $(1,1)$, and checks the
linearization at zero or the linear part of the $x+3y$ test plus
$2X\to0$. The Lyapunov estimate itself is proved in §4.

`tables` checks the list lengths, exactly one orange match per
survivor, presence of every representative, and all witness tests.
It lists the witnesses independently of the Python files.

## Scope

There is no single Lean theorem stating BBH's question in terms of a
flow on the quadrant. The translation from the differential equations
to the hypotheses above, including the input and output changes, isolation,
linear stability criteria, the production restrictions and reaction counts,
and the passage from open rays to dynamic equivalence is in the paper
proof. The kernel checks specific implications and the reduced finite
list. The separate Python checker covers the unfiltered universe.
