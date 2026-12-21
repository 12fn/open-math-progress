# Independent saturation over the rationals

Run from the project root with Python 3, standard library only.

```bash
systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 python3 -B checks/saturate.py
```

[The program](saturate.py) recomputes and checks [the certificate](saturation.json). To regenerate it append `--generate`. All dimensions are over $\mathbb Q$ and unchanged by extension to $\mathbb C$. The computation uses the original Cartesian forces for centers $(p_i,0)$, including collinear examples in the theorem's range. It uses no count from the product of curves.

| $p$ | $m$ | $y=0$ length | $L=0$ length | Total |
|---|---|---:|---:|---:|
| 1 | 2 | 6 | 0 | 6 |
| 1, 2 | 2, 3 | 20 | 18 | 38 |
| 1, 2, 4 | 2, 3, 5 | 56 | 108 | 164 |
| 0, 1 | 2, 3 | 20 | 0 | 20 |
| 0, 1, 4 | 2, 3, 5 | 56 | 72 | 128 |
| 0, 1, 4 | 2, 1, 2 | 56 | 60 | 116 |

## Why the computation certifies saturated lengths

Work in the distance algebra $S$ given by $r_i^2=(x-p_i)^2+y^2$ with $\prod_i r_i$ inverted. This implements saturation because the quotient after imposing the forces will be finite. Put
$$
 h_i=m_i/r_i^3,\quad L=1-\sum_i h_i,\quad K=\sum_i p_i h_i,
 \quad f=xL+K.
$$
The forces are $f$ and $yL$. In $C=S/(f)$, multiplication by $y$ is injective. In fact $y$ is regular in $S$ by monic freeness before localization. Modulo $y$, $S$ splits into $2^n$ copies of $\mathbb Q[x,1/\prod(x-p_i)]$ using $r_i=\epsilon_i(x-p_i)$ for independent signs (the two factors are comaximal after inversion). On each, $f=x-\sum_i \epsilon_i m_i/(x-p_i)^2$ is nonzero. Thus $yu=fv$ in $S$ implies $v=yv'$ by reduction modulo $y$, then $u=fv'$ by cancellation. This proves the injectivity in $C$. Consequently
$$
 0\longrightarrow C/(L)\xrightarrow{\ \cdot y\ } C/(yL)
  \longrightarrow C/(y)\longrightarrow 0
$$
is exact. Its length sum works even at overlap points. Indeed the last example has overlap at $x=2$. The certificate reports the degrees of the gcd of the cleared $f$ and $L$ in sign order, solely as a diagnostic.

* On $y=0$ the program clears $f$ by $\prod(x-p_i)^2$ on each sign choice, checks nonvanishing at every $p_i$, and adds the resulting degrees.
* On $L=0$ impose also $K=0$, with every $h_i$ invertible. For one noncentral site this is inconsistent. With two sites the $h_i$ are uniquely determined, and a zero among them excludes the solution. Otherwise adjoining the two $r_i$ by $r_i^3=m_i/h_i$ has rank nine. Subtract the first two squared distances to recover $x$ uniquely, then adjoin $y$ by its monic quadratic, giving rank two even at a double root.

## The three-site determinant

Here $p_2-p_1=1$. Parametrize the two linear constraints by
$$
 h_3=t,\qquad h_1=p_2+(p_3-p_2)t,\qquad
 h_2=-p_1+(p_1-p_3)t.
$$
Over $A=\mathbb Q[t,1/H]$ with $H=\prod h_i$ set $e_i=h_i r_i^2$. The cubics $e_i^3=m_i^2h_i$ replace the distance cubes exactly, since $r_i=m_i/e_i$. These three monic equations give a free algebra of rank 27 over $A$ with basis $\prod_i e_i^{j_i}$, $0\le j_i\le2$.

The values $r_i^2-p_i^2$ must be affine linear in $p_i$, with slope $-2x$ and intercept $x^2+y^2$. The first two give $x$ and the intercept. The only consistency condition is
$$
 B=\sum_i c_i\Big(\prod_{k\ne i}h_k\Big)e_i-H\sum_i c_i p_i^2=0,\qquad
 c=(p_3-p_2,p_1-p_3,p_2-p_1).
$$
This is the linear dependence multiplied by the unit $H$. Adjoining $y$ again contributes a factor of two. Before adjoining it the desired algebra is the cokernel of multiplication by $B$.

The matrix has integral polynomial entries of degree at most three. The determinant has degree at most 81, so its 82 evaluations at $0,\ldots,81$ determine it exactly, even using values with $H=0$ since the matrix itself has polynomial entries. The program uses pivoted fraction-free elimination (the Bareiss identity for minors, testing every exact division), interpolates in the falling factorial basis and cross-checks three more inputs. Coefficients in the certificate are in increasing order.

The determinant is nonzero in every test. By Smith normal form over $\mathbb Q[t]$, the cokernel before localization is a sum of cyclic quotients with product of invariant factors equal to the determinant up to a scalar. Localization removes exactly the factors supported at roots of $H$. Thus strip **all** copies of each distinct linear factor there. The remaining degree gives the dimension over $\mathbb Q$ before adjoining $y$. For the three matrices it is $54,36,30$ respectively. This certifies multiplicities without a squarefreeness assumption.

## Independent determinant verification

[The norm checker](norm.py) uses no code from the generator. It fixes the input list, checks the lengths and compares the proposed degree-at-most-81 polynomial against 82 evaluations on the disjoint grid $-85,\ldots,-4$. In place of matrix elimination it takes three successive cubic norms, using
$$
 \operatorname{Norm}_{e^3=d}(a+b e+c e^2)=a^3+d b^3+d^2 c^3-3dabc.
$$
This is the determinant of multiplication in basis $1,e,e^2$. The formula can be iterated here since over the algebraic closure at each of the grid values the three cubics have distinct roots. Both iterated norms and the full determinant equal the product over the 27 triples of roots. The checker uses integer arithmetic in the remaining cubic algebras, then checks the pole orders by rational Taylor shifts. It also rejects four deliberate corruptions, changing one determinant coefficient, one removed order, an axis degree or a total length. The gcd diagnostics are recomputed only by the main checker and are unnecessary for the length.
