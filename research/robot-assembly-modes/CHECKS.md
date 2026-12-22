# Independent exact checks

Run `python3 -B verify.py` in this directory. It needs only the Python standard library. A recorded run is in [checks.txt](checks.txt). These checks cover n = 3 to 6. The theorem for every n rests on the [written proof](proof.md).

## Elimination over a prime field

We work over the algebraic closure of the field of order 65537 with the four arrays at the top of [verify.py](verify.py), taking the first n entries. The checker tests primality by trial division. The pins are specified directly in isotropic coordinates. The following verification uses neither the intersection degree computation nor the generic separation argument.

Let $`x=z_1`$ and let $`F_i`$ be (2) in [proof.md](proof.md). Form the path polynomials
```math
H_2(x,y)=F_1(x,y),\qquad
H_{i+1}(x,y)=\mathrm{Res}_z(H_i(x,z),F_i(z,y)),\qquad
R(x)=\mathrm{Res}_z(H_n(x,z),F_n(z,x)).
```
The degrees used for the path resultants are $`m_i=2^{i-1}`$ for $`H_i`$ in the path endpoint, and 2 for the next edge. These are homogeneous resultants, so vanishing leading coefficients at interpolation arguments are allowed. Degree in each of the two retained variables of $`H_i`$ is at most $`m_i`$ by induction, since the resultant is homogeneous of degrees 2 and $`m_i`$ in the respective coefficient lists. Thus $`\deg R\le 2m_n+2m_n=2^{n+1}`$. This is just an interpolation bound. No boundary correction goes into the calculation of $`R`$.

The code evaluates at consecutive field elements, then uses exact Newton interpolation at one more point than each degree bound. Every bound is below the characteristic. In `res`, for a degree-m list h and quadratic $`az^2+bz+c`$ with $`a\ne0`$, Horner reduction gives $`u+vz`$ modulo the quadratic. The resultant equals
```math
a^m(u^2-buv/a+cv^2/a)
```
by multiplication at the two roots, with multiplicities. At $`a=0`$ it is $`h_m\sum_{i=0}^m h_i c^i(-b)^{m-i}`$, by the extra root at infinity or by specialization of the homogeneous formula. This also handles $`a=b=0`$. Every edge as a polynomial of one variable is recovered from evaluations at $`0,1,-1`$.

**Why the checks give exact counts.** Every torus solution gives a nonzero root of $`R`$ by the defining resultant property. The checker finds exact order two at zero, then checks that $`h=R/x^2`$ has nonzero constant term and is squarefree. It also checks that at every root of h, the constant and top coefficient of **every** path polynomial in its endpoint are nonzero, by polynomial gcds in x.

For precision, fix a root $`\alpha`$ of h over the algebraic closure k. Work over the discrete valuation ring $`D=k[x]_{(x-\alpha)}`$. The path algebra ending at site i is finite free of rank $`m_i`$ over D, with each coordinate a unit, and the characteristic polynomial of multiplication by the last coordinate equals $`H_i`$ divided by its leading coefficient. At site 2 this follows by making the quadratic monic. For the induction, the product formula for the next resultant gives, up to a unit of D,
```math
H_{i+1}(x,y)=\text{unit}\cdot\mathrm{Norm}(F_i(z_i,y)).
```
Indeed the multiplication operator for $`z_i`$ triangularizes over an algebraic closure of the fraction field, with diagonal the roots of the monic path polynomial including multiplicities. Norm means determinant of multiplication. Thus the next quadratic has unit leading and constant coefficients in the path algebra, since the two coefficient norms are units by the gcd checks. Adjoining its root doubles the rank, keeps the root a unit and gives the claimed characteristic polynomial. For the last assertion, the new multiplication operator has a quadratic companion matrix over the previous algebra. After the same triangularization its characteristic polynomial is the product of the monic quadratics at those diagonal entries.

Finally $`R`$ is a unit times the norm of $`F_n(z_n,x)`$ on that free path algebra. The quotient by this last equation has length equal to the order of $`R`$ at $`\alpha`$, by Smith normal form over D. The order is one. Thus there is exactly one simple solution there. This argument also covers potentially ramified intermediate branches.

For $`A=a_1-a_2,B=b_1-b_2`$, the final test forms
```math
\mathrm{Res}_x\big(h(x), Bx^2+(AB+r_1-S)x+A r_1\big).
```
Its degree in S is bounded by $`\deg h`$. Up to a nonzero constant it is the product of $`S-s`$ over all configurations. The checker verifies exact degree and squarefreeness. No factorization over extension fields or randomness is needed.

| n | degree of R | torus length | degree in S | distinct values |
|---|---:|---:|---:|---:|
| 3 | 14 | 12 | 12 | 12 |
| 4 | 30 | 28 | 28 | 28 |
| 5 | 62 | 60 | 60 | 60 |
| 6 | 126 | 124 | 124 | 124 |

## Catalogue comparison

The [Capco–Gallet–Grasegger–Koutschan–Lubbes–Schicho catalogue](https://zenodo.org/records/1245517), based on [their Laman-number algorithm](https://doi.org/10.1137/17M1118312), independently implies these four generic counts in characteristic zero. The paired entries stand at the following one-based list positions in the published ZIP files. The checksums matched the published metadata. The checker needs no archive, and none is included here. For n = 7 to 12, Grasegger's 2026 collection does the same, see [PRIOR_WORK.md](PRIOR_WORK.md).

| n | position for 2n vertices | adjacency integer | catalogue number | base | quotient |
|---|---:|---:|---:|---:|---:|
| 3 | 4 | 7916 | 24 | 2 | 12 |
| 4 | 380 | 110888095 | 112 | 4 | 28 |
| 5 | 100585 | 22163190449391 | 480 | 8 | 60 |
| 6 | 10055787 | 46263522983743130878 | 1984 | 16 | 124 |

The SHA-256 checksums of the archives are in [PRIOR_WORK.md](PRIOR_WORK.md#checksums). For n = 6 two graphs in the list have the needed form. This table and `verify.py` use one of them. PRIOR_WORK.md lists the other, at position 43595363. Both have the numbers 1984 and 16.

The entries are comma-separated in matching LamanGraphs and Realizations lists. As in [Description.txt](https://zenodo.org/records/1245517/files/Description.txt?download=1), the strict upper triangle in row order gives bits from most to least significant, with leading zeros allowed. The checker decodes the integers, removes the listed spokes and moving cycle, then explicitly deletes degree-two vertices from the remaining graph down to one edge. It checks the graph identities and arithmetic using the four transcribed entries. It does not recompute the original catalogue.

An ordered nonisotropic edge fixes a reference frame modulo translations and proper rotations. Each degree-two addition has two placements for generic independent lengths by circle intersection. For generic lengths the two centers are distinct and nonisotropically separated at each step, because each base placement is generic modulo motions. One justification by induction is to normalize the first edge along the x axis and keep its length free. Each succeeding pair of independent squared lengths forces two further algebraically independent coordinates, so all normalized coordinates are generic. The base count is therefore $`2^{n-2}`$. The fixed-base extension count is constant on generic positions and generic remaining lengths, independent of the particular generic normalized base, by invariance under direct motions. Dividing the catalogue number by the base count retains both platform orientations. This uses the catalogue convention of counting reflections separately.
