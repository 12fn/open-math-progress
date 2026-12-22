# A unique shared mass pair for symmetric rectangular pentagons

**Theorem.** In the Newtonian planar problem put mass 1 at `(0,a)`, masses
`u` at `(±1,0)` and masses `v` at `(±1,−b)`, where `b>0`.
Over the entire region `0<u,v<∞` exactly one ordered pair admits both
a convex central configuration with `a>0` and a concave one with
`−b≤a≤0`. Use independent shape parameters in the two configurations.
For this pair the two normalized shapes are also unique in those respective
domains. The masses satisfy

    |u − 2.10330525262437355| < 10^−17
    |v − 5.59376648042346548| < 10^−17.

In particular the concave solution is strictly interior. The shared-pair
condition fixes both masses across shapes. Matching only u while allowing
v to change would give a different question.

## Source and conventions [citation]

M. Alvarez-Ramírez, J. Lino Cornelio and J. M. Cors, [Convex symmetric
rectangular pentagon central configurations](https://doi.org/10.1016/j.cnsns.2024.108250),
Commun. Nonlinear Sci. Numer. Simul. 138 (2024), 108250.
The [UPC manuscript, §4, p. 12](https://upcommons.upc.edu/server/api/core/bitstreams/63d448ce-2d38-4646-ac49-d759727c1488/content#page=12)
asks the following unnumbered question (subscripts transcribed).

> Are there positive masses m₂ and m₄ for which both concave and convex central configurations exist?

Page 13 and Figs. 7–8 give a numerical intersection, discussed further
in §5 on p. 15. The authors' numerical result provided the starting point.
Use their Eq. (1), pp. 1–2, their hull definition on p. 2, Fig. 1 on p. 3,
Eq. (2) on p. 4 and the normalizations on pp. 5–6. We recover the needed
geometric restrictions directly. No assumption on the number, smoothness
or shape of the branches in the plots is used.

## 1. Original equations [hand proof]

In order 1 through 5 take the apex, upper right, upper left, lower right,
lower left. Write `q_i` for positions, `m_i` for masses, `c=Σm_i q_i/Σm_i`,
`R_ij=|q_i−q_j|^(−3)` and `∧` for the two-dimensional determinant.
The acceleration and centrality equations are

    A_i = Σ_{j≠i} m_j R_ij (q_j−q_i),       A_i = −λ(q_i−c),   λ>0.

Write Δ_ijk = (q_i−q_j) ∧ (q_i−q_k). Direct expansion gives

    f_ij = Σ_{k≠i,j} m_k (R_ik−R_jk) Δ_ijk
         = −(q_i−q_j) ∧ (A_i−A_j).

Indeed the mutual terms are parallel to the displacement. In each other
term we can replace q_k−q_j by q_k−q_i inside the wedge. Thus centrality
implies all ten pair equations. Even without paired masses, f_23 and f_45
reduce respectively to `2b(R_24−R_25)(m_4−m_5)` and
`−2b(R_24−R_25)(m_2−m_3)`. The factors are nonzero for b>0. This also
gives Proposition 1 of the source. Set `u=m_2=m_3`, `v=m_4=m_5`.
Scaling all masses sets m_1=1 while scaling λ by the same factor.

**Sufficiency including the apex.** For paired masses assume only that
f_24, f_25 and f_12 vanish. Reflection gives f_45=0. The three acceleration
differences on the triangle 2,4,5 are parallel to the corresponding sides.
Since q_2−q_4 and q_4−q_5 are independent and sum to q_2−q_5, their
three proportionality factors coincide. Thus on this triangle
`A_i=−λq_i+w` with the same λ and w. Reflection interchanges 4 and 5,
so w is vertical, and reflection of 2 gives the formula at 3.
At 1, `A_1+λq_1−w` is vertical and f_12 makes it parallel to q_1−q_2,
whose horizontal component is −1. It vanishes. Now `Σm_i A_i=0`
by pair cancellation, hence `w=λc`. Finally `λ=−A_{2,x}>0` since all
other bodies lie weakly to the left of 2 and some strictly so.
This proves **every component of (1)** and hence **every row of (2)**
exactly at any reconstructed zero.

**Transcription check.** In the linked manuscript Eq. (3) on p. 4 has
minus signs on the m_2 terms of f_34 and f_35. Eq. (2) requires plus signs
because Δ_342=Δ_352=Δ_234=2b. These terms must be
`+m_2(R_23−R_24)Δ_234` and `+m_2(R_23−R_25)Δ_234`, respectively.
With paired masses the corrected rows equal −f_25 and −f_24 by reflection.
In particular the literal printed f_35 differs from the original by
`−2u(R_23−R_25)Δ_234<0`, so imposing both versions is impossible.
Eq. (8) uses half the determinants of (2), a common scale irrelevant
to vanishing. We consistently use full determinants.

## 2. Bounded variables and removal of masses [hand proof]

Put `h=b/2`, `x=a+h` (height above the rectangle center). Define

    H = 1/8,                U = (2h)^−3,           W = (4+4h²)^(−3/2),
    P = (1+(x−h)²)^(−3/2), Q = (1+(x+h)²)^(−3/2),
    D = H−W > 0,            E = U−H.

The determinants Δ_123, Δ_124, Δ_125, Δ_234 are respectively
`−2(x−h), −2h, −2x, 4h`. Substituting in (2) gives

    f_24 = −2h(P−Q) + 4hD(v−u),
    f_25 = −2x(P−Q) + 4hE(u+v),
    f_12 = −2 [ u(x−h)(P−H) + v{h(Q−U)+x(Q−W)} ].

For x>h (convex), P>Q so v>u. Consequently any concave partner
with the same masses has x>0 too, since P−Q has the sign of x.
This excludes the centered square and the lower half of the rectangle.
Both shapes have E>0 by f_25, hence h<1. Introduce

    d(x,h) = (P−Q)/(2D) = v−u,
    r(h)   = hE/D = H(h^−2−h)/D,       r(h)/x = (v−u)/(u+v).

In particular `0<r(h)<x`. The inverse is single-valued,

    s = d x/r,       u = (s−d)/2,       v = (s+d)/2.                 (A)

If a=x−h≥√3, then P≤H and Q<U,W since
`1+(a+2h)²>4+4h²`. Thus f_12 cannot vanish. Both shapes therefore
satisfy x<h+√3. From `hE<xD<xH` we have `1<h²(2h+√3)`, impossible
for h≤1/2 because `(1+√3)/4<1`. These bounds require no lower cutoff
on a positive mass and no upper cutoff on mass ratios.

Now `h(Q−U)+x(Q−W) = (x+h)(Q−H)+(x−r)D`.
By (A), u and v are proportional to x−r and x+r, with common positive
factor d/(2r). Thus f_12=0 becomes

    g(x,h) = (x−r)(x−h)(P−H) + (x+r)[(x+h)(Q−H)+(x−r)D] = 0.

Use (x,h) for the convex shape, (y,k) for the concave shape. We seek

    F = (g(x,h), g(y,k), d(x,h)−d(y,k), r(h)y−r(k)x) = 0.        (B)

Every shared pair gives a zero in the closed starting box

    [1/2,3] × [1/2,1] × [0,1] × [1/2,1],

with x>h, y≤k, r(h)<x and r(k)<y. In the reverse direction we
require also h,k<1 and x,y>0, so both r values are positive.
Then the last two rows ensure equality of d and of r/x across the
shapes. Formula (A) yields the same positive masses. It restores f_24
and f_25 exactly, and g restores f_12. Section 1 finishes the converse.
We never divide by r or y for the large-box exclusion, so face limits
such as k=1 or y=0 cause no loss.

The orientation convention puts the convex apex above the top side.
If a pair of configurations starts with the convex apex below the
rectangle, apply `(a,b,u,v) -> (-a-b,b,v,u)` (reflection together with
exchange of the two rows) to **both** configurations. This restores the
convention, and in general it changes the ordered mass pair. The theorem
is stated with the orientation already fixed. The upper-edge concave case y=k is included in
the exclusion. All four rectangle corners are extreme for these placements
(they are endpoints of the vertical support segments), and the apex is
extreme for a>0 and strictly interior for −b<a<0.

Both families reach unbounded masses in the limit `h=1` or `k=1` (where `k` is the half-height of the second shape). These faces belong to the closed box searched in Section 5, so no cutoff on the masses is used.

## 3. Verification arithmetic [hand proof of enclosure, exact computation]

Run `python3 -B proof.py` with the adjoining `intervals.py` and
`original.py`. Only the Python standard library is used. The calculation
is outside Lean. The complete short transcript is in `certificate.txt`.

Each interval endpoint is an arbitrary precision integer divided by
S=10^32. The decimal input uses exact fractions. Addition and subtraction
are exact on this grid. Products take the extreme of the four endpoint
products, divided by S with floor for the lower bound and ceiling for
the upper. Squaring uses zero as minimum when the interval straddles
zero. For positive [l,u] in integer units the reciprocal bounds are
floor(S²/u), ceil(S²/l). For a nonnegative interval the square root bounds
are isqrt(lS), isqrt(uS)+1, using integer floor square roots. The extra
unit is harmless even at a perfect square. Ceilings use negated floor
division of the negative numerator. This proves enclosure by induction
through the displayed expressions, including for negative factors.
The code checks positivity for all reciprocals and nonnegativity for
all roots. There is no machine floating-point step in the certificate.

## 4. Krawczyk certificate [hand proof and exact computation]

Let B_ρ denote the closed max-norm cube of radius ρ about the exact point

    z = (1.57033348793408098560, 0.88011180423551812079,
         0.47538350138205428173, 0.95717653145395052342).

For clarity, the Jacobian calculation in `derivatives` uses the following
differentials for each shape, with (X,B)=(dx,dh) successively (1,0),(0,1).

    P' = −3P(x−h)(X−B)/(1+(x−h)²)
    Q' = −3Q(x+h)(X+B)/(1+(x+h)²)
    D' = 3(H−D)hB/(1+h²)
    r' = [H(−2h^−3−1)B − rD']/D
    d' = [(P'−Q')/2 − dD']/D

Apply the product rule to g written as
`(x−r)(x−h)(P−H)+(x+r)(x+h)(Q−H)+(x²−r²)D`.
The last component of (B) has differential
`y dr(h)+r(h) dy−x dr(k)−r(k) dx`. This yields the interval
Jacobian J on each cube. The exact decimal preconditioner C is

    -7.1464306879185137 -30.0922830761319852  0.4540240654442895 -7.9359842858498435
    -0.1382199320537687  -1.5999844768219527  0.0241401243958998 -0.4219504260789644
     4.3681131018379113  17.7468225443418633 -0.3962651567685792  4.7847636213885534
    -0.6005259922901572  -2.9035493180146907  0.0544783344502548 -0.6578068961628343

The program chooses C by rational elimination on the midpoint of J at z
and rounding to 16 decimal places. Only the following bounds matter.
The maximum component magnitude of C F(z) is below 4.54·10^−21.
For each interval entry take the larger absolute endpoint, sum by row
and take the maximum row sum to bound the matrix infinity norm.

| ρ | bound on ‖I−CJ‖∞ | bound on radius about z of Krawczyk image |
|---|---|---|
| 10^−20 | 1.0518·10^−15 | 4.5385·10^−21 |
| 10^−4 | 0.312733 | 3.1274·10^−5 |

The image `z − C F(z) + (I−CJ)(B_ρ−z)` is strictly inside each
corresponding cube by the offset plus ρ times the norm bound. The radii
in the table come from the unrounded numbers in `certificate.txt`, not from
the rounded norm bounds beside them.
The map T(w)=w−C F(w) sends the cube into this image by integrating
the derivative along the segment from z. The same norm bound makes T
a contraction between any two points of the cube. Iteration converges
by a geometric-series bound on successive differences, and continuity
gives a fixed point, unique by contraction. Since ‖I−C F'(z)‖∞<1,
C F'(z) has trivial kernel, so the square matrix C is invertible.
The fixed point is therefore a zero of F. The cubes are nested, giving
one and the same zero, isolated throughout the larger cube.

On the smaller cube the program checks x>h, 0<y<k, h,k<1,
0<r(h)<x and 0<r(k)<y. Applying (A) independently on each shape
gives the stated bounds for u and v. Enclosures in the paper's coordinates
are obtained by x−h and 2h, or y−k and 2k.

| shape | a | b |
|---|---|---|
| convex | [0.69022168369856286479, 0.69022168369856286483] | [1.76022360847103624156, 1.76022360847103624160] |
| concave | [−0.48179303007189624171, −0.48179303007189624167] | [1.91435306290790104682, 1.91435306290790104686] |

**Direct check from the coordinates.** In `original.py` a separate loop
computes all ten distances, the center of mass, the Newtonian sums
and λ=−A_{2,x} for each enclosure. It tests both components at every
point and separately sums all three terms of each f_ij from determinants
for all ten i<j. All 40 residual intervals contain zero and are contained
in (−10^−16,10^−16). The λ intervals lie in (1.67481,1.67482) and
(1.78421,1.78422) respectively. It also checks strict nonvanishing for
the two misprinted rows discussed above. Interval overlap alone could
not show simultaneous equality. Sections 1–2 and the fixed point prove it.

## 5. Exhaustion of the entire region [exact computation and hand proof]

The `exhaust` routine starts from the single four-dimensional box in
§2. For each closed box it applies these tests in order, stopping at
the first success. Functions of intervals below mean the outward
extensions of §2 computed by `data` and `values`.

| reason to stop | leaf count |
|---|---:|
| sup x < inf h or inf y > sup k | 1,378 |
| either shape has inf r ≥ sup height above center, or g excludes zero | 65,392 |
| the two d intervals are disjoint | 23,315 |
| the interval r(h)y−r(k)x excludes zero | 17,026 |
| entire box contained in B of radius 10^−4 | 79 |
| total | 107,190 |

Otherwise split the longest side (first in coordinate order for ties)
at the floor of its midpoint in grid units and visit both closed children.
The cache in `screen` keys on all four integer endpoints of a single
shape. It only reuses identical calculations. If an unresolved box
reaches depth 120 or cannot split, the program fails. Neither occurred.
The first four tests remove only boxes incompatible with a necessary
condition in §2. Every subdivision covers its parent including the cut,
so every possible shared pair gives a point in one of the 79 last-type
boxes. All lie in **one** contraction cube, which contains exactly one
zero. This proves the theorem, including uniqueness over unbounded
positive masses without extrapolating from a finite mass range.

## 6. Independent stress tests [numerical evidence only]

Run `python3 -B stress.py`. This uses 60-digit decimal arithmetic,
unordered pairs for the accelerations and no proof code. Starting with the
six numbers on p. 13, it Newton-iterates the apex vertical and both lower
right acceleration residuals for each shape with λ from the upper right.
The Jacobian is by symmetric differences. The maximum over all 20
components drops from about 7.55·10^−8 to 7·10^−59 in this run.
The program brute-forces the 64 sign choices of perturbations of size
10^−9 in the six variables. The smallest maximum residual exceeds 10^−9.
It checks the centered square with equal and unequal row masses, reflecting
and swapping rows together and separately, an apex on the edge and a thin
rectangle. These controls test label and sign conventions. None of these
numerical results is used to exclude any box.
