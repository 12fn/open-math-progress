# Two sharp determinant packings of complex planes

## The result

For \(r=2,3\), put \(m=r+2,\ D=\binom m2=4r-2,\ N=4r,\ s=\sqrt3\).
For \(N\) complex two-planes in \(\mathbb C^m\) choose orthonormal
basis matrices \(A_i\) and write
\[
 \mu=\max_{i<j}|\det(A_i^*A_j)|.
\]
Then
\[
 \boxed{\displaystyle\min\mu={1\over r(1+s)-1}.}
\]
In both cases **every pair** in the construction has this same determinant
modulus. Consequently the maximum minimum Fubini–Study angle is
\(\arccos(1/(r(1+s)-1))\). The first construction is in radicals. The
second uses an integer certificate for a zero of a real quadratic system.

The unrestricted line result and the four-line construction behind it
are prior work of [Bukh and Cox, Theorems 2(b), 3(b) and Lemma 16](https://arxiv.org/pdf/1803.02949).
See also [the Delsarte proof](https://arxiv.org/abs/1902.00926).
The issue here is simultaneous realization by simple bivectors.

## From planes to lines and back

Write \(ij=e_i\wedge e_j\) for \(i<j\) and make these vectors an
orthonormal basis. The inner product is conjugate linear in its first
argument. Expanding the two-by-two determinant gives
\[
 \langle a\wedge b,c\wedge d\rangle
 =\langle a,c\rangle\langle b,d\rangle-\langle a,d\rangle\langle b,c\rangle.
\]
Thus each plane gives a unit vector up to phase. Conversely any nonzero
\(z=a\wedge b\) represents a plane, and orthonormalizing the two columns
gives \(z/\|z\|\) up to phase, by the change-of-basis determinant.
For \(z_{12}\ne0\) the only simplicity tests needed are
\[
 z_{12}z_{uv}-z_{1u}z_{2v}+z_{1v}z_{2u}=0\qquad(3\le u<v\le m).
\qquad\text{(1)}
\]
Indeed take \(a=(1,0,(-z_{2u}/z_{12})_{u\ge3})\),
\(b=(0,z_{12},(z_{1u})_{u\ge3})\) and expand. These formulas also
specify the planes from the certificates.

## Why no smaller coherence is possible

Here is a proof of the required Bukh–Cox inequality for nullity at
least two. This includes the possibility of a nonspanning packing.
Let \(G\) be the Gram matrix of any \(N\) unit vectors in
\(\mathbb C^{N-2}\). Choose an orthonormal pair in its kernel, with
orthogonal projection \(P\) onto their span. Write \(P_{ij}=y_i^*y_j\)
where \(y_i\in\mathbb C^2\) are the columns of the matrix with those
two adjoint rows. Thus \(\sum y_i y_i^*=I_2\). Set \(y_i=r_i u_i\)
with \(r_i\ge0\) and \(u_i\) unit (arbitrary if \(r_i=0\)), and
\(t_{ij}=|u_i^*u_j|\), \(L=\sum r_i\). We have
\[
 L^2\le 2N,\qquad
 \sum_{ij}r_ir_j t_{ij}^2\le
 \sum_{ij}\tfrac12(r_i^2+r_j^2)t_{ij}^2=N,\qquad
 \sum_{ij}r_ir_j t_{ij}^4\ge L^2/3 .
\]
The first is Cauchy–Schwarz using \(\sum r_i^2=2\), the second uses
the displayed identity operator. In detail, for each \(j\) we have \(\sum_i r_i^2 t_{ij}^2=u_j^* I_2 u_j=1\). For the third, the positive operator
\(\sum_i r_i (u_i\otimes u_i)(u_i\otimes u_i)^*\) on the
three-dimensional symmetric square has trace \(L\) and trace of its
square equal to the left side. Apply Cauchy–Schwarz to its eigenvalues.

Put \(b=1/s,\ c=1/(2b(1+b)^2),\ A=c b^2(1+2b),\ B=1+c-A\).
For \(0\le t\le1\),
\[
 A+Bt^2-ct^4-t=c(1-t)(t-b)^2(t+1+2b)\ge0.
\]
Since \(A>c/3\) and \(B>0\) (use \(b^2=1/3,\ b<1\)),
\[
 \sum_{ij}|P_{ij}|\le (A-c/3)L^2+BN
 \le N(2A-2c/3+B)=N(1+s)/2.
\]
For the last identity one may average the majorant at \(1,b\)
with weights \(1/4,3/4\). The second and fourth moments there are
\(1/2,1/3\) and equality holds at both points.
Now \(GP=0\), the diagonal of \(G\) is one and the diagonal of \(P\)
is nonnegative with sum two. Taking the trace gives \(0=2+\sum_{i\ne j}G_{ij}P_{ji}\), whence
\[
 2\le\max_{i\ne j}|G_{ij}|\big(\sum_{ij}|P_{ij}|-2\big).
\]
Substitute \(N=4r\). This proves the lower bound, including for all
plane packings by the exterior inner product formula.

## Eight in dimension four

Let \(u=\sqrt{2+2s}\) and take positive square roots
\[
 a^2=1+s,\quad b^2=s-1,\quad p^2=1+s+u,\quad q^2=1+s-u.
\]
Here \((1+s)^2-u^2=2\), so \(pq=ab=\sqrt2\).
In coordinate order \(12,13,14,23,24,34\) use the following four
rows with both signs \(\epsilon=\pm1\) in each row.
\[
\begin{pmatrix}
 a&\epsilon p&0&0&\epsilon q&b\\
 a&\epsilon q&0&0&-\epsilon p&-b\\
 b&0&\epsilon p&-i\epsilon q&0&ia\\
 b&0&\epsilon q&i\epsilon p&0&-ia
\end{pmatrix}
\]
The equation \(z_{12}z_{34}=z_{13}z_{24}-z_{14}z_{23}\) follows
in order from the products \(pq,-pq,ipq,-ipq\).
The centres (first and last coordinates) have squared norm \(2s\).
Different centres have inner product of modulus two, either
\(|a^2-b^2|\) or \(|ab(1\pm i)|\). The four middle parts at positive
sign are pairwise orthogonal with squared norm \(2(1+s)\).
Thus the inner product within each sign pair is \(-2\) and the
common squared norm is \(2+4s\). This gives the asserted coherence.
The standalone check in check8.py applies these same radical
relations to eight.txt, reducing each product by exact substitutions.

## Twelve in dimension five

Rescale the construction using
\[
 t=(3-s)/2,\qquad c=(s-1)/2=t/s=1-t .
\]
Let \(\omega=\exp(2\pi i/3)\) and let \(T\) be the exterior square of
\(\mathrm{diag}(1,1,\omega,\omega,\omega^2)\). The coordinate
spaces on which \(T\) acts by \(\omega^a\) are
\[
 \begin{array}{c|l}
 a&\text{coordinates}\\\hline
 0&12,35,45\\
 1&13,14,23,24\\
 2&15,25,34 .
 \end{array}
\]
Seek four vectors \(Z_0,Z_1,Z_2,Z_3\), writing \(Z_{ja}\) for their
projections onto these spaces. They must satisfy (1) and have nonzero
12-coordinate. For the three block Gram matrices
\(H^a_{jk}=\langle Z_{ja},Z_{ka}\rangle\), prescribe
\[
\begin{array}{c|c|c|c}
 a&H^a_{00}&H^a_{0j}\ (j>0)&
 H^a_{jk}\ (j,k>0)\\\hline
0&t&c&\delta_{jk}-1/3+t/3\\
1&1&0&\delta_{jk}-1/3+2t/3\\
2&1&0&\delta_{jk}-1/3 .
\end{array}\qquad\text{(2)}
\]
The constant parts here separate a tetrahedral set of four centres
from the three-point simplex within each group.

**Why this suffices.** Use the twelve vectors \(T^h Z_j\)
for \(h=0,1,2\) and \(0\le j\le3\). Simplicity is preserved since
\(T\) is induced by a linear map on the ambient space. Inner products
with power difference \(d\) are \(\sum_a\omega^{ad}H^a_{jk}\).
All norms squared are \(2+t\). Exactly one zero index gives \(c\).
For \(d\ne0\bmod 3\), two zero indices give \(t-1\). For two positive
indices and \(d=0\bmod 3\), distinct vectors have inner product \(t-1\).
For two positive indices and \(d\ne0\bmod 3\), even when the indices
coincide, the answer is \(t(1+2\omega^d)/3\), of modulus \(t/s=c\).
Thus after normalization the coherence is
\(c/(2+t)=1/(2+3s)\).

**The square-root variable and retained equations.** Make \(s\) a
variable with \(s^2=3\) and verify its sign separately. Take all 80
real coordinates of the four complex vectors as variables. Retain the
leading \(n_a\)-by-\(n_a\) submatrix of each (2), where
\((n_0,n_1,n_2)=(3,4,3)\), and impose
\[
 \sum_{j=1}^3 Z_{j0}=sZ_{00},\qquad \sum_{j=1}^3 Z_{j2}=0 .
\qquad\text{(3)}
\]
These recover all omitted entries. In fact for \(a=0,2\), set
\(b_a=s,0\) respectively. In the prescribed matrix the sum of
columns 1 through 3 equals \(b_a\) times column 0, since \(3c=st\)
and \(sc=t\). The column relation and its conjugate row relation
determine first the missing off-diagonals and then the last diagonal.

Use zero-based real variable order \(x_0=s\), then for each \(j\) in
order, the lexicographic edges, with real then imaginary part on each.
Define a polynomial map \(F:\mathbb R^{81}\to\mathbb R^{71}\) with
the following row order.

1. Use \(s^2-3\).
2. For each \(a=0,1,2\), for the retained entries \(j\le k\) in
   lexicographic order, subtract the prescribed value from the actual
   inner product. Take six times the real part and, only for \(j<k\),
   the imaginary part without scaling. Then, still within this block,
   for \(a=0,2\) take the real and imaginary parts of (3), left minus
   right, in the displayed coordinate order.
3. For each \(j=0,1,2,3\) take the real and imaginary parts of (1)
   in lexicographic order of \(u,v\).

This gives \(1+9+16+9+12+24=71\) integer polynomials of degree at
most two. On homogenizing with one extra coordinate equal to one, each
is a sum of products of two coordinates with total absolute coefficient
at most 64. Indeed a real Gram row uses at most \(6\cdot 8\) from
the inner product and at most 12 from its target. Imaginary rows use
at most eight. The other rows have bounds four, four and six for
the square root, (3) and (1) respectively.

## Validating the twelve-plane certificate

Each row of twelve.txt consists of one signed integer \(X_i\) and
71 signed integers \(R_{ik}\). Set
\[
 S=10^{24},\quad D_0=10^{33},\quad M=10^{10},\quad n=71,
 \qquad P(v)=S^2F(v/S).
\]
These large scales let us do the verification with integers only.
On the closed unit cube in the sup norm write
\[
 P(X+Rz)=C+(D_0 I+E)z+Q(z,z).
\]
Here \(C=P(X)\). For \(Q(z,w)\), write each homogenized polynomial as
a sum of products of two coordinates. In the first factor put the
corresponding coordinate of \(Rz\) and in the second that of \(Rw\),
with zero in the homogenizing slot of both. This defines a bilinear
map. The linear error is given by
\[
 2 E_{ik}=P_i(X+R_{\cdot k})-P_i(X-R_{\cdot k})-2D_0\delta_{ik}.
\]
This identity for the linear term is exact by expansion.

The standalone verifier check12.py evaluates the polynomial map
directly on integers. It checks
\[
\begin{split}
 &\max |R_{ik}|\le M,\qquad X_0>nM,\qquad
 \min_{i=1,21,41,61}|X_i|>nM,\\
 &4\max|C_i|\le D_0,\qquad 4n\max|E_{ik}|\le D_0,\qquad
 8\cdot64(nM)^2\le D_0 .
\end{split}
\]
The output on the supplied file is
\[
 \max|C_i|=5390691559929634207145496,\qquad
 \max|2E_{ik}|=18910272142848631935890424.
\]
An independent Lean check uses direct bilinear expansion in place
of central differences, and verifies sufficient bounds
\(\max|C_i|\le10^{30}\) and \(\max|E_{ik}|\le10^{29}\).

For arbitrary \(z,w\),
\(\|Q(z,w)\|_\infty\le64(nM)^2\|z\|_\infty\|w\|_\infty\),
by the coefficient bound and the row lengths of \(R\).
Consequently the map
\[
 z\longmapsto -(C+Ez+Q(z,z))/D_0
\]
maps the cube into itself (norm at most \(1/4+1/4+1/8\)).
Its Lipschitz constant there is at most \(1/4+2/8=1/2\), by
expanding the quadratic difference as \(Q(z-w,z)+Q(w,z-w)\).
The cube is complete. By the contraction mapping theorem there
is a fixed point \(z_*\), equivalently \(P(X+Rz_*)=0\).
Hence \(x=(X+Rz_*)/S\) solves the equations exactly. Every component
differs from \(X_i/S\) by at most \(nM/S\). This proves \(s>0\) and
nonvanishing of the four real parts of the 12-coordinates. It also
gives an unambiguous constructive specification of the lift, by
iteration from zero. Uniqueness here refers only to the fixed point
in this parameter cube.

The existence argument uses no assumption about the numerical solver,
no unverified inverse and no extrapolation from small residuals.
Together with (1)–(3) and the line inequality this proves both optima.

## Identifying the lifted line code

For clarity, these are lifts of the Bukh–Cox construction itself.
In each construction normalize the vectors and order them in four
groups of size \(r\). For eight, group by row. For twelve, one group
is the orbit of \(Z_0\), and each remaining group consists of
\(T^h Z_j\) with fixed \(h\) and \(1\le j\le3\). Write
\(\rho=1/(r(1+s)-1)\). Within a group distinct inner products
are \(-\rho\), and between groups the inner products are constant
for that pair of groups. Their phases are those of four unit vectors
in \(\mathbb C^2\) of common off-diagonal modulus \(1/s\). For eight
take the normalized centres already given. For twelve take
\[
 (1,0),\qquad (1,\sqrt2\,\omega^h)/s\quad (h=0,1,2).
\]
Let \(U\) have these four columns. In both cases \(UU^*=2I_2\),
since the rows are orthogonal and each has squared norm two. Put \(K=s(U^*U-I_4)\), so \(K^2=3I_4\). The complementary
Gram \(I_4-K/s\) is positive semidefinite of rank two, with diagonal
one and off-diagonal moduli \(1/s\). Indeed \(U^*U\) has eigenvalues
two and zero each twice. Taking the complementary Gram as the small
frame in the proof of Bukh–Cox Theorem 3 gives their phase matrix
\(I_4-K\). The full normalized Gram here is
\[
 (1+\rho)I_{4r}-\rho\,(I_4-K)\otimes J_r ,
\]
where \(J_r\) has every entry one. This is the repeated-block
construction of their Lemma 16. Its rank is \(4r-2\), since on the
group-constant subspace the largest eigenvalue of the subtracted
tensor factor before scaling is \(r(1+s)\) with multiplicity two,
and on the perpendicular space the tensor vanishes. Equal Gram
matrices define an isometry of column spans by sending corresponding
columns to each other (the common quadratic form detects every
linear relation). Thus these realizations give a single unitary
placement of the respective full-dimensional frame in exterior
coordinates.

## Radian and scaled comparisons

In intervals.txt the columns after \(r\) give strict lower endpoints
for \(\rho\), \(\arccos\rho\) and \(2\arccos\rho/\pi\), each of width
\(10^{-12}\). The optional numerical comparisons in README.md follow
from angles.py using rational arithmetic. It brackets \(s\) by squaring.
On \(0<x<2\) the omitted terms after index 16 or 17 of
\(\sum_{k\ge0}(-1)^k x^{2k}/(2k)!\) strictly decrease in magnitude.
The two truncations therefore bound cosine above and below, respectively.
The signs at half the two proposed endpoints for \(\pi\) certify that
bracket since cosine decreases on this interval and has its first zero
at \(\pi/2\) there (use \(3<\pi<4\)). The same bounds test the
inverse cosine endpoints by monotonicity. For the scaled comparison
evaluate the lower endpoint times the upper bound on \(\pi/2\), and
the upper endpoint times the lower bound on \(\pi/2\). These are the
more stringent tests in the two directions.
