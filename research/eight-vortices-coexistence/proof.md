# Two stable eight-vortex patterns on the sphere: the proof

This is the full proof of the statements in [README.md](README.md). It is computer-assisted: section 6 explains what the program [check.py](check.py) verifies. It has not been reviewed by a human expert.

## 1. Statement

Use the **explicit sum** in (2.8) of [Constantineau, García-Azpeitia, García-Naranjo and Lessard, arXiv:2309.04320v2](https://arxiv.org/pdf/2309.04320#page=12), with eight identical vortices, and set
```math
J=\sum_i v_i,\quad Z=J_z,\qquad H=-\tfrac12\sum_{i<j}\log(1-v_i\cdot v_j).
```
A relative equilibrium (RE) is a solution rotating rigidly about the vertical with angular velocity $`w`$. Throughout, $`\mu`$ denotes the scalar in $`J=\mu e_z`$. We count patterns up to rotations and permutation, and stability is Lyapunov stability of the rotating orbit, allowing arbitrary small perturbations in the collision-free phase space.

**Theorem.** There is a twofold branch $`S(\mu)`$ on $`[3.04,3.15]`$, and there is a second path $`A(t)`$, $`0\le t\le2.9`$, of momentum $`M(t)`$ and speed $`W(t)`$. The latter joins $`S`$ at $`t=0`$ and has trivial rotational symmetry for every $`t>0`$. Both have a vertical mirror. Write $`P=M(0)`$. The following bounds are strict, with decimal endpoints interpreted as rationals.

| Event on A | Parameter $`t`$ | Momentum | Speed |
|---|---|---|---|
| Subcritical pitchfork on S | 0 | (3.12520429, 3.12520430) | (1.93997232, 1.93997233) |
| Momentum fold | (1.373062035, 1.373062037) | (3.05135154, 3.05135155) | (1.87855144, 1.87855145) |
| Minimum speed | (1.507014473, 1.507014476) | (3.05192197, 3.05192198) | (1.87814811, 1.87814812) |

Both $`M,W`$ have strictly positive second derivative. Write $`t_f`$ for the momentum minimizer and $`F=M(t_f)`$. We have $`3.13318<M(2.9)<3.13319`$.

* S is orbitally stable exactly for $`\mu<P`$ on its stated interval. A is orbitally stable exactly for $`t>t_f`$ on its stated interval. The stable points are strict nondegenerate local minima on the momentum level modulo axial rotations. On the unstable portions away from the two degenerate orbits there is a positive real eigenvalue on reduction. At each degenerate orbit there is one null direction of the reduced Hessian, and nonlinear instability holds there too.
* For **every** $`F<\mu<P`$ there are thus at least two inequivalent stable patterns and an unstable asymmetric one. In this overlap, the two stable energies are equal exactly once, at $`3.0735530<\mu_*<3.0735535`$. S has lower energy below $`\mu_*`$, A above. This compares only these two local minima.
* At $`\mu=3.12`$, the stable speeds lie in $`(1.91901170,1.91901171)`$ for A and $`(1.93646712,1.93646713)`$ for S. At $`3.06`$ they lie in $`(1.88154132,1.88154133)`$ and $`(1.89633085,1.89633086)`$, respectively. At common speed $`1.9`$, stable A and S exist at respective momenta in $`(3.0906,3.0909)`$ and $`(3.065,3.066)`$.

The proof uses the integer certificate detailed in §6. All local bifurcation statements use a labelled slice before taking the finite permutation quotient.

## 2. Coordinates and symmetry

Use the standard area form on each unit sphere, with convention $`\iota_{X_H}\Omega=dH`$ for their sum. Then
```math
\dot v_j=-v_j\times\nabla_{v_j}H
=\sum_{i\ne j}\frac{v_i\times v_j}{\|v_i-v_j\|^2}.
```
Indeed $`2(1-v_i\cdot v_j)=\|v_i-v_j\|^2`$. The display (2.7) of the manuscript omits a factor ½ relative to (2.8). Formula (3.9) there has the factor, and it is used here. The Hamiltonian here gives the displayed velocity sum and differs from half of (2.7) by a constant. The flow of Z is axial rotation. Hence critical points of $`H-wZ`$ give RE. Energy and all components of J are conserved, the latter by pair cancellation. Thus at a rotating RE with $`w\ne0`$, J is vertical.

Use stereographic coordinates $`p_i=(x_i,y_i)`$, indexed 0 through 7,
```math
q_i=(1+|p_i|^2)^{-1},\quad v_i=(2q_i p_i,2q_i-1),\qquad
1-v_i\cdot v_j=2q_iq_j|p_i-p_j|^2 .
```
Consequently the planar gradients of $`H-wZ`$ are
```math
g_i=(7q_i+4wq_i^2)p_i-\sum_{j\ne i}(p_i-p_j)/|p_i-p_j|^2 .\qquad\text{(1)}
```
In complex calculations all squares are bilinear continuations.

Use the local gauge $`y_0=y_1,\ x_0>x_1`$, transverse to rotation since the derivative of $`y_0-y_1`$ along rotation is $`x_0-x_1`$. Put $`d=-(x_0+x_1)/2`$. The configurations used are
```math
(s-d,0),\quad(-s-d,0),\quad
(a+db,\ \pm(y+dc)),\quad(-a+db,\ \pm(y-dc)),\quad(de,\ \pm h),\qquad\text{(2)}
```
in the order written, plus sign first. Reflection in the horizontal coordinate line of the chart, with the last three pairs swapped internally, fixes these points as a labelled configuration. Reflection in the other coordinate line, with the first two labels interchanged and the middle two pairs exchanged, sends $`d`$ to $`-d`$. Both transformations preserve H, Z and the gauge.

For A put $`t=100d^2`$, taking $`d\ge0`$. Write rational expressions as even plus $`d`$ times odd coefficient, by reducing modulo $`d^2-t/100`$. Use superscripts $`+`$ and $`-`$ for these two coefficients, including at zero where the latter is a derivative. The unknown vector is
```math
(s,a,y,h,b,c,e,w,m).
```
The system for A is
```math
g_{0x}^+=g_{2x}^+=g_{2y}^+=g_{6y}^+
=g_{2x}^-=g_{2y}^-=g_{6x}^-=g_{0x}^-=0,\qquad Z-m=0.\qquad\text{(3)}
```
The last expression uses $`Z=(4q_0+8q_2+4q_6)^+-8`$. This follows by summing the heights using both reflections. At nonzero d these equations imply all gradients vanish. In fact $`g_{1x}(d)=-g_{0x}(-d)`$, $`g_4(d)=\mathrm{diag}(-1,1)g_2(-d)`$, $`g_{6x}`$ is odd and $`g_{6y}`$ even, and the remaining components follow by the first reflection. At zero only the even equations are needed for stationarity.

For S set $`d^2=0`$ in the coefficient arithmetic, use a separate parameter $`u\in[0,1.1]`$, and replace the equation $`g_{0x}^-=0`$ by $`m=3.04+u/10`$. The three remaining odd equations determine auxiliary slopes. Denote the speed on S by $`w_S(m)`$.

The checks in §6 give analytic paths with positive speeds, without collisions, and
```math
s>d\ge0,\qquad |p_6|^2<|p_0|^2\le |p_1|^2<\min(|p_2|^2,|p_4|^2).
```
The middle inequality is strict for $`d>0`$. The two real points then have singleton heights and are off-axis. Every rotational symmetry must fix J, so fixing one such point forces the identity. At zero there is a half-turn and the off-axis two-point height class of the real points excludes higher order. Moreover for $`d>0`$, d can be recovered as half the difference of the two singleton radii. This distinguishes the two positive-t solutions of equal momentum. The signed copies at opposite d are equivalent by rotation and relabelling.

## 3. A single direction determines stability

We first reduce only by axial rotations at fixed Z. In the gauge the level $`Z=m`$ is regular since $`Z_s=Z_{x_0}-Z_{x_1}<0`$, verified below. It has dimension 14. At an RE its Hessian of H is the restriction of $`D^2(H-wZ)`$, by the multiplier rule. On the 13-dimensional subspace also fixing d, the checker proves strict positivity everywhere along both paths. This tests perturbations that break the mirror as well. It implies by the analytic implicit function theorem that for nearby $`(d,m)`$ there is locally a unique critical point in the remaining 13 variables. Write $`E(d,m)`$ for H there. Locally subtracting this critical graph from the 13 coordinates gives variables $`z`$ with
```math
H=E(d,m)+\tfrac12 z^T C(d,m,z)z,\qquad C>0,
```
by Taylor's formula. In particular the remaining Hessian sign at a critical point is that of $`E_{dd}`$.

The first reflection and local uniqueness force the complementary critical graph to be mirror symmetric. Its coordinates take the form (2), initially with $`db,dc,de`$ treated as independent displacements. A multiplier w for Z exists uniquely at fixed d by $`Z_s\ne0`$. The independent variations of s and the three pairs imply $`g_{0x}-g_{1x}=0`$ and $`g_2=g_4=g_6=0`$ there. The envelope identities are
```math
E_m=w,\qquad E_d=-(g_{0x}+g_{1x})=d R,\qquad R=-2g_{0x}^- .\qquad\text{(4)}
```
The d derivative here holds m fixed, and the pair variations give zero contribution. Near S the second reflection makes E even and the three displacements odd in d, so their quotients by d extend analytically. In particular R is analytic in $`(t,m)`$ near $`t=0`$, and also locally for $`d>0`$. At zero the odd equations of S exactly give the slopes of the critical graph. Indeed differentiation of the pair equations at zero gives these three equations, while the even variables have zero derivative. The linear system for the slopes is nonsingular since the even and momentum equations there are independent of the slopes and the full S Jacobian is invertible (§6). Thus (4) at zero uses precisely the certified auxiliary values.

For S the check gives $`R_m(0,m)<0`$. At $`m=P`$ the two systems match by local uniqueness (§6), so $`R(0,P)=0`$. It follows that $`E_{dd}(0,m)=R(0,m)`$ crosses from positive to negative with nonzero derivative. This gives a simple Hessian crossing by the block decomposition above (the determinant has a simple zero).

For A, $`R(t,M(t))=0`$ and $`R_m`$ cannot vanish for $`t>0`$. In fact, at fixed positive t vary m on the complementary critical graph, dividing the displacements by d to recover $`b,c,e`$. This satisfies every row of (3) except possibly $`g_{0x}^-=0`$. If $`R_m=0`$, the derivative vector, whose last component is 1, would annihilate the full A Jacobian, contradicting §6. The local graphs agree as germs along the path by uniqueness, so this derivative stays negative by continuity from zero. Hence on the positive-t path
```math
E_{dd}=200d^2 R_t=-200d^2 R_m M'(t).
```
Strict convexity and the isolated minimum give the asserted signs. Near the junction, $`R_m\ne0`$ forces all nonsymmetric solutions locally onto $`m=M(100d^2)`$ and $`M'(0)<0`$. This is a subcritical pitchfork. At the positive fold the same graph description and $`M''>0`$ give a simple turn. These descriptions include all sufficiently close RE in the gauge, since complementary stationarity was taken without imposing symmetry.

At fixed $`m=P`$, $`R_t(0,P)=-R_m M'(0)<0`$. Thus $`E(d,P)-E(0,P)`$ has negative leading term $`25R_t(0,P)d^4`$. At the fold $`R_t=0`$ and $`R_{tt}=-R_m M''>0`$, so $`E_d`$ has a double zero as a function of d at fixed $`m=F`$. The potential difference starts with a nonzero cubic.

## 4. Dynamics, including the two singular orbits

The axial quotient at fixed Z used above is symplectic locally. Indeed the symplectic orthogonal of $`\ker dZ`$ is spanned by the rotation field $`X_Z`$, which lies in that kernel. Removing it by the gauge leaves a nondegenerate form, and the restriction of the Hamiltonian field with its rotation component removed satisfies the Hamiltonian equation for that form. The gauge is smooth on a full orbit neighborhood by rotating the nonzero vector $`p_0-p_1`$ to the positive real axis.

When the Hessian is positive there, the conserved function
```math
H-wZ+L(Z-m)^2
```
has a strict local minimum in the full gauge for sufficiently large L. This follows by taking Z as the remaining coordinate and completing squares. A small compact ball in the gauge then has a positive energy barrier on its boundary, which proves orbital stability under unrestricted perturbations by conservation and compactness. The same positivity holds upon imposing all three momentum constraints. Solutions trapped close to the orbit extend in both time directions by staying in a compact collision-free set.

For clarity consider also reduction at the full J value. The generators of the three rotations are Hamiltonian with components of J and independent because the points are not all collinear. Thus $`dJ`$ has rank three. In $`\ker dJ`$ the kernel of the restricted form is the axial generator alone, since an infinitesimal rotation with axis vector a changes J by $`a\times J`$. In the axial reduction the two horizontal rotation directions at the RE span a complement to the full momentum slice. They preserve Z to first order and vary the horizontal components of J independently. They are Hessian-orthogonal to $`\ker dJ`$, by differentiating
```math
d(H-wZ)[X_{a\cdot J}]=-w(a\times J)_z
```
at a critical point. On this plane the quadratic form is $`wm |a|^2`$ for horizontal a, by differentiating Z twice along rotation. Hence the index and nullity are the same on the full momentum reduction. In the index-one nonsingular case the reduced linearization is $`B D^2H_{\rm red}`$ with B real invertible skew and thus of positive determinant. Its determinant is negative. In even dimension its real characteristic polynomial is negative at zero and positive at sufficiently large positive argument. There is a positive real eigenvalue. This argument checks the dynamics beyond the mere loss of definiteness.

Here is a direct nonlinear instability proof also covering zero eigenvalues. Work on the axial reduction with the coordinates in §3, translating and orienting the scalar coordinate as q so the energy difference K on the graph is
```math
V(q)=-c q^k+O(q^{k+1}),\quad c>0,\qquad k=2,3\ \text{or}\ 4
```
on the side $`q>0`$. Write the vector field as $`B(q,z)\nabla K`$ with B smooth invertible skew. On $`K<0,\ q>0`$, locally $`|z|=O(q^{k/2})`$ by transverse positivity. Define
```math
\ell(q)=-e_q^T B(q,0)^{-1},\qquad D(q,z)=\ell(q)(0,z)^T
```
where the last factor denotes the column of coordinates with first entry zero. The first entry of the row $`\ell`$ vanishes by skewness. Thus the row derivative of D equals $`\ell(q)+O(|z|)`$ and
```math
\dot D=-V'(q)+O(|z|^2+|z|q^{k-1})=ckq^{k-1}+O(q^k).
```
Here $`K_q=V'(q)+O(|z|^2)`$, $`K_z=O(|z|)`$. In a sufficiently small closed neighborhood the derivative is bounded below by $`ckq^{k-1}/2`$ in this region. Start arbitrarily close with $`z=0,q>0`$. Its conserved negative energy prevents passage through zero and bounds q away from zero for that initial condition, since $`K\ge -Cq^k`$. Remaining in the neighborhood forever contradicts boundedness of D. This proves instability of the orbit, including at the pitchfork and the momentum turn. Passing to unlabelled patterns does not change the conclusion, since finitely many distinct compact labelled orbits have disjoint sufficiently small neighborhoods.

## 5. Which minimum has lower energy?

Set $`\Delta(t)=W(t)-w_S(M(t))`$. The entire momentum range of A is in the interior of the certified S range. The checker shows $`0.66<w_S'<0.68`$. For $`0\le t\le1.4`$ it proves $`W'<k M'`$ for both endpoints k of this slope interval, hence $`\Delta'<0`$. For $`1.4\le t\le2.9`$ it proves $`W(t)-W(0)<k(M(t)-P)`$ at both endpoints k. The mean value theorem and the common origin therefore give $`\Delta(t)<0`$ for all $`t>0`$.

Along any smooth RE path $`dH=w\,dZ`$. Thus in the overlap, the energy of stable A minus that of S has strictly negative derivative with respect to common momentum. To determine signs without logarithms we compare
```math
\Pi=\prod_{i<j}2q_iq_j|p_i-p_j|^2=\exp(-2H).
```
The checker gives $`\Pi_A-\Pi_S<0`$ at $`3.0735530`$ and $`>0`$ at $`3.0735535`$ on the stable paths. This proves the uniqueness and bounds in §1.

## 6. Finite proof and reproducibility

Run `python3 check.py cert.json` with assertions enabled. It requires only Python's standard library. The predictor file has two arrays with 145 and 55 patches in order A, S. Each patch holds nine rows in the unknown order of §2, each with polynomial coefficients of degrees 0 through 8 in increasing order, integers in units of $`10^{-22}`$. The following gives the interpretation of every test. Predictor generation and the exploratory scripts are outside the proof.

### Arithmetic

The scalar type T encloses a polynomial in $`\xi`$ plus a disk error on $`|\xi|\le1`$. All coefficients and error radii are stored in units of $`1/S_0`$ with $`S_0=10^{30}`$. The sum of absolute coefficients plus error bounds the modulus. The constant minus the other absolute coefficients and error bounds real values below. Addition and integer scaling are exact. If $`p,q`$ have coefficient sums $`n_p,n_q`$ and errors $`r_p,r_q`$ in real units, the error of their product beyond the polynomial convolution is bounded by
```math
r_p(n_q+r_q)+n_p r_q .
```
Add absolute discarded coefficients, round the error up, and allow one last-place unit for each retained coefficient floored after rescaling. For inversion, if the center modulus minus all other contributions is $`b>0`$, any trial polynomial v has inverse error bounded by $`\|1-pv\|/b`$ where p here includes its error. The trial is obtained by formal series division. Composition uses Horner evaluation with inner modulus at most one and keeps the outer error.

On patch i the parameter (t or u) is
```math
(2i+1)/100+\xi/50.
```
The working real interval is $`-1/2\le\xi\le1/2`$. For a holomorphic function with a uniform polynomial approximation error r on the unit disk, Cauchy's estimates bound the first and second parameter derivative errors on the half disk by $`100r,20000r`$, respectively. One may take radii tending to $`1/2`$ from below. T.diff differentiates the polynomial with the factor 50 and uses these errors, then substitutes half the new variable.

Type P implements pairs in the algebra $`d^2=L`$ with $`L=t/100`$ or 0. The inverse of $`a+db`$ is $`(a-db)/(a^2-Lb^2)`$. Type D applies the sum, product and reciprocal differentiation rules with respect to the nine unknowns. All divisions require the scalar lower modulus test. In particular the enclosures are valid even when a component is evaluated on a full complex polydisk of possible unknowns.

### Existence and joining

For each polynomial predictor p the routine validate uses the appropriate system f from §2 and a constant approximate inverse B obtained by integer elimination. Its accuracy is immaterial except through the following tests. In the maximum norm, uniformly over the complex parameter disk, compute bounds
```math
\|B f(p)\|\le Y,\qquad
\|I-B Df(p+\delta)\|_\infty\le Z_0,\qquad
\|\delta\|\le r=10^{-8}.
```
The latter matrix norm uses row sums. The code tests $`Z_0<1`$ and $`Y<(1-Z_0)r/4`$, in scaled integers. Hence B and each enclosed actual Jacobian are invertible and $`x\mapsto x-Bf(x)`$ maps the closed ball of radius r around p strictly into itself and contracts there. Its unique root lies within $`Y/(1-Z_0)`$ of p. It is real for real parameters by conjugation and holomorphic in the open disk by uniform convergence of the iterates from p. This supplies the errors used for differentiation.

At every common endpoint, near checks the componentwise difference of enclosed roots with both error radii added against r. This puts the preceding root inside the next predictor's uniqueness ball. The same test joins A at zero to S patch 42 evaluated at $`m=P`$, since the A root then solves the S equations at that momentum. The conversion to the S disk variable is $`500(P-3.125)`$. The enclosed P is within that patch's working range. Invertibility gives agreement as analytic germs across adjacent patches of the same system.

### Transverse Hessian and geometry

For A patch i use the interval
```math
\sqrt{i/5000}\le d\le\sqrt{(i+1)/5000}.
```
Round outward by integer square roots, split the first at $`1/100`$, and parameterize each by a center plus radius times a fresh unit variable. The substitution $`\xi=50(100d^2-(2i+1)/100)`$ passes the modulus test. For S simply take half a unit variable. Here degree 3 is sufficient after composition with discarded terms included in the error. Routine pd checks the geometry in §2. Routine hessian checks all squared distances and the sign of $`Z_s`$. It forms $`G=D^2(H-wZ)`$ by differentiating (1). The one-point diagonal term is
```math
(7q_i+4wq_i^2)I-(14q_i^2+16wq_i^3)p_i p_i^T.
```
For each pair, with $`r=p_i-p_j`$, add $`I/|r|^2-2rr^T/|r|^4`$ to both off-diagonal blocks and subtract it from each relevant diagonal block.

Flatten coordinates starting at zero and write $`Z_j`$ for derivative entries (point blocks $`-4q_i^2p_i`$). For $`3\le j\le15`$ the columns
```math
e_j+[j=3]e_1+
\frac{Z_j+[j=3]Z_1}{Z_2-Z_0}(e_0-e_2)
```
form a basis satisfying the three independent linear conditions for fixed gauge, d and Z. Restrict G by this matrix and successively eliminate the first row and column by symmetric Schur complements. Strictly positive lower bounds on all pivots prove positive definiteness by completing squares.

### Signs and numerical bounds

Routine verify checks $`R_u<0`$ on S from (4), the stated speed slope bounds with factor 10, the second derivatives of M and W on A, the range of M and the inequalities of §5. Routine conclusions tests §1 by substitution and bracketing. In isolate the endpoint signs are strict, and the entire bracket is enclosed using a disk centered at its left endpoint with radius its width in disk coordinates. The derivative brackets belong to strictly convex functions. All A brackets used for prescribed speed or momentum lie to the right of both minima. For S at speed 1.9 the tested points are the center and right endpoint of patch 12. Product comparisons use the corresponding isolated t enclosure and outward square roots for d. Only the sign of the enclosed difference is used. Diagnostics may display floating point numbers on failure, but no acceptance test uses floating point arithmetic.

This completes the proof.
