# Extension: the star with a centre member

This is the referee's addition. It is not part of the audited claim and has not been refereed itself.
It answers the last paragraph of Zhang, Guest, Connelly and Ohsaki, who report numerics for this family and give no proof.

## Setting

Take ring radius 1 and ring separation H > 0. Each centre lies at signed distance g outside its own ring plane (the paper's h).
Add a member joining the two centres, and take n >= 3, 1 <= v <= n/2 and gcd(n,v) = 1. Put

    G = g/H,  phi = pi v/n,  A = sin^2 phi,  c = cos phi,  B = sin^2(pi floor(n/2)/n),
    r = c^2/H^2,  L = A G^2 + 2G + 1.

A stress of the required signs exists only if H + 2g > 0, that is G > -1/2. The centre member is a strut for g > 0, a cable for g < 0 and unstressed for g = 0.

## Theorem

Let H + 2g > 0.

1. The star is prestress stable if and only if Phi > 0, where

       Phi = (r + 2G^2(1+G)c^2) ((1+2G) r + 2(1+G)L)
             - (B(1+2G)/A) [ r^2 - 2G(1+G)c^2 r + (1+G)^2 (G^2 c^2 - A(1+G)^2) ].

   At G = 0 this is condition (9) of proof.md times 1/A.
2. **Fixed offset.** For every pair (n,v) and every fixed real g, the star is prestress stable once H is large enough.
3. **Fixed ratio.** This is false if g/H is held fixed. With G fixed and H large, the sign of Phi is that of

       4 A c^2 G^2 L - B(1+2G)(G^2 c^2 - A(1+G)^2).

   For fixed G != 0 and v this is negative for all large n. Example: (n,v) = (10,1) with g = H is prestress stable exactly for about 0.4406 < H/R < 2.396, and fails at every greater height.
4. The star is super stable if and only if n is odd and v = (n-1)/2, for every admissible g. This is the ordinary-star classification, which the paper reports numerically here.

## Proof

**Stress.** Use densities 1 (radial), -p (strut), q (crossing cable), q0 (centre). Vertical balance at a boundary node gives q - p = G. Balance at a centre gives q0 = -nG/(1+2G).
Let u be an upper unit vector, and let its strut and crossing partners be at angles e - phi and e + phi from u. Horizontal balance is q exp(i(e+phi)) - p exp(i(e-phi)) = 1+G.
Its squared modulus gives 4pqA = 1+2G, so p, q > 0 have the same sign only if G > -1/2. Put sigma = p+q > 0. Then sigma^2 A = L, and the real and imaginary parts give

    sin e = -sigma sin(phi)/(1+G),   cos e = G c/(1+G),   cot e = -G c/(sigma sin phi).

Any two of the three members at a boundary node are independent, so each node's balance has a one-dimensional solution space. The strut and crossing-cable circuit is connected, so the self-stress is unique up to scale. As in proof.md section 2, every admissible motion then preserves all lengths.

**Motions.** The centres are distinct, so remove rigid motions to make both horizontal centre velocities zero. The centre member then forces equal vertical centre speeds, and a translation makes both zero. Only rotation about the axis is left.
With J the quarter turn, the radial equations give upper velocity (g z u + a Ju, z) and lower velocity (-g y w + b Jw, y).
Let C, S be the cosine and sine of the angle from u to w. Each inter-ring equation reads

    (H + (1-C) g)(z_i - y_j) = S (a_i - b_j).

Put k = -c/(sigma H sin phi), which is nonzero. Direct substitution of the formulas above gives S = k(H + (1-C)g) for both partners, since both sides equal -c sin(phi)(sigma +- G)/(1+G), with + for the strut and - for the crossing cable.
If a bracket vanished then S = 0 and C = 1 or -1, so the bracket would be H or H+2g, which is a contradiction. Hence z_i - y_j = k(a_i - b_j) on every inter-ring member, and by connectivity z_i = d + k a_i, y_j = d + k b_j.

**Constant modes.** Modulo rotation these are given by the common speeds z, y, with a - b = (z-y)/k. The cases z = y and z = -y are orthogonal for the stress form. At unit size their energies divided by n are

    2 + 4 g^2 (1+G)   and   2(1+2G) + 4(1+G)/k^2,

and both are positive.

**Nonconstant modes.** Put m = g k = cot e and N = 1 + m^2 + k^2. The upper velocity is a(m u + Ju, k) and the lower one is b(-m w + Jw, k). Their inner product is ab E with E = (1-m^2)C - 2mS + k^2.
On frequency j, with t = sin^2(pi j v/n), the 2x2 block has diagonal D = (1+G)N and off-diagonal modulus squared F0^2 + 4pq E_s E_c t, where F0 = q E_c - p E_s = (1+G)(1-m^2) + G k^2. The explicit values are

    k^2 = r/L,   m^2 = G^2c^2/L,   (1+G)^2 - L = G^2c^2,
    D - F0 = (r + 2G^2(1+G)c^2)/L,   D + F0 = ((1+2G) r + 2(1+G)L)/L,
    L^2 E_s E_c = r^2 - 2G(1+G)c^2 r + (1+G)^2 (G^2c^2 - A(1+G)^2).

The determinant is affine in t and positive at t = 0, and the values of t lie in (0,B] with B attained. So all blocks are positive definite exactly when the determinant at t = B is positive. Multiplied by L^2 it is Phi. This proves part 1.

**Part 2.** With g fixed and H to infinity, G and r tend to 0 and L to 1, so Phi tends to B > 0.

**Part 3.** Put r = 0 in Phi and multiply by A/(1+G)^2. For fixed G != 0 and v, as n grows, A tends to 0 and B, c to 1, so the expression tends to -(1+2G)G^2 < 0.
For (10,1) and G = 1, Phi is the concave quadratic -28.416 r^2 + 136.90 r - 20.867 (rounded). Its roots are r = 0.1576 and 4.660, and H = c/sqrt(r).

**Part 4.** On frequency j != 0 the scalar stress matrix has diagonal 1+G and determinant (1+G)^2 - G^2 - 4pqt = (1+2G)(1 - t/A). On frequency 0, including the centres, the symmetric block is [[1,-sqrt n],[-sqrt n,n]] and the antisymmetric one is [[1+2G,-sqrt n],[-sqrt n,n/(1+2G)]]. Both are positive semidefinite of rank one.
So the matrix is positive semidefinite exactly when A = B, that is n odd and v = (n-1)/2. Its nullity is then 2 + 2 = 4, since t = A only for j = 1 and n-1.

For the conic condition, suppose A = B. The r^2 terms in Phi cancel. The remaining r coefficient is 2(1+G)[(1+G)^2 - G^2c^2 + G(1+G)(1+2G)c^2]. This is clearly positive for G >= 0. For G = -x with 0 < x < 1/2 its bracket is at least (1-x)^2 - x^2 - x(1-x)(1-2x) = (1-2x)(1-x+x^2) > 0.
The constant term is (1+G)^2 [4G^2c^2L - (1+2G)G^2c^2 + (1+2G)A(1+G)^2], which is positive because 4L > 1+2G. So Phi > 0.
If the member directions lay on a conic at infinity with symmetric matrix M != 0, then V = Mx would be a nonrigid motion preserving all lengths with zero stress energy, contradicting Phi > 0. QED

## Checks

`centre.py` compares the sign of the closed form with full numerical frameworks in 880 random cases (600 stable, 280 unstable, no mismatch). `centre2.py` checks the displayed Phi, the (10,1) reversal and the super-stability classification. Output is in `centre-output.txt`. These are floating-point checks and the proof does not use them.

## Wording advice

The source treats the centre offset as an independent parameter. Part 2 therefore proves its reported pattern for a fixed offset. Part 3 only says that the offset must not be scaled with the height. It does not refute a statement the authors made.
