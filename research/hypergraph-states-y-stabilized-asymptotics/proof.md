# Product overlaps of Y-stabilized complete hypergraph states

## Statement

Fix an integer \(r\ge4\) and set \(D=2^r,\ h=D/2,\ k=h+1,\ a=\pi/D\). Take \(N=D\ell\), \(\ell\ge1\) integral. For the unit vector with amplitudes
\[
 H(x)=2^{-N/2}(-1)^{\binom{|x|}k},\qquad x\in\{0,1\}^N,
\]
write \(M_N\) for the maximum absolute inner product with any tensor product of normalized complex qubits. The fully separable geometric measure is \(E_G=1-M_N^2\).

**Theorem 1.** With \(c=\cos a\) and \(A=4\tan a/(D\sin(2a))=2/(Dc^2)\), as \(\ell\to\infty\) for each such \(r\),
\[
 \boxed{ M_N-\tfrac12\sim \tfrac34-E_G\sim N A^2 c^{2N}. }
\]
In fact with \(J=\{1,3,\dots,h-1\}\) and
\[
 B=B_N=\frac2D\sum_{j\in J}\cos^{N-2}(ja)
\]
we have \(M_N=1/2+NB^2+O_D(N^3 B^4)\). The relative error using \(A c^N\) for \(B\) is \(O_D((\cos(3a)/c)^{N-2})\).

Sections 1–2 prove this theorem without computation. Sections 3–8 give the exact all-length optimizer and the strict Y inequality using one finite rational calculation. Section 9 gives a uniform second term.

The equivalent was proposed in [TARGET.md](TARGET.md). For background see [Nöller, Gühne and Gachechiladze](https://arxiv.org/pdf/2302.01695#page=11), especially Lemma 4, Fig. 3 and the discussion of (28)–(29). The calculation below uses the Fourier expansion also used for [the X problem](base/proof.md).

## 1. Reduction, signs and Fourier identity

The vector is invariant under every permutation. By the complex symmetric product theorem of [Hübener et al.](https://arxiv.org/abs/0905.4822) a symmetric product attains the unrestricted maximum. We give an elementary justification of the existence statement here. Regard the contraction as a symmetric multilinear form on unit bra coordinates. The overlap is nonzero for at least one computational product. Among maximizing tuples choose one maximizing \(\sum_{i<j}|\langle u_i,u_j\rangle|^2\), using compactness. If two vectors \(u,v\) are not collinear, fix the others to get a symmetric bilinear form \(T\). Put \(w_\pm=(u\pm v)/\|u\pm v\|\), \(p_\pm=\|u\pm v\|^2/4\). Polarization gives
\[
 M_N=|p_+T(w_+,w_+)-p_-T(w_-,w_-)|\le(p_++p_-)M_N=M_N.
\]
Both weights are positive, so replacing the two vectors by either repeated vector still maximizes. For a third vector \(t\), the weighted mean of \(2|\langle w_\pm,t\rangle|^2\) is \(|\langle u,t\rangle|^2+|\langle v,t\rangle|^2\) by the parallelogram law. The mutual squared overlap increases to one. This contradicts the auxiliary maximum. Thus all factors of this selected tuple are collinear and phases can be discarded.

Write \(s(t)=(-1)^{\binom tk}\). Over \(\mathbb F_2\), \((1+X)^t\) factors as the product of \(1+X^{2^i}\) over the set bits of \(t\). Its coefficient at \(X^{h+1}\) is one precisely when the low bit and the bit of value \(h\) are both set. Thus the sign is positive on even weights, and on odd residues modulo \(D\) it is positive below \(h\) and negative above. In particular \(s(N-t)=(-1)^t s(t)\), which gives positive global Y symmetry since \(4\mid N\) and \(Y^{\otimes N}|x\rangle=i^N(-1)^{|x|}|\bar x\rangle\).

Use \(|\pm\rangle=(|0\rangle\pm|1\rangle)/\sqrt2\). The even-weight part of \(s\) is \((1+(-1)^t)/2\). The remaining part has period \(D\) and changes sign on translation by \(h\). For \(\zeta=e^{2\pi i/D}\), its discrete Fourier coefficients vanish at even frequencies, and at odd \(j\) they are
\[
 \frac2D\sum_{m=0}^{D/4-1}\zeta^{-j(2m+1)}
 =\frac4D\frac{\zeta^{-j}}{1-\zeta^{-2j}}=\frac{-2i}{D\sin(2ja)}.
\]
Here the sum is geometric and inversion follows from root-of-unity orthogonality. Each frequency \(\zeta^{jt}\) gives the tensor power of
\[
 (|0\rangle+\zeta^j|1\rangle)/\sqrt2=e^{ija}(c_j|+\rangle-i s_j|-\rangle),
 \qquad c_j=\cos(ja),\quad s_j=\sin(ja).
\]
For odd frequencies \(e^{iNja}=(-1)^\ell\). Let \(\sigma=(-1)^{\ell+1}\). Evaluate the symmetric bra with X coordinates \((1,\sigma z)/\sqrt{1+|z|^2}\), allowing every complex \(z\) and the limiting ray at infinity. Pairing \(j,D-j\) gives the absolute overlap
\[
 F(z)=\frac{|P(z)|}{(1+|z|^2)^{N/2}},\qquad
 P(z)=\frac{1+z^N}{2}+
 \sum_{j\in J}\frac{2i}{D\sin(2ja)}
 \big[(c_j-i s_j z)^N-(c_j+i s_j z)^N\big].
\qquad\text{(1)}
\]
Indeed the coordinate sign cancels the common Fourier sign. The coefficient of \(z^{2v+1}\) is
\[
 (-1)^v\binom N{2v+1}\frac2D\sum_{j\in J}c_j^{N-2-2v}s_j^{2v},
 \qquad 0\le v\le N/2-1.\qquad\text{(2)}
\]
In particular \(P(0)=1/2,\ P'(0)=NB>0\). Reflection \(j\mapsto h-j\) exchanges sine and cosine. Since \(N/2\) is even, opposite odd coefficients are negatives, whence \(z^NP(-1/z)=P(z)\). Thus \(F(-1/z)=F(z)\) and we can restrict to \(|z|\le1\). Also \(M_N>1/2\) by the derivative along the positive real axis, for every allowed length.

## 2. Localization and a matching expansion

Here \(D\) is fixed. The normalized endpoint linear forms in (1) have modulus one only at \(0,\infty\), respectively. Each other normalized linear form has modulus at most one by Cauchy–Schwarz, with equality only at one of the distinct points \(\pm i\tan(ja)\), \(j\in J\), by the equality condition. Its coefficient has modulus at most \(2/(D\sin(2a))<1/2\), using \(\sin x>2x/\pi\) for \(0<x<\pi/2\).

For any fixed \(0<\delta<1\), on the compact annulus \(\delta\le |z|\le1\) the second largest of the finitely many normalized moduli is bounded by \(q<1\). Indeed it is the maximum of the pairwise minima, none of which attain one. Each endpoint modulus is bounded by some \(q'<1\). By the triangle inequality the largest term by linear-form modulus contributes at most \(\max((q')^N/2,2/(D\sin(2a)))\), all others together at most \(O_D(q^N)\). This is below \(1/2\) in total for large \(N\).

Choose \(\delta\) so small that \(b=c+\delta<1\). For any maximizer in the unit disk, \(\rho=|z|<\delta\) eventually. Then (1) gives \(|P(z)|\le1/2+O_D(b^N)\). By \(F(z)\ge1/2\) and Bernoulli's inequality,
\[
 1+N\rho^2/2\le (1+\rho^2)^{N/2}\le1+O_D(b^N).
\]
In particular \(N\rho=o(1)\). The exact linear term now controls the displacement. From (2), bounding \(c_j\le c\), \(s_j\le1\), and using \(\binom Nm\le N^m/m!\), all odd terms of degree at least three sum in modulus to at most
\[
 O_D\big(c^N (N\rho)^3 e^{N\rho/c}\big).
\]
Since \(B\ge A c^N\), this is \(O_D(BN^3\rho^3)\) here. The term \(\rho^N/2\) satisfies the same bound since eventually \(\rho\le c\). Comparing again with the normalization,
\[
 N\rho^2/4\le |P(z)|-1/2\le NB\rho\,(1+O_D(N^2\rho^2)).
\]
Consequently every such maximizer has \(\rho=O_D(B)\).

Uniformly for \(\rho\le C B\) with any fixed \(C\), we now have
\[
 |P(z)|\le1/2+NB\rho+O_{D,C}(N^3B^4),
 \qquad (1+\rho^2)^{-N/2}=1-N\rho^2/2+O_C(N^2 B^4).
\]
The second formula follows by Taylor's theorem in \(\rho^2\), with second derivative bounded by \((N/2)(N/2+1)\). The first is an equality up to the stated error for real \(z=\rho\) by the reverse triangle inequality. Multiplying yields
\[
 F(z)\le\tfrac12+NB^2-\tfrac N4(\rho-2B)^2+O_{D,C}(N^3B^4).
\]
Taking a constant large enough to contain the maximizers and \(z=2B\) proves the two-sided expansion, since this real witness realizes the right side up to the error. The finite sum for \(B\) has leading term \(2c^{N-2}/D\) and every other cosine is at most \(\cos(3a)<c\). In particular \(N^2B^2\to0\). Finally \(3/4-E_G=(M_N-1/2)(M_N+1/2)\). This proves Theorem 1.

## 3. The larger question and the exact optimizer

The all-length argument is independent of the asymptotic localization in §2. It uses one finite certificate of inequalities on a compact set in §6. Its variables cover the full parameter range, including every initial length.

**Theorem 2.** Under the same assumptions, now for **every** \(\ell\ge1\), put
\[
 Q(w)=P(w/\sqrt N),\qquad H(w)=(1+w^2/N)Q'(w)-wQ(w).
\]
Use the following coefficient and radius table, with terminating decimals exact. Put \(d=-[w^3]Q(w)\). Take any row containing \(d\).

| lower \(d\) | upper \(d\) | \(R\) |
|---:|---:|---:|
|0|.105|.75|
|.105|.124|.68|
|.124|.14|.61|
|.14|.16|.54|
|.16|.18|.48|
|.18|.205|.42|

There is exactly one root \(t_*\in(0,R)\) of \(H\). In fact it is the smallest positive root. Then
\[
 \boxed{ M_N=\frac{Q(t_*)}{(1+t_*^2/N)^{N/2}},\qquad
 \tfrac12<M_N<\tfrac12+NB_N^2<\tfrac12+\lambda_N. }\qquad\text{(3)}
\]
In particular the Y extension suggested on [p. 11 of the source](https://arxiv.org/pdf/2302.01695#page=11) holds strictly,
\[
 \tfrac34-\lambda_N-\lambda_N^2<E_G<\tfrac34 .
\]
The symmetric maximizing bras have X coordinates proportional to \((1,\sigma z)\) with \(z=t_*/\sqrt N\) or \(-\sqrt N/t_*\). Equation (3) is an algebraic prescription. In the unscaled variable one can use the first positive zero of \((1+z^2)P'(z)-NzP(z)\), with rational coefficients since the X transform averages signs over \(2^N\) strings.

These lengths exhaust the Y-stabilized family for this \(k\) and \(N\ge k\), as also follows from the [Pauli classification](https://arxiv.org/abs/1609.01306). Indeed global Y has eigenvalues \(\pm1\), so a real sign state cannot be an eigenvector for odd \(N\). For even \(N\), \(s(N)=1\) forces eigenvalue \(i^N\), and then \(s(N-t)=(-1)^t s(t)\). Taking \(t=1\) forces the representative of \(N\) in \(1,\ldots,D\) into \(h+2,h+4,\ldots,D\). Taking \(t=h-1\) forces this representative minus \(h-1\) to be a negative-sign residue, so it must equal \(h+1\). This gives exactly \(D\mid N\), sufficient by §1.

### Coefficient bounds

Write \(x=|w|\), \(G(w)=F(w/\sqrt N)\), and
\[
 Q(w)=\tfrac12+\tfrac12(w/\sqrt N)^N+\sum_{m\ \mathrm{odd}}(-1)^{(m-1)/2}a_m w^m,
 \qquad b=a_1=\sqrt N B_N,\quad d=a_3,\quad e=a_5.
\]
All \(a_m\) for odd \(1\le m<N\) are positive by (2). Let \(W\) have the absolute values of the odd X-string coefficients of the unit state, zero elsewhere. Write \(v_m\) for the Euclidean norm of its weight-\(m\) part, so
\[
 a_m=v_m\sqrt{\binom Nm/N^m},\qquad v_m=v_{N-m},\qquad
 \sum_{m\ \mathrm{odd}}v_m^2=1/2 .
\]
This uses (1)–(2) and the two endpoint coefficients of magnitude \(1/2\). As \(N/2\) is even, the lower half has squared norm \(1/4\) and every \(v_m\le1/2\). In particular
\[
 b^2+6d^2\le v_1^2+v_3^2\le1/4,\qquad
 a_m\le\frac{1}{2\sqrt{m!}}.\qquad\text{(4)}
\]
Hence \(0<d<.205\) and \(e<.046\).

## 4. Outside the disk of scaled radius 1.7

By inversion restrict to \(x\le\sqrt N\). We show \(G(w)<1/2\) for \(x\ge1.7\). Let \(\theta=\arctan(x/\sqrt N)\in[0,\pi/4]\) and let \(U_\theta=(\cos\theta,\sin\theta)^{\otimes N}\) in the X basis. The triangle inequality gives
\[
 G(w)\le (\cos^N\theta+\sin^N\theta)/2+\langle W,U_\theta\rangle.
\]
Project \(U_\theta\) onto odd weights and average with its coordinate swap (interchanging plus and minus on every site). These operations commute since \(N\) is even and fix \(W\). The squared norm of the odd part is \((1-\cos^N(2\theta))/2\) by the binomial theorem, and its inner product with the swapped odd part is \(\sin^N(2\theta)/2\), since every odd string contributes \((\cos\theta\sin\theta)^N\). Cauchy–Schwarz gives
\[
 \langle W,U_\theta\rangle\le\sqrt{(1-\cos^N(2\theta)+\sin^N(2\theta))/8}.\qquad\text{(5)}
\]

Here are upper bounds, rounded up. In the fourth row put \(\delta=\pi/4-\theta\).

| range (radians) | endpoint contribution | (5) |
|---|---:|---:|
| \(0\le\theta\le.46\) | .135 | .359 |
| \(.46\le\theta\le.59\) | .090 | .402 |
| \(.59\le\theta\le.64\) | .029 | .436 |
| \(.64\le\theta\le\pi/4,\ \sqrt N\delta\ge.30\) | .017 | .481 |

For reproducibility, always use \(\sin^N\theta\le1/256\). In row one use \(\cos^N\theta\le(1+1.7^2/16)^{-8}\) since \((1+y/N)^N\) increases with integer \(N\) for \(y\ge0\) by the binomial expansion. In subsequent rows bound the cosine by \(.897,.832,.803\) respectively and take sixteenth powers. In (5) omit the negative term and use \(\sin(2\theta)\le.8,.926,.96\) in the first three rows. All the trigonometric roundings follow by the alternating Taylor bounds through degree eight for cosine and nine for sine at the corresponding endpoints. In the fourth row use \(\sin^N(2\theta)=\cos^N(2\delta)\le e^{-2N\delta^2}\le 1/1.18\), since \(\tan u\ge u\) gives \(\log\cos u\le-u^2/2\) on \([0,\pi/2)\).

One final cap around \(\pi/4\) needs a cancellation. At \(\theta=\pi/4\), the overlap of \(W\) with \(U_\theta\) equals the absolute contraction of the original odd part with the X-basis bra \((1,i)/\sqrt2\) on every site. Indeed the odd signs in (2) align after this phase choice, up to a common phase, and the original computational odd part is exactly the X odd part by §1. The computational bra entries are \(e^{\pm i\pi/4}/\sqrt2\). Therefore
\[
 \langle W,U_{\pi/4}\rangle=
 2^{-N}\left|\sum_{m=0}^{N/2-1}(-1)^m s(2m+1)\binom N{2m+1}\right|
 \le 2^{1-N}\binom N{N/2}<.393.
\]
In fact \(s(2m+1)\) is constant on successive blocks of even size \(D/4\), so every interval sum of the signed factors has modulus at most two by cancellation of full blocks. Expressing the unimodal binomial weights as integrals of indicators of superlevel intervals proves the bound. The central probability decreases with even \(N\), by consecutive ratio \((N+1)/(N+2)\), and \(2\binom{16}8/2^{16}<.393\).

For \(t=\sqrt N\delta<.30\), replace \(U_\theta\) in this inner product by \(V=(U_\theta+U_{\pi/2-\theta})/2\), using swap symmetry. Then
\[
 \|V-U_{\pi/4}\|^2=3/2+\tfrac12\cos^N(2\delta)-2\cos^N\delta\le t^4.
\]
Indeed \(\cos^N\delta\ge1-t^2/2\) by Bernoulli and \(\cos^N(2\delta)\le e^{-2t^2}\le1-2t^2+2t^4\). Thus \(G(w)\le .017+.393+.09/\sqrt2<1/2\) in the remaining cap (where \(\theta>.64\)). This completes the outer bound.

## 5. Estimates for the compact region

For \(0\le x\le1.7\) set \(p=bx,\ q=dx^3\) and
\[
 K(p,q)=\max_\alpha |1/2+p e^{i\alpha}-q e^{3i\alpha}|.
\]
We claim
\[
 G(w)\le
 \frac{K(p,q)+.103 x^5\sqrt{1/4-b^2-6d^2}+.0003}
 {(1+x^2/16)^8}.\qquad\text{(6)}
\]
For the tail of odd degrees from five on, group each pair of mirrored degrees under \(m\leftrightarrow N-m\). Write \(u_m=\sqrt{\binom Nm}(x/\sqrt N)^m\). For the pairs with smaller index \(m\ge5\) the sum of absolute contributions is
\[
 \sum_{5\le m<N/2,\ m\text{ odd}} v_m(u_m+u_{N-m}).
\]
The norm of the vector of these \(v_m\) is bounded by \(\sqrt{1/4-b^2-6d^2}\).
By \(\binom Nm/N^m\le1/m!\) and the geometric series with ratio \(x^4/42\), the sum of the squares \(u_m^2+u_{N-m}^2\) over these pairs is at most \(x^{10}/(120(1-x^4/42))\). The cross terms sum to at most \((2x/\sqrt N)^N/2\), by summing \(\binom Nm(x/\sqrt N)^N\) over all odd indices. So the sum of \((u_m+u_{N-m})^2\) is at most
\[
 x^{10}\left(\frac1{120(1-1.7^4/42)}+\frac{1.7^6}{2^{17}}\right)<.103^2 x^{10}
\]
for \(x>0\), with the weak bound also at zero. Cauchy–Schwarz proves the claimed estimate for these pairs.

The unpaired high degrees \(N-3,N-1\) and the endpoint of degree \(N\) together contribute at most
\[
 \tfrac12\left(\sqrt{\binom N3}(.425)^{N-3}+\sqrt N(.425)^{N-1}+(.425)^N\right)<.0003.
\]
Indeed \(x/\sqrt N\le.425\), and each summand decreases from \(N=16\) since the ratio on increasing \(N\) by one is at most \(.425\sqrt{17/14}\). This proves (6) by the denominator comparison in §4.

For the lower bound take any real \(0\le t\le.75\) and \(y=t^2/2\). We have
\[
 M_N\ge \max\{1/2,\ (1/2+bt-dt^3-.008t^7)(1-y+y^2/2-y^3/6)\}.\qquad\text{(7)}
\]
Indeed the degree-five and degree-\(N\) terms are nonnegative. By (4) the terms from odd degree seven onward total at most \(t^7/(2\sqrt{7!}(1-.75^2/\sqrt{72}))<.008t^7\) for \(t>0\). The retained numerator is positive by the parameter ranges. The inverse normalization is at least \(e^{-y}\), bounded below by its cubic Taylor polynomial.

## 6. Certified exclusion of \(R\le x\le1.7\)

**Box lemma.** For each of the six rows of Theorem 2, throughout the closed box
\[
 R\le x\le1.7,\quad 0\le b\le1/2,\quad d_{\min}\le d\le d_{\max}
\]
subject to \(b^2+6d^2\le1/4\), the right side of (6) is strictly smaller than the right side of (7) for some \(t\in[0,.75]\).

Here is the computation proving this lemma. [checks/boxes.py](checks/boxes.py) is the full integer subdivision algorithm. No approximation of trigonometric functions, optimization oracle or floating-point arithmetic is required.

For a subbox write \(x_0,x_1\) for the left and right endpoints and similarly for \(b,d\). Discard if \(E=1/4-b_0^2-6d_0^2<0\). Use (7) at \(b_0,d_1\) for a common lower bound \(L\). A sufficient test for the entire subbox is
\[
 K(p,q)< L(1+x_0^2/16)^8-.103 x_1^5\sqrt E-.0003\qquad\text{(8)}
\]
at the four corners of
\([b_0x_0,b_1x_1]\times[d_0x_0^3,d_1x_1^3]\).
Indeed \(K\) is convex as a maximum of norms of affine functions. All other replacements are monotone in the required direction.

To evaluate \(K^2\), set \(u=\cos\alpha\). The squared modulus is the cubic
\[
 f(u)=1/4+(p+q)^2+(p+3q)u-4pqu^2-4qu^3.
\]
It suffices to maximize on \([0,1]\). On \([-1,0]\) the maximum is at an endpoint since the derivative is a downward quadratic nonnegative at zero (or constant). At \(-1\) the modulus \(|1/2-p+q|\) is at most \(1/2+p/2+q\) since \(0\le p\le.85\). This latter value is the real part at \(u=1/2\). On \([0,1]\), \(f\) is concave. If \(f'(1)\ge0\) take \(f(1)\), otherwise use the unique interior zero of \(f'\).

The code represents box endpoints in units \(1/S\), \(S=10^4\), and modulus bounds in units \(1/V\), \(V=S^4\). The candidate \(t=i/S\) in `lower` is chosen near the nonnegative solution of \(t/2+(b_0+3d_1)t^2=b_0\). Only its range and (7) are used. In `peak` write \(V^2 f=C+Lu-Hu^2-Ku^3\) with integer coefficients (local variable names). In the interior case,
\[
 j=\left\lfloor\frac{V\sqrt{H^2+3KL}-VH}{3K}\right\rfloor
\]
is computed by integer square root, so the maximizer is in \([j/V,(j+1)/V]\). Upper-bound the positive linear term at the right endpoint and the subtracted terms at the left. For any nonnegative rational upper bound \(U\) so obtained, \(\lfloor\sqrt{\lfloor U\rfloor}\rfloor+1\) bounds \(V K(p,q)\) from above. The tail is rounded up, and the lower bound times the minimum denominator rounded down. On failure of the strict comparison, bisect a longest side at an interior grid point and prove both closed subboxes. The program aborts if it cannot subdivide. In table order the successful leaf counts including discarded boxes are
\[
 1869,\quad325,\quad553,\quad1189,\quad1423,\quad1279
 \qquad(6638\text{ total}).
\]
Thus no global maximum can lie in the specified annulus. The reduction to three bounded variables is uniform in \(D,N\).

There is also an [independent rational verification](checks/read.py) of the [subdivision and witnesses](checks/tree.txt). It bounds the cubic on all of \([-1,1]\) by recursively splitting its Bernstein representation. The reader verifies the four inequalities (8) at each retained leaf, using exact squaring to handle the radical. See [checks/README.md](checks/README.md) for the verification identities, including the sign conditions for squaring, and the reproduction command.

## 7. Real critical point and uniqueness

It remains to maximize inside \(x<R\) in the reduced disk. At a maximum, \(Q(w)\ne0\), and stationarity of \(|Q(w)|^2/(1+|w|^2/N)^N\) in the two real coordinates gives
\[
 (1+|w|^2/N)Q'(w)-\bar w Q(w)=0.\qquad\text{(9)}
\]
This follows by applying \((\partial_{\Re w}-i\partial_{\Im w})/2\) and canceling \(\overline{Q(w)}\) and the normalization. Suppose \(w=xe^{i\alpha}\) is nonreal. Divide the imaginary part of (9) by \(\Im w\). The constant contributes \(1/2\), the linear term zero, and each monomial \(q_m w^m\) of degree \(m\ge2\) contributes
\[
 q_m [m-(1-m/N)x^2]x^{m-2}\frac{\sin((m-1)\alpha)}{\sin\alpha}.
\]
In particular the cubic and quintic terms together are
\[
 -A u+B u(2u^2-1),\qquad u=\cos\alpha,
\]
where
\[
 0\le A=2dx[3-(1-3/N)x^2]\le A_0=2d_{\max}R(3-13R^2/16),
 \qquad
 0\le B=4ex^3[5-(1-5/N)x^2]\le B_0=.92R^3.
\]
The bound for \(A\) uses monotonicity of \(x(3-13x^2/16)\) up to .75.

The sum of the absolute contributions of the remaining terms is at most \(T=.34 R^5+.0001\). Indeed, \(|\sin(j\alpha)|\le j|\sin\alpha|\) by induction. Bound the higher odd terms by the series with terms
\(m(m-1)x^{m-2}/(2\sqrt{m!})\) starting at seven. Consecutive ratios are at most \((72/42)(.75)^2/\sqrt{72}<.114\), by bounding the decreasing factors \((m+2)/m, (m+1)/(m-1),1/\sqrt{(m+2)(m+1)}\) at \(m=7\). The series sum is at most \(.34x^5\). The degree \(N\) term is at most \((N-1)(.75/4)^{N-2}/2<.0001\), decreasing from \(N=16\).

For \(u\le0\) the loss from the cubic and quintic is at most \(B_0\). For \(u\ge1/\sqrt2\) it is at most \(A_0\). In between use \(1/\sqrt2<.708\) and \(\max_{0\le u\le1/\sqrt2}u(1-2u^2)=2/(3\sqrt6)<.273\). In table order, direct rational substitution gives the following strict upper bounds for
\(T+\max\{B_0,A_0,.708A_0+.273B_0\}\):
\[
 .482,\quad .493,\quad .490,\quad .494,\quad .495,\quad .497.
\]
Thus the imaginary part after division is positive, excluding every nonreal maximum in this disk.

For \(0<x\le R\), \(Q(-x)>0\) since
\(1/2-.5x-.046x^5-.008x^7>0\). Moreover
\[
 Q(-x)\le1/2+.205x^3+.008x^7+(x/4)^{16}/2<1/2+x^2/4
 \le (1+x^2/N)^{N/2}/2 .
\]
Both estimates use (4) and the tail in (7). The origin is also suboptimal by §1. Hence a positive real maximizer exists in \((0,R)\), with \(Q>0\) there by (7)'s numerator estimate. It solves \(H(t)=0\).

In fact \(H\) is strictly decreasing on \([0,.75]\). In \(H'\) the constant coefficient of \(Q\) contributes \(-1/2\) and the linear and cubic coefficients contribute nonpositively, since a monomial of degree \(m\ge1\) contributes
\[
 q_m [m(m-1)-(m+1)(1-m/N)t^2]t^{m-2}
\]
(with the continuous interpretation at zero). For \(m\ge5\) the bracket is between zero and \(m(m-1)\). The total from these degrees, including the endpoint, is bounded above by \(.92(.75)^3+.34(.75)^5+.0001<1/2\) as before. This proves uniqueness, the root prescription and the claimed symmetric rays.

## 8. Comparison to the proposed Y bound

At \(0<t=t_*<.75\), dropping the negative cubic gives
\[
 Q(t)\le1/2+bt+.046t^5+.008t^7+(t/4)^{16}/2
 <1/2+bt+(7/128)t^4.
\]
The last inequality follows by dividing the last three terms by \(t^4\) and setting \(t=.75\). Half the normalization is at least \(1/2+t^2/4+(N-2)t^4/(16N)\), with fourth coefficient at least \(7/128\). Subtracting and using \(M_N>1/2\) gives
\[
 M_N-1/2<bt-t^2/4\le b^2=NB_N^2.\qquad\text{(10)}
\]

For clarity, [Eq. (29)](https://arxiv.org/pdf/2302.01695#page=10) and its paired form are
\[
 \lambda_N=\frac2D\sum_{1\le j<D,\ j\text{ odd}}
 \mathrm{sgn}(\cos(ja))\frac{\cos^N(\pi/4-ja)}{|\cos(2ja)|}
 =\sum_{j\in J,\ j<D/4}\frac{4(c_j^N-s_j^N)}{D\sin(2ja)} .
\]
Indeed group the four indices \(D/4\pm j,3D/4\pm j\) for each index in the latter sum. Their denominators agree and the negative pair has powers \(s_j^N\) since \(N\) is even. This is the same regrouping as in [the X proof](base/proof.md). All differences are positive. Write \(W_1=4/(D\sin(2a))\). Thus
\(\lambda_N\ge W_1 c^N(1-\tan^N a)>.99W_1c^N\)
since \(a\le\pi/16\) and \(\tan a<1/4\) by \(\sin a\le a,\ c\ge1-a^2/2\).

If \(s=Na^2\le1\), Bernoulli gives \(c^N\ge1-s/2\ge1/2\). Since \(W_1\ge2/\pi\), this proves \(\lambda_N>1/4\ge b^2\). If \(s\ge1\), integrate \(\tan u\ge u\) from \(a\) to \(ja\). Consecutive odd squares differ by at least eight, so
\[
 \sum_{j\in J}(c_j/c)^{N-2}\le
 \sum_{j\in J} e^{-(N-2)(j^2-1)a^2/2}
 \le(1-e^{-7/2})^{-1}<1.04.
\]
Here \(N-2\ge7N/8\). Consequently
\[
 \frac{b^2}{W_1c^N}\le
 1.04^2\frac{N\sin(2a)}D c^{N-4}
 \le1.04^2\frac2\pi s e^{-3s/8}
 \le1.04^2\frac{16}{3\pi\exp(1)}<.99,
\]
using \(N-4\ge3N/4\) and the elementary maximum at \(s=8/3\). This finishes (3). For fixed \(D\), the paired expression also gives \(\lambda_N\sim W_1c^N\). The improvement over the source estimate can thus be measured by
\[
 \frac{3/4-E_G}{\lambda_N+\lambda_N^2}
 \sim N W_1\tan^2(a)\,c^N\longrightarrow0.
\]

## 9. Uniform second term

As a consequence of Theorem 2, the leading equivalent even holds along varying \(r\ge4\) provided \(s=Na^2\to\infty\). More precisely, write
\[
 q=\sqrt N A c^N=\frac{2\sqrt N}D c^{N-2},\qquad u=N\tan^2 a.
\]
Then in this joint limit
\[
 \boxed{M_N=\tfrac12+q^2-\big(\tfrac43+o(1)\big)u q^4,\qquad
 t_*=2q-(4+o(1))u q^3.}\qquad\text{(11)}
\]
In particular the proposed leading correction eventually overestimates the gain at each fixed \(r\). This corollary uses the certificate. The equivalent at fixed \(r\) in Theorem 1 does not.

To prove (11), first \(s\le u\le s/c^2\) and \(e^{-a^2}\le1-a^2/2\le c\le e^{-a^2/2}\), using \(a^2<1\) and the quadratic Taylor upper bound for the exponential at a negative argument. Thus
\[
 \frac{4s}{\pi^2}e^{-2s}\le q^2\le \frac{4s}{\pi^2}e^{-7s/8}.
\]
The geometric tail bound in §8 gives \(b/q=1+O(e^{-7s/2})\), whence \(b=q+o(u q^3)\) and \(u b^2\to0\). From (2),
\[
 \frac d b=\frac{(N-1)(N-2)}{6N}\tan^2 a
 \frac{\sum_{j\in J}(c_j/c)^{N-4}(s_j/\sin a)^2}
 {\sum_{j\in J}(c_j/c)^{N-2}}\sim \frac u6.
\]
Indeed \(|s_j|\le j\sin a\), and the numerator tail for \(j=2m+1\ge3\) is bounded by \(\sum_{m\ge1}(2m+1)^2 e^{-3ms}=o(1)\) by the same integral estimate and \(N-4\ge3N/4\).

Put \(t=t_*\). From (10), \(0<t<4b\). The stationarity polynomial gives
\[
 0=b-t/2-(1-1/N)bt^2-[3-(1-3/N)t^2]dt^2+O(t^4).
\]
The bound is uniform by (4), since \(\sum_{m\ge5}m/\sqrt{m!}\) converges and the last endpoint contributes \(Nt^{N-1}/(2N^{N/2})\). Thus \(t=2b+O(u b^3)\sim2b\), then \(2b-t\sim 24d b^2\sim4u b^3\), proving the displacement formula. Finally the inverse normalization equals \(1-t^2/2+O(t^4)\) uniformly by Taylor expansion in \(t^2\). Multiplication gives
\[
 M_N-1/2=b^2-(t-2b)^2/4-dt^3+O(b^4).
\]
The squared displacement is \(O(u^2 b^6)=o(u b^4)\), and \(dt^3\sim(4/3)u b^4\). Replacing \(b\) by \(q\) proves (11).
