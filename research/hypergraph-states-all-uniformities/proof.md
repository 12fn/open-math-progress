# A residue formula for the product norm of complete uniform hypergraph states

## 1. The answer

Fix \(k\ge2\). Write \(D=2^r\) for the least such power strictly greater than \(k\), \(h=D/2\), \(\theta=\pi/D\), \(\zeta=e^{2i\theta}\) and \(\rho=\cos\theta\). Put
\[
 s(t)=(-1)^{\binom tk},\quad c_j=\frac1D\sum_{t=0}^{D-1}s(t)\zeta^{-jt},
 \qquad C=\max_{0\le j<D}|c_j|.
\]
Write \(M_N\) for the maximum absolute overlap of
\(H_N=2^{-N/2}\sum_{x\in\{0,1\}^N}s(|x|)|x\rangle\)
with a tensor product of \(N\) separately chosen complex unit vectors in \(\mathbb C^2\). Here \(|x|\) counts ones. All limits below are along one fixed class of \(N\bmod 2D\). In particular expressions involving trigonometric functions of \(N\) in the rule are constants on the class.

**Theorem.** For \(k=2\), \(M_N=C=1/\sqrt2\) for every \(N\ge2\). For **every** \(k>2\) and every class,
\[
                     M_N-C\sim aN^b\lambda^N.
\qquad\text{(1)}
\]
There are no other eventual plateaus. Use the following two cases.

* **At least two set bits.** Let \(w\) count the ones in the binary expansion of \(k\). Let \(F\) consist of the bit values \(1,2,4,\ldots,h\) absent from \(k\). Define
\[
 p=2^{1-w},\quad C=1-p,\quad R=p\prod_{f\in F}\cos(f\theta),\qquad
 x=(N-k+1)\theta.
\]
  Set \(v=\cos x\) except that for \(k=h+1\) use \(v=|\cos x|\). An empty product is one.

| Condition | \(a\) | \(b\) | \(\lambda\) |
|---|---:|---:|---:|
| \(v\ne0\) | \(2Rv\) | 0 | \(\rho\) |
| \(v=0\) | \(2R^2\tan^2\theta/C\) | 1 | \(\rho^2\) |

* **A power of two \(k=h\ge4\).** Put
\[
 C=\frac{2}{D\sin\theta},\quad m=\frac{\sin\theta}{\sin(3\theta)},
 \qquad y=2(N+1)\theta,\quad t=\cos(2\theta).
\]

| Condition | \(a\) | \(b\) | \(\lambda\) |
|---|---:|---:|---:|
| \(\cos y\ne0\) | \(-C(1-m)\cos y\) | 0 | \(t\) |
| \(\cos y=0\) | \(C(1-m)^2\tan^2(2\theta)/2\) | 1 | \(t^2\) |

Here \(0<m<1\), and \(R>0\) in the preceding case because \(h\notin F\). All the numbers are algebraic by roots of unity. The zero tests are simply \(N-k+1\equiv h\bmod D\) and \(2(N+1)\equiv h\bmod D\), respectively. Thus the rule is finite even without any general algorithm for real algebraic numbers.

The proof first gives a general procedure valid also for arbitrary fixed periodic algebraic phases of period \(D\). The binary sign pattern then makes the procedure explicit. The localization strategy is from [TARGET.md](TARGET.md) and [the Y case](base/proof.md). For background see [Nöller, Gühne and Gachechiladze, pp. 9–11](https://arxiv.org/pdf/2302.01695#page=9).

## 2. Product reduction and Fourier rays

A common bra on every site suffices. Here is a proof of the needed part of the [complex symmetric product theorem](https://arxiv.org/abs/0905.4822), following the argument in [the Y case, §1](base/proof.md). View contraction with the state as a complex symmetric multilinear form in the bra coordinates. Among maximizing tuples choose one maximizing the sum of the squared absolute inner products of all unordered pairs of unit factors. Both maxima exist by compactness. For any noncollinear pair \(u,v\), freeze the other factors, leaving a symmetric bilinear form \(T\). Define
\[
 p_\pm=\|u\pm v\|^2/4,\qquad w_\pm=(u\pm v)/\|u\pm v\|.
\]
Both weights are positive and add to one. Polarization gives
\(T(u,v)=p_+T(w_+,w_+)-p_-T(w_-,w_-)\).
Taking absolute values forces both diagonal pairs to attain the maximum. In the weighted average over these two replacements, the contribution to the auxiliary sum from the two factors against any third factor stays unchanged by the parallelogram identity. The pair's own contribution strictly increases to one. Some replacement therefore contradicts the auxiliary maximum. All selected factors are collinear, and their phases have no effect on the modulus.

Over \(\mathbb F_2\), \((1+X)^t\) is the product of \(1+X^{2^i}\) over the set bits of \(t\), by repeated squaring. By uniqueness of binary expansion the coefficient at \(X^k\) is one exactly when every set bit of \(k\) is present in \(t\). In particular the sign depends only on \(t\bmod D\). By summing the finite geometric series of roots of unity, \(s(t)=\sum_j c_j\zeta^{jt}\), whence
\[
              H_N=\sum_{j\bmod D} c_j u_j^{\otimes N},
              \qquad u_j=(1,\zeta^j)/\sqrt2 .
\qquad\text{(2)}
\]
These are distinct one-site rays. Their pairwise inner products have moduli at most \(\rho<1\) for different indices. The argument through §4 uses only (2) with fixed nonzero coefficient vector and \(D\) a power of two at least four.

## 3. A peak estimate with an error proportional to the squared slope

Let \(L=\sum_j|c_j|\), \(J=\{j:|c_j|=C\}\) and \(g=C-\max_{j\notin J}|c_j|\), taking the submaximum to be zero for an empty set. In particular \(C,g>0\). Write \(q=\sqrt{(1+\rho)/2}<1\). For clarity, the following sufficient conditions hold for all sufficiently large \(N\):
\[
 N\ge2,\qquad 2Lq^N<\min(g,C/(4N^2)),\qquad E:=16L\rho^N\le C/(64N).
\qquad\text{(3)}
\]
These cutoffs are effective. For each comparison of \(N^d b^N\) with a positive constant for \(0<b<1\), increase \(N\) until the inequality holds and the consecutive ratio \(b(1+1/N)^d\) is below one. The ratio stays below one thereafter.

**Localization.** At any unit bra, the two largest moduli of its evaluations on the \(u_j\) have smaller member at most \(q\). In fact for any two rays the sum of the two squared moduli is bounded by \(1+\rho\). The sum of their rank-one projections has largest eigenvalue \(1+|\langle u_i,u_j\rangle|\), as seen from their two-column Gram matrix. Testing a ray in \(J\) gives overlap at least \(C-L\rho^N\). If a maximizing common bra has largest one-site modulus \(w_0\) at \(j\), then
\[
 C-L\rho^N\le |c_j|w_0^N+Lq^N.
\]
By (3), \(j\in J\) and \(w_0^2\ge w_0^N>1-1/(4N^2)\).

At \(j\in J\) use the unit bra
\[
 \frac{u_j^*+z u_{j+h}^*}{\sqrt{1+|z|^2}},\qquad z\in\mathbb C.
\]
The two kets are orthonormal. Up to phase this covers every bra with nonzero evaluation on \(u_j\). For the maximizing bra above, \(|z|^2=w_0^{-2}-1<1/N^2\). Consequently \(M_N\) is the largest of the maxima \(M_{j,N}\) on the **closed** disks \(|z|\le1/N\), \(j\in J\).

**Local data.** With indices read modulo \(D\), define
\[
 \alpha_d=\frac{1+\zeta^d}2=e^{id\theta}\cos(d\theta),\qquad
 \beta_d=\frac{1-\zeta^d}2=-i e^{id\theta}\sin(d\theta),
\]
\[
 P(z)=\sum_d c_{j+d}(\alpha_d+\beta_d z)^N,\quad
 A=P(0),\quad B=P'(0)/N,\quad S(z)=\frac{|P(z)|^2}{(1+|z|^2)^N}.
\]
Here and below \(A,B,P,S\) depend on \(j,N\). We maximize \(S\) to get \(M_{j,N}^2\). Throughout the disk,
\[
 |P-c_j|\le E,\qquad |P'|\le NE,\qquad |P''|\le N^2E.
\qquad\text{(4)}
\]
Indeed the term \(d=0\) is constant and all other bases have modulus at most \(\rho+1/N\). For \(0\le l\le2\),
\((\rho+1/N)^{N-l}\le\rho^N\rho^{-l}\exp(1/\rho)\le16\rho^N\)
using \(\rho\ge1/\sqrt2\). Differentiate term by term and use \(|\beta_d|\le1\).

There is a unique maximum on each disk. Along any real unit direction in the plane, the second derivative of \(\log|P|\) is bounded above by
\[
 N^2\left(\frac E{C-E}+\frac{E^2}{(C-E)^2}\right)<N/8
\]
by differentiating \(P'/P\) and using (3)–(4). The least directional second derivative of \((N/2)\log(1+|z|^2)\) is \(N(1-|z|^2)/(1+|z|^2)^2\ge 12N/25\) since \(|z|\le1/2\). Thus \(\tfrac12\log S\) is strictly concave. The following quantitative bound shows that the maximum is interior.

**Quadratic comparison.** Set \(u=|A|^2,\ v=|B|^2,\ T=NE(C+2E)\). By (3)–(4),
\[
 u\ge(C-E)^2,\quad v\le E^2,\quad 2Nv\le T\le u/2 .
\]
Taylor's theorem along the segment from zero, applied to \(|P|^2\), gives
\[
 \left||P(z)|^2-u-2N\Re(\overline A Bz)\right|\le NT |z|^2.
\qquad\text{(5)}
\]
Indeed half the absolute directional second derivative is at most
\(|P'|^2+|P||P''|\le NT\). Put \(r_z=|z|\). Wherever \(S(z)\ge u\), use \((1+r_z^2)^N\ge1+Nr_z^2\) to obtain
\[
 0\le S(z)-u\le N\{2\sqrt{uv}\,r_z-(u-T)r_z^2\}.
\qquad\text{(6)}
\]
For the upper bound, multiply \(S-u\) by the denominator, which can only increase this nonnegative quantity, and use (5). Thus \(r_z\le 4|B|/|A|<1/N\) at every maximum. If \(B=0\) the center is the exact optimizer. Completing the square in (6) bounds the gain by \(Nuv/(u-T)\).

In the opposite direction test \(z=\overline{B/A}\), in the disk by (3)–(4). Then \(r_z^2=v/u\), \(\Re(\overline A Bz)=v\). The numerator is at least \(u+2Nv-NTv/u>0\) by (5), and \((1+v/u)^{-N}\ge1-Nv/u\) by convexity. Hence the gain is at least
\[
 (1-Nv/u)(u+2Nv-NTv/u)-u
 \ \ge\ Nv(1-T/u-2Nv/u).
\]
Together with \(2Nv\le T\le u/2\) this proves
\[
 \boxed{\left|M_{j,N}^2-u-Nv\right|\le 2NvT/u.}\qquad\text{(7)}
\]
In particular the error is \(O_D(N^2\rho^N|B|^2)\) for the sign problem. Here the constants may be taken to depend on \(D\) alone since only finitely many \(k\) have that \(D\). The estimate uses no lower bound on a nonzero slope.

## 4. A terminating rule even before simplifying the coefficients

Choose a residue \(n\bmod 2D\). Write \(t_d=\cos(d\theta)>0\) for \(-h<d<h\). The antipodal term \(d=h\) contributes zero to \(A,B\) for \(N\ge2\). Thus
\[
 A=\sum_{-h<d<h} c_{j+d}e^{ind\theta}t_d^N,\qquad
 B=\sum_{-h<d<h}(-i\tan(d\theta))c_{j+d}e^{ind\theta}t_d^N .
\qquad\text{(8)}
\]
For each \(j\in J\) expand \(U=|A|^2-C^2\) and \(V=|B|^2\). Group by the positive base \(t_dt_e\), summing coefficients exactly, and discard zero totals. The constant base cancels in \(U\) and is absent in \(V\). Both lists are finite with real algebraic coefficients. For example all comparisons in these lists for the sign problem can use the basis \(1,\xi,\ldots,\xi^{D-1}\) with \(\xi=e^{i\theta}\). Indeed \(\xi^D=-1\) and \((X+1)^D+1\) is Eisenstein at 2, since in characteristic two the middle terms vanish. Field inversion is polynomial Euclidean division with Bézout coefficients. After exact zero testing, refine rational intervals for nonzero real differences until they exclude zero. Nested positive half-angle square roots suffice to enclose the embedding. For general algebraic coefficients the same operations are available by real algebraic arithmetic.

* If the two lists are empty, (7) gives \(M_{j,N}=C\) for all sufficiently large \(N\) in the class.
* Otherwise take the largest surviving base \(\lambda\) across both lists. If it occurs in \(V\), use its coefficient \(d_*\) there and \(b=1\), including when \(U\) has the same base. Otherwise use its coefficient \(d_*\) in \(U\) and \(b=0\).

This gives
\[
 M_{j,N}^2-C^2\sim d_*N^b\lambda^N .
\]
Indeed a nonempty \(V\) has positive leading coefficient by nonnegativity, and its contribution \(NV\) has relative error at most \(2T/u=o(1)\). A larger base dominates any fixed power of \(N\) times a smaller base. At equal base the factor \(N\) decides the comparison. This argument also covers an identically zero slope.

To maximize, a positive leading coefficient beats an exact zero, which beats any negative one. Among positive corrections take the lexicographically largest \((\lambda,b,d_*)\). Among negatives take the smallest \((\lambda,b)\) and then the largest \(d_*\). Equal triples have the same equivalent, and the maximum of finitely many quantities with that equivalent has it too, for either sign. No comparison of further terms is needed for the value in (1). For a nonzero outcome divide \(d_*\) by \(2C\), since \(M_N+C\to2C\). All these operations terminate.

**A structural test for a plateau.** For any coefficient vector in (2), the only way both lists can be empty at one center on one residue is that every nonzero coefficient lies at \(j,j+h\). To see this, combine equal bases in \(A\) from (8). If any nonconstant term remains, let \(t_*\) be its smallest base. The coefficient of \(t_*^2\) in \(U\) is then the squared modulus of its coefficient, strictly positive since no other pair has product that small. Thus \(A\) must be constant. The same smallest-base argument makes \(B\) identically zero if \(V\) is empty. At every \(1\le d<h\), the pair with differences \(d,-d\) must therefore have both zero sum (from \(A\)) and zero difference (from \(B\), after division by \(-i\tan(d\theta)\)). Both coefficients vanish. Conversely for support in an antipodal pair, the orthogonal-coordinate estimate of §7 works even with unequal moduli. It gives \(M_N=C\) for all \(N\ge2\). In particular even for periodic phases, eventual equality on one class implies equality on all classes from length two.

## 5. The Fourier coefficients and the possible centers

Use \(w,F,p\) from §1, also allowing \(w=1\). The residues of negative sign are exactly
\(k+\sum_{f\in F'} f\) over all subsets \(F'\subseteq F\). Thus
\[
 c_j=\mathbf{1}_{j\equiv0\bmod D}
 -\frac2D\zeta^{-jk}\prod_{f\in F}(1+\zeta^{-jf})
 =\mathbf{1}_{j\equiv0\bmod D}
 -p\,e^{-ij(D+k-1)\theta}\prod_{f\in F}\cos(jf\theta).
\qquad\text{(9)}
\]
Indeed \(\sum_{f\in F}f=D-1-k\) and \(2^{1+|F|}/D=p\). In particular \(c_{-j}=\overline{c_j}\), \(c_0=1-p\), \(c_1=Re^{-i(k-1)\theta}\).

For \(w\ge3\), \(1-p>p\) so \(J=\{0\}\). For \(w=2\), \(1-p=p=1/2\), and a nonzero \(j\) ties precisely if \(D\mid jf\) for every \(f\in F\). If \(k\ne h+1\), then \(1\in F\), so \(J=\{0\}\). If \(k=h+1\) and \(D\ge8\), the smallest absent bit is 2 and \(J=\{0,h\}\). For \(k=3\), \(F\) is empty and all four indices tie.

For \(w=1\) the signs are positive on the first half-period and negative on the second. A geometric sum gives
\[
 c_j=0\quad(j\text{ even}),\qquad
 c_j=\frac{4}{D(1-\zeta^{-j})}=\frac{-2i e^{ij\theta}}{D\sin(j\theta)}
 \quad(j\text{ odd}).
\qquad\text{(10)}
\]
Thus \(J=\{1,-1\}\) and \(C=2/(D\sin\theta)\), including \(D=4\).

## 6. At least two set bits

At \(j=0\), conjugate terms in (8) pair up. Both \(A_0,B_0\) are real and
\[
 A_0=C+2R\cos x\,\rho^N+O_D(t_2^N),\qquad
 B_0=2R\tan\theta\sin x\,\rho^N+O_D(t_2^N),
\qquad\text{(11)}
\]
where \(t_2=\cos(2\theta)\) is taken as zero at \(D=4\). This follows by retaining \(d=\pm1\), since the next possible modulus is \(t_2\). In particular \(0\le t_2<\rho^2\).

If \(\cos x\ne0\), (7) gives \(M_{0,N}-C\sim2R\cos x\,\rho^N\). This equivalent can be negative. If \(\cos x=0\), then \(A_0^2-C^2=O_D(t_2^N)\) and
\[
 M_{0,N}-C\sim\frac{2R^2\tan^2\theta}{C}N\rho^{2N}.
\]
The derivative also admits an exact zero test for large \(N\). If \(\sin x=0\), every \(c_de^{iNd\theta}\) is real by (9), and the terms in \(B_0\) cancel in pairs. Otherwise (11) is eventually nonzero. In the former case \(M_{0,N}=|A_0|\) exactly for (3).

It remains to resolve ties when \(k=h+1\). All negative signs then occur at odd weights. Thus \(s(t)(-1)^t=1+(-1)^t-s(t)\), giving
\[
 c_{h+d}=\mathbf{1}_{d=0}+\mathbf{1}_{d=h}-c_d,\qquad
 A_h=1-A_0,\qquad B_h=-B_0 ,
\qquad\text{(12)}
\]
with the indicators modulo \(D\). Hence for \(\cos x\ne0\) the larger peak is eventually at the disk of \(0\) if \(\cos x>0\) and of \(h\) if \(\cos x<0\). This explains the absolute value in §1. For \(\cos x=0\) the two positive corrections agree. In fact the disks have equal peak values. Here \(N\equiv0\bmod D\). The negative residues are the odd residues above \(h\), so \(s(N-t)=(-1)^t s(t)\). The single-site unitary \(Y\) given by \(Y|0\rangle=i|1\rangle,\ Y|1\rangle=-i|0\rangle\) satisfies \(Y^{\otimes N}H_N=H_N\), since \(4\mid N\). It exchanges the two center rays and therefore the two disks, each defined by a lower bound on the absolute one-site inner product with its center.

**The other two centers at three.** For \(k=3\), \(D=4\), \(c_1=-i/2\), \(c_{-1}=i/2\), and \(c_0=c_2=1/2\). At \(j=1\), (8) gives
\[
 A_1=-i/2+\cos(N\theta)\rho^N,\qquad B_1=\sin(N\theta)\rho^N .
\]
At \(-1\) the peak is equal by complex conjugation of the real state. If \(\cos x=\sin(N\theta)\ne0\), these two gains are \(O(N\rho^{2N})\) by (7), below the positive order \(\rho^N\) at the better of \(0,h\). If \(\sin(N\theta)=0\), their slopes vanish and their squared gains over \(C^2\) are \(\rho^{2N}\), below the order \(N\rho^{2N}\) at \(0,h\). This settles all ties in the first table.

## 7. Powers of two

At two, (10) leaves just two orthogonal rays of equal coefficient modulus \(C=1/\sqrt2\). In this basis a common unit bra has coordinates \(a_1,a_2\) and the absolute overlap is at most \(C(|a_1|^N+|a_2|^N)\le C\) for \(N\ge2\). Either ray attains equality. Section 2 transfers this bound to all products.

Suppose \(D\ge8\). The disks of \(1,-1\) have equal maxima by complex conjugation. At \(j=1\) the nearest active neighbors have \(d=\pm2\), with
\[
 \frac{c_{-1}}{c_1}=-e^{-2i\theta},\qquad
 \frac{c_3}{c_1}=m e^{2i\theta}.
\]
Use \(t,y,m\) from §1 and \(t_4=\cos(4\theta)\), so \(0\le t_4<t^2\). By (8) and (10),
\[
 \frac{A_1}{c_1}=1+(m e^{iy}-e^{-iy})t^N+O_D(t_4^N),\qquad
 \frac{B_1}{c_1}=-i\tan(2\theta)(m e^{iy}+e^{-iy})t^N+O_D(t_4^N).
\qquad\text{(13)}
\]
In particular the leading slope is nonzero, since \(m<1\). The radial part of the first perturbation is \(-(1-m)\cos y\). When this is nonzero, \(|A_1|^2-C^2\) has leading coefficient \(-2C^2(1-m)\cos y\) at \(t^N\), and the slope gain is smaller. When \(\cos y=0\), the first perturbation is purely imaginary. Its square contributes at order \(t^{2N}\), while
\[
 N|B_1|^2\sim NC^2(1-m)^2\tan^2(2\theta)t^{2N}
\]
since \(e^{-iy}=-e^{iy}\). Thus (7) gives exactly the second table after division by \(2C\). This completes the theorem.

**Optimizer consequence.** For each fixed non-power of two, a real common factor suffices for all sufficiently large \(N\). Indeed the winning disks have real centers \(u_0,u_h\), and conjugation preserves each and its objective, so uniqueness forces the chart coordinate to be real. For \(k=h\ge4\) no real common factor suffices for large \(N\). The only winning disks shrink to the two distinct nonreal conjugate rays, each at positive distance from the compact set of real rays. Section 2 applied over the reals gives the same exclusion for arbitrary real factors.


## 8. Recovering the X endpoints and Y asymptotic

Take \(k=h+1\). For \(d\ne0,h\bmod D\), (12) and the sign pattern, or the sum over negative residues \(h+1,h+3,\dots,D-1\), give
\[
 c_d=0\quad(d\text{ even}),\qquad c_d=-\frac{2i}{D\sin(2d\theta)}
 \quad(d\text{ odd}).
\]
Indeed the negative-residue sum is \(\zeta^{-d(h+1)}\sum_{v=0}^{D/4-1}\zeta^{-2dv}\). Its geometric numerator is \(1-(-1)^d\), and its prefactor in \(c_d\) is \(-2/D\). Consequently \(R=2/(D\sin(2\theta))\).

* For \(N=D\ell+h\), \(x=\ell\pi\). Both \(B_0\) and \(B_h\) vanish by §6. By (8) and (12) the two center evaluations are \(1/2\pm(-1)^\ell\Delta_N\), respectively, where
\[
 \Delta_N=\frac4D\sum_{\substack{1\le d<h\\d\ {\rm odd}}}
 (-1)^{(d-1)/2}\frac{\cos^N(d\theta)}{\sin(2d\theta)}.
\]
  Indeed \(\sin(Nd\theta)=(-1)^\ell(-1)^{(d-1)/2}\) for these indices. The first term dominates eventually. Thus \(M_N=1/2+\Delta_N\) exactly for all large lengths in this class, at the all-plus endpoint for even \(\ell\) and all-minus for odd \(\ell\). For \(D\ge16\) the supplied [X theorem](base/base/proof.md) already extends this formula and endpoint choice to **every** \(\ell\ge1\). The large-length argument here needs no all-length bound.
* For \(N=D\ell\), \(A_0=A_h=1/2\) since all the odd-frequency pairs cancel there. Pairing in (8) gives
\[
 B_0=(-1)^{\ell+1}\frac2D\sum_{\substack{1\le d<h\\d\ {\rm odd}}}
 \cos^{N-2}(d\theta).
\]
  In particular
\[
 M_N-\tfrac12\sim
 N\left(\frac{4\tan\theta}{D\sin(2\theta)}\right)^2\cos^{2N}\theta ,
\]
  recovering [the Y equivalent](base/README.md). This holds also at \(D=4,8\).

For the geometric measure \(E_G=1-M_N^2\), any nonzero equivalent in (1) gives
\((1-C^2)-E_G\sim2CaN^b\lambda^N\).


## 9. A sharp uniform range when the uniformity varies

The fixed-\(k\) rule can be uniform over all the entries of the tables. Write
\[
 s_N=N\theta^2,\qquad
 Q(k,N)=\frac{M_N-C}{aN^b\lambda^N}\quad(k>2),
\]
evaluating the table at the actual \(k,N\). Logarithms are natural.

**Uniform theorem.** Let \(D\to\infty\) through powers of two. For any positive lower length cutoffs \(L_D\),
\[
 \sup_{\substack{h\le k<D\\ N\ge\max(k,L_D)}}|Q(k,N)-1|\ \longrightarrow\ 0
 \quad\Longleftrightarrow\quad
 \frac{\pi^2 L_D}{2D^2}-\log D-\log\log D\ \longrightarrow\ +\infty.
\qquad\text{(14)}
\]
The supremum ranges over integers. In fact, for \(k=h+1,\ N\equiv1\bmod 2D\) and fixed \(z\in\mathbb R\), if \(s_N/2-\log D-\log\log D\to z\) then
\[
 Q(k,N)\longrightarrow 1+\frac4{\pi^2}e^{-z}.
\qquad\text{(15)}
\]
We prove the uniform estimates next. All constants below are absolute.

### 9.1. Localization for \(s_N\to\infty\)

Use \(s=s_N\) throughout the proof of (14)–(15). We need bounds on sums over all the rays as they become dense.

There is an absolute gap between \(C\ge1/2\) and any smaller coefficient modulus. For \(w\ge3\) this follows from (9), and for powers of two from (10), where \(C\ge2/\pi\) and \(m=1/(3-4\sin^2\theta)<1/2\) for \(D\ge8\). For \(w=2\), consider \(0<j<D\) and take the unique bit value \(f_0\le h\) for which \(jf_0\) is an odd multiple of \(h\), given by \(f_0=h/2^{\nu_2(j)}\) where \(2^{\nu_2(j)}\) is the largest power of two dividing \(j\). If \(f_0\) is absent from \(k\), (9) gives zero. If it is present and equals 1, all missing bits give multiples of \(D\) after multiplication by \(j\), hence a tie. If it is present and \(f_0>1\), either \(f_0/2\) is absent or the two set bits must be \(h,h/2\) with \(f_0=h\). In the first case one factor in (9) has modulus \(\cos(\pi/4)\). In the second \(f_0/4\) is absent for \(D\ge8\), giving a factor bounded in modulus by \(\cos(\pi/8)\). This proves the gap.

For any unit bra, its squared moduli on the \(u_j\) are
\[
 \frac{1+\eta\cos(\phi-2j\theta)}{2}
\]
for a phase \(\phi\) and \(0\le\eta\le1\), by expanding in its two coordinates. Choose \(j\) nearest in phase, within \(\theta\) in circular distance. A ray at cyclic index distance \(d\ge1\) from \(j\) is at phase distance at least \((2d-1)\theta\) from \(\phi\). For phase distance \(\delta\le\pi/2\) the modulus is at most \(\cos(\delta/2)\le e^{-\delta^2/8}\), by integrating \(\tan t\ge t\). Beyond \(\pi/2\) the modulus is at most \(1/\sqrt2\). Hence the other terms in (2) have total contribution bounded by
\[
 2\sum_{d\ge1}e^{-s(2d-1)^2/8}+D\,2^{-N/2}=o(1).
\]
Here \(|c_j|\le1\), the series is bounded by a geometric tail, and \(N=sD^2/\pi^2\). Testing a ray in \(J\) gives \(C-o(1)\). Thus at a maximizing common bra the nearest index lies in \(J\), and its modulus to the \(N\)-th power tends to one. In the chart of that index \((1+|z|^2)^{N/2}=1+o(1)\), so \(N|z|^2=o(1)\). In this section we can take the maximum over disks of radius \(1/\sqrt N\). Denote these local maxima by \(\widehat M_{j,N}\).

Here is the analogue of (7) on these disks. For an off-center term at distance \(d\) put \(u_d=d\theta\in[\theta,\pi/2]\). On the disk,
\[
 |\alpha_{\pm d}+\beta_{\pm d}z|\le\cos u_d+u_d/\sqrt N
 \le 1-u_d^2/\pi^2
\]
for large \(s\), using \(1-\cos u_d\ge2u_d^2/\pi^2\) and \(u_d\sqrt N\ge\sqrt s\). For \(0\le l\le2\), termwise differentiation now gives
\[
 N^{-l}|(P-c_j)^{(l)}(z)|
 \le 2\theta^l\sum_{d\ge1}d^l\exp[-s d^2/(2\pi^2)]
 =O(\theta^l e^{-s/(2\pi^2)}).
\qquad\text{(16)}
\]
Indeed \(N-l\ge N/2\) eventually, and the sum after factoring out the first exponential is uniformly bounded for \(s\ge1\). In particular \(|A|\ge1/2-o(1)\), and \(\sqrt N|B|=o(1)\). In (5) we can take
\[
 T=2N|B|^2+N^{-1}\sup_{|z|\le1/\sqrt N}
 (|P'(z)|^2+|P(z)||P''(z)|)=O(s e^{-s/(2\pi^2)})=o(1).
\]
The trial point lies in this disk and \(2N|B|^2\le T\le |A|^2/2\) eventually. Thus the same comparison (5)–(7) gives
\[
 \widehat M_{j,N}^2=|A|^2+N|B|^2(1+o(1)).
\qquad\text{(17)}
\]
The error here and below is uniform, including exact zero slopes.

### 9.2. Sufficient range

Let \(t=\rho\) for non-powers and \(t=\cos(2\theta)\) for powers, and put \(\tau=t^N\). Let \(P_*=p\) for non-powers and \(P_*=1\) for powers. At each candidate center the off-center coefficients are bounded by \(P_*\) by §5. We claim
\[
 A=c_j+H\tau+O(P_*\tau^4),\qquad
 B=K\tau+O(P_*\theta\tau^4).
\qquad\text{(18)}
\]
Here \(H,K\) are exactly the coefficients of \(t^N\) in (11)–(13), with signs exchanged or complex conjugation at the other center as appropriate. In particular \(H=O(P_*)\) and \(K=O(P_*\theta)\).

To check the tails, write \(t=\cos\delta\) with \(\delta=\theta\) or \(2\theta\). For powers, only even differences occur. For \(j'\ge2\) with \(j'\delta<\pi/2\),
\(\cos(j'\delta)\le t^{(j')^2}\), since \(\tan(j'v)\ge j'\tan v\) on \(0\le v\le\delta\) by convexity, and one may integrate the logarithmic derivative. For \(A\) sum these bounds to power \(N\). For \(B\) use power \(N-1\) with multiplier \(\sin(j'\delta)\le j'\delta\). The two tail estimates follow from \(\sum_{j'\ge2}j' x^{(j')^2}=O(x^4)\) for \(0\le x\le1/2\), since \(t^{N-1}=\tau/t\to0\) and \(t\ge1/\sqrt2\).

For non-powers the missing-bit product obeys
\[
 R\ge p\prod_{i=0}^{r-2}\cos(2^i\theta)
 =\frac p{h\sin\theta}\ge \frac{2p}{\pi}
\]
by repeated doubling of sine. Also \(P_*\ge2/D\). We show sufficiency under
\[
 s\to\infty,\qquad D s\rho^N\to0.
\qquad\text{(19)}
\]

* For \(b=0\), \(|\Re(\overline{c_j}H)|\) is at least a positive constant times \(P_*/D\). This follows from §§6–7 since any nonzero cosine of an integral multiple of \(\theta\) has modulus at least \(\sin\theta\ge 2/D\). Equations (17)–(18) give
\[
 \widehat M_{j,N}^2-C^2=2\Re(\overline{c_j}H)\tau+
 O(P_*\tau^4+sP_*^2\tau^2).
\]
  The ratio of the error to the leading magnitude is \(O(D\tau^3+DsP_*\tau)=o(1)\).
* For \(b=1\), \(\Re(\overline{c_j}H)=0\) and \(|K|\) is bounded below by a positive constant times \(P_*\theta\), by (11) and (13). Thus \(B/(K\tau)\to1\), and \(|A|^2-C^2=O(P_*^2\tau^2+P_*\tau^4)\). Relative to \(N|K|^2\tau^2\) this is \(O(1/s+D\tau^2/s)=o(1)\).

In each row the same sign selection as in §§6–7 applies and division by \(2C\) in the equivalent remains valid. This proves uniform accuracy under (19). The right side of (14) implies (19) uniformly for \(N\ge L_D\), since \(\rho^N\le e^{-s/2}\) and \(s e^{-s/2}\) decreases for \(s>2\). Indeed at \(s=2(\log D+\log\log D+z_D)\) with \(z_D\to+\infty\), \(Ds e^{-s/2}=2(1+(\log\log D+z_D)/\log D)e^{-z_D}\to0\).

### 9.3. Necessity from a class next to cancellation

Take the sequence in (15). Then \(x\equiv-\pi/2+\theta\bmod 2\pi\). At zero, (11) and §8 give
\(H=2R\sin\theta=2/(D\cos\theta)\), \(K=-H\).
At \(h\) these signs reverse. Since \(2C=1\), (17)–(18) give
\[
 \widehat M_{0,N}^2-C^2=H\tau+NH^2\tau^2(1+o(1)),\qquad
 \widehat M_{h,N}^2-C^2=-H\tau+NH^2\tau^2(1+o(1)).
\]
Indeed the center remainders \(O(H^2\tau^2+\tau^4)\) are \(o(NH^2\tau^2)\), since \(NH^2\) is of order \(s\to\infty\). Here \(\log\rho=-\theta^2/2+O(\theta^4)\) with \(N\theta^4=o(1)\). Consequently
\[
 NH\tau=\frac{2Ds}{\pi^2\cos\theta}\exp(-s/2+o(1))
 \longrightarrow \frac4{\pi^2}e^{-z}.
\]
The first disk wins, \(M_N+C\to1\), and the prediction in §1 is \(H\tau\). This proves (15). If the right side of (14) fails, along a subsequence its expression is bounded above by a finite constant. Take \(z\) strictly larger than that constant and round \(2D^2(\log D+\log\log D+z)/\pi^2\) up to \(1\bmod 2D\). This changes \(s/2\) by \(O(1/D)\), and the resulting \(N\) is at least \(\max(k,L_D)\). Equation (15) contradicts uniform accuracy on that subsequence, proving necessity.


**A second obstruction on a cancellation class.** Take \(k=D-1,\ N\equiv h-2\bmod D\) with \(N=\gamma D^2\log D+O(D)\) for \(0<\gamma<1/\pi^2\). Here \(R=2/D\), \(b=1\). The only negative residue is \(D-1\), so
\[
 A_0-C=-\frac4D\sum_{1\le d<h}\cos((N+2)d\theta)\cos^N(d\theta)
       \sim \frac4D\cos^N(2\theta).
\]
Indeed the odd terms vanish, the phase cosine at \(d=2\) equals \(-1\), and the higher even terms are negligible by the tail estimate with \(\delta=2\theta\) in §9.2. The ratio of this center gain to the prediction in §1 is asymptotic to
\[
 \frac{CD}{2N\tan^2\theta}
 \left(\frac{\cos(2\theta)}{\rho^2}\right)^N
 \sim \frac{D^{1-\gamma\pi^2}}{2\gamma\pi^2\log D},
\]
since \(\log(1-\tan^2\theta)=-\pi^2/D^2+O(D^{-4})\). Since \(M_N\ge A_0\), we have \(Q(k,N)\to+\infty\). Here a higher harmonic outweighs the slope term.

## 10. Verification boundaries

The proof above is independent of the computation. The [Lean modules](lean/README.md) verify the analytic disk estimate for finite sums of powers and the resulting local asymptotic or equality from the grouped identities. The [exact reader](checks/README.md) checks the tables against the general grouping algorithm on every residue for \(2\le k\le32\). The global and Fourier arguments, the proof of the tables for unbounded \(k\), and §9 are on paper. See also the [limited prior-work check](PRIOR_WORK.md).

