# Sharp operational rates for binary XOR self-tests

## 1. Statement and conventions

Let $n\ge2$ and $f:\{0,1\}^n\to\mathbb R$. Write
$$
 P(z)=\sum_s f(s)z^s,\quad Z(\theta_0,\theta)=
 \Re(e^{i\theta_0}P(e^{i\theta})),\quad M=\max_{\mathbb T^n}|P|.
$$
All angles are modulo $2\pi$. We assume [Miller–Shi A and B, Proposition 2](https://arxiv.org/pdf/1207.1819#page=3). There is a maximum of $Z$ with all physical angles outside $\pi\mathbb Z$, and every maximum agrees with that tuple or its negative. In particular $M>0$, since $M=0$ would make $Z$ constant. Optimizing in $\theta_0$ gives $|P|$, with the unique choice $e^{i\theta_0}=\overline{P(z)}/|P(z)|$ if $P(z)\ne0$. Since $f$ is real, our assumptions are thus equivalent, for $M>0$, to
$$
 S=\arg\max |P|=\{a,\bar a\},\qquad m:=\min_i|\Im a_i|>0.
\qquad\text{(1)}
$$
Use Euclidean chordal distance $d(z,S)=\min_{b\in S}(\sum_i|z_i-b_i|^2)^{1/2}$ and
$$
 r_f(t)=\max\{d(z,S):z\in\mathbb T^n,\ M-|P(z)|\le t\}.
$$
All product norms on the chords give equivalent order bounds. Constants in asymptotic equivalents below use the displayed norm.

A strategy has finite-dimensional complex local spaces $\mathcal H_i$, a joint unit vector $\psi$ and two reflections $A_i^0,A_i^1$ per party (self-adjoint unitaries, allowing scalar signs). Its score is $\langle\psi,B\psi\rangle$ for $B=\sum_s f(s)\bigotimes_i A_i^{s_i}$. Fix the convention
$$
 X(u)=\begin{pmatrix}0&\bar u\\u&0\end{pmatrix},\qquad
 Q_i^0=X(1),\quad Q_i^1=X(a_i),\qquad
 w(z)=P(z)/|P(z)|,\quad
 g(z)=\frac{|0^n\rangle+w(z)|1^n\rangle}{\sqrt2}.
$$
Set $w(z)=1$ at zeros of $P$. Our ideal state is $g(a)$. In this convention the term on $|0^n\rangle$ in the Bell operator's action goes to $P(a)|1^n\rangle$, so the state has score $M$. Conjugating the choice of $a$ gives an equivalent target by applying $X(1)$ everywhere and changing an overall phase. Fixed local basis changes and overall phases leave the metric invariant.

For $V=\bigotimes_i V_i$ with each $V_i:\mathcal H_i\to\mathbb C^2\otimes\mathcal K_i$ an isometry, and a **single** unit $\xi\in\bigotimes_i\mathcal K_i$, let
$$
 E(V,\xi)=\max\left\{
 \|V\psi-g(a)\otimes\xi\|,\quad
 \max_{i,x}\|V A_i^x\psi-(Q_i^x g(a))\otimes\xi\|
 \right\}.
$$
We regroup tensor factors and suppress identities on the other parties. Let $D_f(t)$ be the supremum of $\inf_{V,\xi} E(V,\xi)$ over strategies scoring at least $M-t$.

**Theorem.** There are $c_f>0$ and a rational $\alpha_f\in(0,1/2]$ such that
$$
 r_f(t)\sim c_f t^{\alpha_f},\qquad
 D_f(t)\asymp_f r_f(t)\quad(t\downarrow0).
\qquad\text{(2)}
$$
The comparison constants are independent of the device dimensions. The exponent and $c_f$ are computable for algebraic $f$. For each fixed $n$ the possible exponents form an effectively computable finite set, with semialgebraic level sets. The exponent is $1/2$ exactly for nonsingular full Hessian of $Z$ at the maxima. Otherwise it is at most $1/4$.

The canonical blocks and second-order case have close precedents in [Miller–Shi, supplement §§2–6](https://arxiv.org/pdf/1207.1819). We give the argument for both directions in the specified metric, including the singular case. Sections 5–6 apply it to the four-party orbits and give a leading constant for $D_{383}$.

## 2. Angular rate and its computation

### Size and definability

Compactness gives attainment of $r_f$ and $r_f(t)\to0$ as $t\downarrow0$ (take a convergent subsequence of witnesses if this fails). In local angle coordinates near $a$ the function $|P|$ is smooth since $M>0$. It is stationary there. Moving just one coordinate by $h$ therefore costs at most $C h^2$ for some $C>0$ and all small $h$. The distance to $S$ is $2|\sin(h/2)|$ there. Taking $h=\sqrt{t/C}$ shows $r_f(t)\gtrsim_f\sqrt t$.

On $0<t<M$ the graph of $r_f$ is semialgebraic, even with $f$ variable on the A/B locus. To spell out the first-order formula over the reals, write $z_j=x_j+i y_j$, impose $x_j^2+y_j^2=1$ and use $L(z)=(\Re P)^2+(\Im P)^2$. Quantify $M>0$ and $a$ on the torus, require all $\Im a_j\ne0$, and impose for every torus point $z$ that $L(z)\le M^2$ with equality iff $z=a$ or $z=\bar a$. For $0<t<M$ the feasible set is $L(z)\ge(M-t)^2$. For the output $r\ge0$ require

* at some feasible point both squared distances to $a,\bar a$ are at least $r^2$,
* at every feasible point at least one squared distance is at most $r^2$.

These conditions fix exactly $r=r_f(t)$. We use the standard real closed field quantifier elimination theorem (Tarski–Seidenberg, in its effective form). In particular one-variable semialgebraic sets are finite unions of points and intervals, by partitioning at roots of the finitely many polynomials.

### A finite list of rational powers

Here is a direct argument avoiding any assumption about which algebraic branch is selected. Eliminate the quantifiers, retaining $f,t,r$ as free variables. Fix an admissible $f$ and discard identically zero specialized polynomials after replacing their tests by truth values. At each point of the graph at least one remaining polynomial $Q(t,r)$ vanishes. Otherwise every sign would be locally constant and the graph would have interior. The sets of $t$ for which each polynomial vanishes on the graph are semialgebraic by projection. Finiteness and the one-variable property give a single nonzero $Q$ vanishing along the graph for all sufficiently small positive $t$.

Write $Q=\sum_{(i,j)} b_{ij}t^i r^j$ with distinct pairs and all coefficients nonzero. At $r=r_f(t)>0$ there must be at least two terms. Of $N$ terms choose one with largest absolute value and a second with next largest. Their absolute values have ratio between $1$ and $N-1$ by cancellation. Again, semialgebraicity of these finitely many comparisons permits a fixed choice on a whole punctured interval at zero. For exponent pairs $(i,j),(k,l)$ this gives
$$
 t^{i-k} r_f(t)^{j-l}\asymp_f 1.
$$
We cannot have $j=l$, as then $i\ne k$. Hence $r_f(t)\asymp_f t^\alpha$ for $\alpha=(k-i)/(j-l)$. The limit at zero and the smooth lower bound imply $0<\alpha\le1/2$. The ratio $r_f(t)/t^\alpha$ is semialgebraic and bounded between positive constants. If its liminf and limsup differed, the subsets where the ratio lies above and below a separating number would both accumulate at zero. Each would contain an entire interval $(0,\eta)$, a contradiction. This proves the equivalent in (2).

### Algorithm

Collect all slopes in $(0,1/2]$ from pairs of monomials in $t,r$ of each polynomial produced by elimination before specializing $f$. Specialization can only remove monomials. For each candidate $p/q$ in lowest terms, test
$$
 \exists A,B>0,\ 0<\eta<M\quad \forall\,0<t<\eta\quad
 A t^p\le r_f(t)^q\le B t^p,
\qquad\text{(3)}
$$
using the graph formula. This is an effective real closed field test. Exactly one candidate passes since distinct powers cannot be comparable near zero. Elimination in (3) also describes each level set in $f$ and decides its nonemptiness. For algebraic input, use defining polynomials and isolating intervals for the coefficients. The positive limit $c_f$ is specified uniquely by the ordinary first-order limit test applied to $r_f(t)^q/t^p\to c_f^q$. Eliminate and isolate this singleton by real root isolation. Thus $c_f$ is algebraic in this case. The algorithm asserts termination, with no efficiency claim.

### Curvature test

Near either maximizer let $F(\theta)=|P(e^{i\theta})|$. In local coordinates $(u,\theta)$ with $u=\theta_0+\arg P(e^{i\theta})$ centered at $u=0$, we have $Z=F\cos u$. This is a smooth invertible change there. At a critical point the negative Hessians transform by congruence, and in these coordinates the matrix is $\mathrm{diag}(M,-\nabla^2 F)$. Nonsingularity gives a positive definite physical loss Hessian and hence a local quadratic lower bound by Taylor's theorem. Chords are locally equivalent to angles, the two charts are conjugate, and compactness excludes the rest for small loss. Thus $\alpha_f=1/2$.

If the full Hessian is singular, take a unit physical null vector of $-\nabla^2 F$. On the corresponding straight line the loss has zero constant, linear and quadratic terms. The cubic term also vanishes by nonnegativity on both sides. Smoothness gives loss $O(h^4)$ at physical distance comparable to $|h|$, so $\alpha_f\le1/4$. This proves the asserted dichotomy without attributing a physical displacement to the auxiliary phase.

## 3. Uniform extraction in arbitrary finite dimension

### Local choices and the spectral gap

Put $T_i=\{u\in\mathbb T:\Im u\cdot\Im a_i\ge0\}$ and $T=\prod_i T_i$. In each local space consider $U=A_i^0 A_i^1$. It is unitary and $A_i^0 U A_i^0=U^*$. For a nonreal eigenvalue pair $z_i,\bar z_i$, choose $z_i\in T_i$ and an orthonormal basis of its eigenspace. Pair each basis vector $v$ with $A_i^0v$. These partners form an orthonormal basis for the conjugate eigenspace. In the ordered pairs the observables are $X(1),X(z_i)$ since $A_i^1=A_i^0 U$. On an eigenspace of real sign $z_i=\pm1$, diagonalize $A_i^0$ and embed each resulting line in a separate qubit as an eigenline of $X(1)$ of the same sign as $A_i^0$ on that line. There $X(z_i)=z_i X(1)$ also has the desired action.

Label these qubits by an orthonormal local basis of an auxiliary space. This gives local isometries $V_i$ intertwining both observables with the indicated label-controlled matrices, even on the padded lines. Each choice uses only the local block and the fixed ideal. In the product embedding the labels $b=(b_1,\ldots,b_n)$ are orthogonal and the physical settings in block $b$ are $z_b=(z_{1,b_1},\ldots,z_{n,b_n})\in T$.

For settings $z$ in any such block and $u\in\{0,1\}^n$, put $z^{[u]}_i=z_i$ if $u_i=0$ and $\bar z_i$ otherwise. Acting on $|u\rangle$, the Bell matrix yields
$$
 P(z^{[u]})\,|\mathbf 1-u\rangle .
$$
The complementary pair thus has eigenvalues $\pm |P(z^{[u]})|$. This also proves the upper score bound $M$. The pair containing $0^n$ has eigenvector $g(z)$ of eigenvalue $|P(z)|$, and its orthogonal partner has eigenvalue $-|P(z)|$. This convention works also at a zero.

For a mixed bit string $u$ (both bits occur), $\{z^{[u]}:z\in T\}$ is compact and misses both $a$ and $\bar a$. A flipped coordinate excludes $a$ and an unflipped one excludes $\bar a$ by (1). Thus
$$
 \gamma=\min\left\{M,\ M-\max_{z\in T,\ u\ {\rm mixed}} |P(z^{[u]})|\right\}>0.
\qquad\text{(4)}
$$
On $g(z)^\perp$ all eigenvalues are at most $M-\gamma$, **uniformly on all blocks**. We need no assertion that $g(z)$ wins its block far from the maximum.

### One junk vector and all actions

Write the embedded state as
$$
 V\psi=\sum_b (c_b g(z_b)+e_b)\otimes |b\rangle,\qquad
 e_b\perp g(z_b),\qquad \ell_b=M-|P(z_b)|.
$$
On padded blocks this is a decomposition in the full output space, which is allowed because the extended observables intertwine on the image. The score hypothesis, orthogonality and (4) give
$$
 \sum_b |c_b|^2\ell_b+\gamma\sum_b\|e_b\|^2\le t,\qquad
 p:=\sum_b |c_b|^2=1-\sum_b\|e_b\|^2.
\qquad\text{(5)}
$$
For $t<\gamma/2$ take $\xi=p^{-1/2}\sum_b c_b |b\rangle$. This retains the relative phases and can be entangled across the parties.

For $z\in T$, we have $d(z,S)=\|z-a\|_2$, since $|z_i-\bar a_i|^2-|z_i-a_i|^2=4\Im z_i\Im a_i\ge0$. Section 2 gives a constant $K$ such that on all of $T$,
$$
 d(z,S)\le r_f(M-|P(z)|)\le K(M-|P(z)|)^{\alpha_f}.
\qquad\text{(6)}
$$
For losses away from zero use $r_f\le2\sqrt n$, and at zero use (1). We have, with $L=\sum_s |f(s)|\sqrt{\sum_i s_i}$,
$$
 |w(z)-w(a)|\le \frac{2}{M}|P(z)-P(a)|
 \le \frac{2L}{M}\|z-a\|_2 .
$$
The first inequality follows by inserting $|P(z)|w(z)=P(z)$ and using the reverse triangle inequality, so even the arbitrary choice at zero works. The second follows by telescoping each unit-modulus monomial and applying Cauchy–Schwarz. Also $\|X(z_i)-X(a_i)\|_{\rm op}=|z_i-a_i|$.

Use $R(z)$ for the identity or any one of the local actions $X(1),X(z_i)$ on its party. In every case
$$
 \|R(z)g(z)-R(a)g(a)\|\le C d(z,S),\qquad C=1+\sqrt2 L/M.
$$
Compare the corresponding embedded vector to $R(a)g(a)\otimes\xi$. The residuals $e_b$ contribute norm at most $\sqrt{t/\gamma}$ since the actions are unitary. Changing $\sqrt p\,\xi$ to $\xi$ costs $1-\sqrt p\le t/\gamma$. For the remaining term, orthogonality of the block labels gives squared error at most
$$
 C^2 K^2\sum_b |c_b|^2\ell_b^{2\alpha_f}\le C^2K^2 t^{2\alpha_f}.
$$
Indeed add weight $1-p$ at zero loss and apply Jensen's inequality to the concave function $x^{2\alpha_f}$, using (5). The very same isometries and junk thus give
$$
 E(V,\xi)\le CK t^{\alpha_f}+\sqrt{t/\gamma}+t/\gamma.
\qquad\text{(7)}
$$
This proves the upper bound and gives exact extraction at zero. The auxiliary dimensions used are finite. For algebraic input even admissible constants in (7) can be obtained by real quantifier elimination, using (4), (6) and (1) with a choice of one of the two signs.

## 4. A lower bound unchanged by local isometries

Choose $z$ attaining $r_f(t)$ and use the qubit state $g(z)$ with $X(1),X(z_i)$. Its score is $|P(z)|$. For either sign $b\in S$ and each $i$,
$$
 \Re\langle A_i^0 g(z), A_i^1 g(z)\rangle=\Re z_i,\qquad
 \Re\langle Q_i^0 g(a), Q_i^1 g(a)\rangle=\Re b_i .
$$
In fact the Hermitian part of $X(1)X(z_i)$ is $(\Re z_i)I$. The first inner product survives any isometry and the second is unchanged upon tensoring both vectors with the common unit junk. The difference of inner products of two pairs of unit vectors is bounded by the sum of the two vector errors, by adding and subtracting one cross term. Consequently every allowed comparison has
$$
 2 E(V,\xi)\ \ge\ |\Re z_i-\Re b_i|
     =\tfrac12 |z_i-b_i|\,|z_i-\bar b_i|.
\qquad\text{(8)}
$$
The identity follows by factoring $2z_i(\Re z_i-\Re b_i)$. Choose the nearer $b$ and take $t$ small enough that $r_f(t)\le m$. Then $|z_i-\bar b_i|\ge2m-|z_i-b_i|\ge m$. Some coordinate has $|z_i-b_i|\ge r_f(t)/\sqrt n$. Taking the infimum and supremum gives
$$
 D_f(t)\ \ge\ \frac{m}{4\sqrt n}\,r_f(t).
$$
Together with (7) and §2 this proves (2). The argument detects changes of physical settings even when an isometry can absorb a state phase.

## 5. Orbit 383 in the original physical settings

Use the [base normalization](base/proof.md), with the first physical party at bit 0. For a sign word $N$ the game coefficients are
$$
 f_N(s)=\frac1{16}\sum_{u=0}^{15}(-1)^{\mathrm{bit}_u(N)+s\cdot u}.
$$
Here the bit dot product is read modulo two. We write $P_N$ for the polynomial with these coefficients. For $383$ we prove the stronger statements, for all sufficiently small $t>0$,
$$
 \begin{aligned}
 r_{383}(t)&=\left[8\left(1-\sqrt{1-\sqrt{(4t-t^2)/3}}\right)\right]^{1/2},\\
 D_{383}(t)&=\tfrac12(4/3)^{1/4}t^{1/4}+O(t^{3/4}).
 \end{aligned}
\qquad\text{(9)}
$$
In particular $D_{383}/r_{383}\to1/4$ for Euclidean chords. The proof of (9) is independent of the inherited maximum and rank certificates.

### Two charts and the exact loss

The Walsh sum gives
$$
 4P_{383}=-(z_1+z_2+z_3)-3z_4-z_1z_2z_3
                 +(z_1z_2+z_1z_3+z_2z_3)z_4 .
$$
For **either** $\rho=i$ or $\rho=-i$, put
$$
 z_j=\rho e^{ih_j}\ (j=1,2,3),\qquad z_4=\rho e^{-ih_4},\qquad
 H=\tfrac14\sum_j h_j,\qquad v_j=h_j-H .
$$
For fixed $\rho$ these parametrize the whole torus. Locally at $(\rho,\rho,\rho,\rho)$ we take the small real lifts. Set $x_k=h_1+h_k-2H$ for $k=2,3,4$ and $C=\sum_{k=2}^4\cos x_k$. The three rows defining the $x_k$ and the row defining $2H$ are orthonormal, so $\sum_k x_k^2=\|v\|_2^2$. Since $\rho^2=-1$, the polynomial becomes
$$
 \begin{aligned}
 4\rho P_{383}(z)
   &=e^{-ih_4}\left(3+\sum_{j<k} e^{i(h_j+h_k)}-e^{4iH}\right)\\
   &=2e^{i(2H-h_4)}(C+\cos 2H-2i\sin 2H).
 \end{aligned}
\qquad\text{(10)}
$$
In the second line pair each two-element subset with its complement. With $c=\cos 2H$ this gives
$$
 4|P_{383}|^2=(C+c)^2+4(1-c^2)
   \le (3+|c|)^2+4(1-c^2)=16-3(1-|c|)^2.
$$
Equality at $|P_{383}|=2$ requires $|c|=1$ and $C=3c$. Thus every $e^{ix_k}=c=e^{2iH}$ and all six $e^{i(h_j+h_k)}=1$. The four $e^{ih_j}$ are then equal to a common sign, by comparing pairs with a shared index. Both choices give equality. This proves $M=2$ and (1), with $a=(\rho,\rho,\rho,\rho)$ and $w(a)=-\rho$. The maximizing auxiliary phase is $\rho$, so both original five-angle tuples are $\pm\frac\pi2(1,1,1,1,1)$.

Subtract the squared modulus from 4 using (10) to obtain
$$
 4-|P_{383}|^2=3\sin^4 H+\frac{(3-C)(3+C+2\cos 2H)}4 .
\qquad\text{(11)}
$$
In a sufficiently small chart at either maximum the last term is bounded above and below by positive multiples of $\|v\|_2^2$, since $1-\cos x\sim x^2/2$ and the other factor tends to 2 after division by 4. The loss Hessian in physical settings has exactly the one null direction $(1,1,1,-1)$ in the original angles.

On $h_j=h$ for all $j$, (10) reads
$$
 \rho P_{383}=3\cos h-\cos^3h+i\sin^3h .
\qquad\text{(12)}
$$
Keeping the ideal state $g(a)$ fixed gives score $\Re(\rho P_{383})$ and loss
$(1-\cos h)^2(2+\cos h)$. Optimizing the phase gives loss $2-\sqrt{4-3\sin^4 h}$. Both are $3h^4/4+O(h^6)$. This distinguishes the fixed-phase witness from the physical optimum. The identity holds at both signs.

### The exact angular radius for small loss

Work in the nearer chart, possible uniformly at small loss by compactness and (1). Write $s=d(z,S)^2=2\sum_j(1-\cos h_j)$ and $s_0=8(1-\cos H)$. Taylor expansion with $|[2(1-\cos y)]''|\le2$ and $\sum_j v_j=0$ gives $|s-s_0|\le\|v\|_2^2$. For
$$
 \Phi(s)=3(s/4-s^2/64)^2
$$
we have $\Phi(s_0)=3\sin^4 H$. By (11) the squared score deficit is at least $\Phi(s_0)+b\|v\|_2^2$ for a fixed $b>0$ near the maxima. Shrink the charts so that $|\Phi'|<b$ between $s$ and $s_0$, possible since $\Phi'(0)=0$. The deficit is therefore at least $\Phi(s)$, strictly so if $v\ne0$. Equality is achieved with equal $h_j$ for every sufficiently small $s\ge0$.

As $\Phi$ is strictly increasing for small nonnegative $s$, the largest feasible $s$ solves $\Phi(s)=4t-t^2$. The small root gives the first line of (9), with $r_{383}(t)\sim 2(4/3)^{1/4}t^{1/4}$.

### Matching the leading operational constant

Let $\kappa=(4/3)^{1/4}$. In the fixed-state witness from (12) take the unique small $h>0$ with $(1-\cos h)^2(2+\cos h)=t$. The loss increases strictly there (derivative $3\sin^3 h$), and $h=\kappa t^{1/4}+O(t^{3/4})$ by the expansion above. Every physical cosine differs from its ideal value zero by $|\sin h|$. The proof of (8) works for this fixed state as well, giving
$$
 D_{383}(t)\ge\tfrac12|\sin h|=\tfrac{\kappa}{2}t^{1/4}+O(t^{3/4}).
$$

For the sharp upper constant use the embedding of §3 with $a=(\rho,\rho,\rho,\rho)$. All settings in $T$ have unique lifts $h_j\in[-\pi/2,\pi/2]$ in (10). Postcompose **only the fourth** local embedding with the unitary
$$
 U_4(h_4)=\mathrm{diag}(e^{-ih_4/2},e^{ih_4/2})
$$
controlled by its own local label. This step is local even on superpositions of blocks. Write $U$ for this operation in a block. It conjugates both fourth-party settings by multiplying their lower-left entries by $e^{ih_4}$, so the first becomes $X(e^{ih_4})$ and the second becomes $X(\rho)$. The following direct vector comparison accounts for both.

Let $\ell=2-|P_{383}(z)|$. On $T$ only $a$ attains zero loss, so small $\ell$ forces a small chart there. In this chart define $u=\tfrac34\sin^4 H$. By (11) and $4-|P_{383}|^2=(2+|P_{383}|)\ell\le4\ell$, we have
$$
 0\le u\le\ell,\qquad
 \|v\|_2=O(\sqrt{\ell-u}),\qquad
 |H|=\arcsin(\kappa u^{1/4})=\kappa u^{1/4}+O(u^{3/4}).
$$
We keep track of the loss $\ell-u$ separately to bound the remainder in (9). Also
$$
 |w(z)-w(a)|=O(\|v\|_2+|H|^3).
$$
Indeed at equal lifts $H$ this follows from (12) by normalization near 2, and the phase is smooth with bounded derivative locally. Replacing $g(z)$ by $g(a)$ before any of the unitaries thus costs $O(\sqrt{\ell-u}+u^{3/4})$ in norm.

For the remaining comparison $U R(z)g(a)$ versus $R(a)g(a)$, each of the two basis coefficients acquires a phase relative to the ideal, opposite on the two terms. The relative angles on the term originating at $|0^4\rangle$ are

| $R$ | Relative angle |
|---|---|
| Identity or setting 0 at $j\le3$ | $-h_4/2$ |
| Setting 1 at $j\le3$ | $h_j-h_4/2$ |
| Setting 0 at party 4 | $h_4/2$ |
| Setting 1 at party 4 | $-h_4/2$ |

For example, flipping the fourth bit changes its output phase from $-h_4/2$ to $h_4/2$, and the second setting also contributes $-h_4$. The two basis outputs remain orthogonal. The vector norm difference is bounded by the absolute angle, at most $|H|/2+O(\|v\|_2)$ in every row. Hence there are fixed positive constants $B_1,B_2$ such that, with $A=\kappa/2$,
$$
 \|U R(z)g(z)-R(a)g(a)\|
 \le F(u)+B_2\sqrt{\ell-u},\qquad
 F(u)=A u^{1/4}+B_1 u^{3/4}.
\qquad\text{(13)}
$$
Choose the small-loss cutoff $\delta>0$ so this holds when $\ell<\delta$ and $F^2$ is concave on $[0,\delta]$. Indeed $(F^2)''=(-A^2+3B_1^2 u)/(4u^{3/2})$ for $u>0$, and $F^2$ extends continuously to zero. For $\ell\ge\delta$ put $u=0$ and increase $B_2$ if necessary to at least $2/\sqrt\delta$. This extends (13) to every block without changing $F$.

Keep the coefficients and junk of (5) unchanged. Put $q=\sum_b |c_b|^2 u_b$, where $u_b$ is the block value just defined. Then
$$
 0\le q\le t,\qquad
 \sum_b |c_b|^2(\ell_b-u_b)+\gamma\sum_b\|e_b\|^2\le t-q .
$$
Take the weighted Euclidean norm in (13) with weights $|c_b|^2$. The first term contributes at most $F(q)$ by Jensen's inequality for $F^2$ with missing mass at zero. The second contributes at most $B_2\sqrt{t-q}$. Postcomposition is unitary, so the residuals contribute at most $\sqrt{(t-q)/\gamma}$ and normalization costs at most $t/\gamma$ as in §3. Thus with $B_3=B_2+1/\sqrt\gamma$ the simultaneous error is at most
$$
 A q^{1/4}+B_1 t^{3/4}+B_3\sqrt{t-q}+t/\gamma.
$$
For $t>0$, the tangent bound $q^{1/4}\le t^{1/4}-(t-q)/(4t^{3/4})$ and completion of the square give
$$
 B_3\sqrt{t-q}-\frac{A(t-q)}{4t^{3/4}}\le (B_3^2/A)t^{3/4}.
$$
This yields $A t^{1/4}+O(t^{3/4})$ as an upper bound on $D_{383}(t)$. Together with the fixed-state lower bound this proves (9) in arbitrary finite dimension.

## 6. Application to the remaining exact orbits and verification

We use the following finite result of the [inherited proof, §§1–6](base/proof.md) with its [value certificates](base/base/proof.md). In the normalization of §5, the four-party rows satisfying A and B are precisely
$$
 1,\ 7,\ 22,\ 23,\ 278,\ 279,\ 280,\ 283,\ 286,\ 287,\ 318,\ 319,\ 360,\ 383,\ 6014.
$$
The full five-angle Hessian has rank five on this list except for 383, where it has rank four. Specifically, the inherited proof identifies the five projective lines with full maxima, proves completeness by symmetric slices or parity kernels, checks which lines are physical axes after transport and certifies the ranks at the maxima. The opposite maxima have the same Hessian by simultaneous negation. We use those geometric conclusions only. Section 2 now gives $1/2$ for all fourteen rank-five rows and §§3–4 give the operational exponent. Section 5 gives $1/4$ for 383. The other 24 rows fail the hypotheses of the theorem.

### Why the conclusions hold throughout each original orbit

The generators on sign words are those of [the value proof, §1](base/base/proof.md). By the Walsh formula, translating the sign word's argument by one bit multiplies the game coefficients by the corresponding input sign $(-1)^{s_j}$, multiplying the word by a bit character swaps that site's two inputs, and negation negates every coefficient. There are also site permutations. On the torus, these operations respectively negate a coordinate, invert a coordinate with an overall unit monomial factor on $P$, negate $P$, or permute coordinates. Thus they give isometric changes of the physical problem, preserving $r_f$.

On strategies use the corresponding sign change of one observable, swap the two observables, change the signs of both at one party, or permute parties. These reversible changes preserve the score when changing the game, and preserve all vector errors if applied to the ideal as well. To see that the transformed ideal is a canonical one up to local unitary equivalence, write its pair at each site as $X(b_i),X(d_i)$. Conjugate there by $\mathrm{diag}(1,\bar b_i)$ to obtain $X(1),X(d_i\bar b_i)$. The transformed state remains on the $0^n,1^n$ pair. Attainment of $M>0$ forces those physical settings to maximize the new modulus and the state to lie in the unique positive top line of that pair. Either conjugate choice of maximum gives the same metric by §1. Composing the comparison isometries with these local basis changes and using reversibility proves invariance of $D_f$. This argument concerns only the original orbit symmetries. An enlarged five-slot permutation exchanging a physical and auxiliary slot need not preserve A and B.

### Arithmetic checks and dependencies

From this directory run

~~~sh
sh verify.sh
~~~

* [base/verify.py](base/verify.py) replays the finite value certificates and orbit coverage, then checks exact arithmetic for the symmetry, rank and classification arguments. [base/walsh.py](base/walsh.py) separately checks the original-coordinate Walsh scores, stationary equations, axis status and ranks at witnesses for all 39 original rows, plus the printed counts. Both run with their inherited relative paths.
* [check_rates.py](check_rates.py) expands $L=4\rho P_{383}$ directly from the sign word in Laurent monomials $y_j=e^{ih_j/2}$ for each $\rho=\pm i$. Each coefficient is an integer since every contributing Walsh index has odd weight and its unnormalized Walsh sum is divisible by four. Conjugation negates exponents. Equality of coefficient dictionaries checks (10), the orthogonal change of variables, and $64-LL^*$ against 16 times the right side of (11). Identifying all variables checks (12), the fixed-phase loss and the polynomial $\Phi$ used to invert the score. The action check follows each of the two input basis terms through all nine comparisons, verifying opposite relative phases with the indicated exponent vectors. The final table check joins the inherited ranks and counts to [README.md](README.md).
* These are exact standard-library Python checks with assertions enabled. They certify the finite identities. The extraction estimates, elimination argument, interpretation of the certificates and local analysis are paper arguments. The general theorem and the separate 383 proof require no classification input.
