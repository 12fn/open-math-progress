# A second proof and explicit continuation data

Use the notation (1)–(3) of [the theorem](proof.md). This proof works directly in the original variables. First we prove constancy of length over the full parameter open set by a valuation argument. Then we count and prove simplicity at small masses by local analysis. The two parts together give an alternative proof without intersection on the normalized product.

## 1. The whole family is finite locally free

Fix the exponent list. Write $U$ for the principal open $\Delta\ne0$ of the parameter space, and $\mathcal X$ for the family defined by (2) over $U$. It is affine, separated and of finite type over $U$.

**Properness.** Use the valuative criterion. Suppose the parameters belong to a valuation ring $V$ over $\mathbb C$ with $\Delta$ a unit and the solution coordinates belong to its fraction field, with $r_i\ne0$. Denote the additive valuation by $\nu$. The parameters in the product (1) and the displayed differences are units. Put $h_i=m_i/r_i^{p_i}$.

If $`\nu(z)<0`$, all $`\nu(z-a_i)=\nu(z)<0`$. Unless $\nu(w-b_j)>0$ for some $j$, every $r_i$ has negative value and every $h_i$ has positive value. This contradicts
```math
1=\sum_i h_i(1-a_i/z).
```
Such a $j$ is unique and all $h_i$ for $i\ne j$ still have positive value. Since $1-a_j/z$ is a unit, the same identity shows $h_j$ is a unit. Reducing $w=\sum h_i(w-b_i)$ modulo the maximal ideal now gives $b_j=0$ in the residue field, a contradiction. By symmetry $z,w$ both belong to $V$.

Consequently every $r_i$ belongs to $V$ by its power equation. Suppose at least one has positive value. At most one index can satisfy $\nu(z-a_i)>0$ and at most one can satisfy $\nu(w-b_j)>0$. If there are two distinct indices $i,j$ in that order, the columns
```math
(z-a_i,w-b_i)^t,\qquad (z-a_j,w-b_j)^t
```
form an invertible matrix over $V$, since the two off-diagonal entries are units and the diagonal entries vanish in the residue field. Moving all other summands across in (2) shows $h_i,h_j\in V$, impossible. If only one $r_i$ has positive value, both $h_i(z-a_i)$ and $h_i(w-b_i)$ are integral by the two forces. Their product is $m_i^2 r_i^{q_i-2p_i}$, of negative value. This is also impossible.

Thus all $r_i$ are units. The lift to $V$ exists and is unique, proving properness. The standard theorem that an affine proper morphism is finite applies, so every fiber is finite.

**Local freeness.** Here are details to include multiplicities in the specialization argument. Let $A$ be the coordinate ring of $U$ and $B$ that of $\mathcal X$, finite over $A$. At a closed point of $U$, localize $A$ at its maximal ideal and denote the resulting regular local ring by $R$. Write $t_1,\dots,t_{3n}$ for its regular parameters, given by differences from the parameter values there. Let $M=B\otimes_A R$.

At every maximal ideal of $M$ the ambient local ring of $U\times\mathbb A^2\times(\mathbb G_m)^n$ is regular of dimension $3n+2+n$. Indeed maximal ideals of the finite $R$-algebra lie over the closed point and correspond to closed solution points. The $n+2$ equations (2), followed by the $3n$ parameters $t_j$, cut out a zero-dimensional local quotient there by finiteness of the fiber. They form a system of parameters, hence a regular sequence by the Cohen–Macaulay property of the ambient ring. In particular $t_1,\dots,t_{3n}$ are regular on each such localized solution ring. The Koszul complex on the $t_j$ tensored with $M$ therefore has zero positive homology, as can be tested at all maximal ideals of $M$. This holds also for $M=0$.

Over $R$ that Koszul complex before tensoring resolves the residue field $\kappa$. Hence $\operatorname{Tor}_1^R(\kappa,M)=0$. Lift a basis of $M/\mathfrak m_R M$ to get a surjection $R^r\to M$ by Nakayama's lemma. Tensor the kernel sequence with $\kappa$. The Tor vanishing and the basis property give zero reduction of the kernel, which is finite over $R$ and thus zero by Nakayama. This proves freeness over $R$. Since $B$ is finitely presented as an $A$-module, freeness at each maximal ideal gives an open cover with local bases. The rank is constant because $U$ is irreducible. In particular all complex fiber lengths coincide.

## 2. Exhausting the small-mass limits

Fix any parameters in $U$ and replace the masses by $\varepsilon m_i$. Below, $m_i$ denote the original unscaled masses. For a single simultaneous scaling parameter set
```math
M_0=\operatorname{lcm}_{1\le i\le n}\{p_i,2p_i-q_i\},
\qquad \varepsilon=\tau^{M_0}.
```
Choose one $\tau$ for each nonzero $\varepsilon$. Different choices need not be counted separately.

Consider any sequence of solutions for $\varepsilon\to0$ through nonzero values. Pass to a subsequence with both position coordinates converging in $\mathbb P^1(\mathbb C)$. Now $h_i=\varepsilon m_i/r_i^{p_i}$. If $z\to\infty$ and $w$ tends to none of the $b_j$, every $|r_i|\to\infty$. This contradicts $1=\sum h_i(1-a_i/z)$. If $w\to b_j$, all $h_i$ for $i\ne j$ still tend to zero, so $h_j\to1$ and the second force would give $b_j=0$. Exchanging coordinates rules out $w\to\infty$.

All $r_i$ are therefore bounded, so take further subsequences to obtain limits. A nonzero limiting root has $q_i$ possible values at the limiting position and can be solved locally as a holomorphic function of $z,w$ by the nonzero derivative $q_i r_i^{q_i-1}$. Such eliminations preserve nonsingularity by the invertible Jacobian block. At most two roots can tend to zero. With exactly one, say $r_i$, if only $z-a_i$ tends to zero in its numerator vector, the second force bounds $h_i$ and the first would imply $a_i=0$. The converse gives the analogous contradiction. This leaves exactly the following types of limits.

### No vanishing root

Both forces tend to the position equations $z=w=0$. At this limit the choices $r_i^{q_i}=a_i b_i$ give $Q$ tuples. After solving the root equations locally, the force Jacobian in $z,w$ is the identity at $\varepsilon=0$. Each tuple gives one simple branch.

### One vanishing root at $(a_i,b_i)$

Write
```math
(A,B)=(z,w)-\sum_{k\ne i} h_k(z-a_k,w-b_k).
```
Near the selected limiting roots this is holomorphic and tends to $(a_i,b_i)$. At solutions we have
```math
(z-a_i,w-b_i)=r_i^{p_i}(A,B)/(\varepsilon m_i),\qquad
r_i^{2p_i-q_i}AB=\varepsilon^2 m_i^2.
```
The second equality follows by substitution and cancellation of $r_i^{q_i}$. Put $s=\tau^{M_0/(2p_i-q_i)}$, so $s^{2p_i-q_i}=\varepsilon$, and set
```math
z=a_i+s^{q_i} Z,\qquad w=b_i+s^{q_i} W,\qquad r_i=s^2 R .
```
The rescaled equations are
```math
Z=R^{p_i} A/m_i,\qquad W=R^{p_i} B/m_i,\qquad
R^{2p_i-q_i}AB=m_i^2.
```
They show $R$ stays bounded and bounded away from zero and $Z,W$ stay bounded. For nonzero $s,R$ the equations are equivalent as local ideals to the scaled original equations by unit multiplications and substitution of the two linear left sides in the distance equation. At $s=0$, $A=a_i,B=b_i$ are constants in the scaled variables. The last equation gives $2p_i-q_i$ distinct nonzero roots, and then $Z,W$ are unique. The Jacobian is triangular with diagonal $1,1,(2p_i-q_i)R^{2p_i-q_i-1}a_i b_i$. The count at this limit is $(2p_i-q_i)Q/q_i$.

### Two vanishing roots at $(a_i,b_j)$ with $i\ne j$

The map
```math
(z,w)\mapsto\big((z-a_i)(w-b_i),(z-a_j)(w-b_j)\big)
```
has derivative $\operatorname{diag}(b_j-b_i,a_i-a_j)$ at the limit. Solve the two distance equations locally for $z,w$ as holomorphic functions of $r_i^{q_i},r_j^{q_j}$. The columns $(z-a_i,w-b_i)^t,(z-a_j,w-b_j)^t$ are also independent there. Move the remaining summands to the left and solve this linear force system for $h_i,h_j$, obtaining holomorphic $`h_i^*,h_j^*`$ with limiting values
```math
H_i=b_j/(b_j-b_i),\qquad H_j=a_i/(a_i-a_j),
```
both nonzero. For $k=i,j$ set $r_k=\tau^{M_0/p_k}R_k$. The force equations become
```math
R_i^{p_i}h_i^*=m_i,\qquad R_j^{p_j}h_j^*=m_j.
```
Thus the $R_k$ are bounded and bounded away from zero. For nonzero $\tau$ these replacements are invertible local operations at solutions. At $\tau=0$ the $`h_k^*`$ are constant $H_k$ in the scaled variables. There are $p_i p_j$ root pairs with invertible diagonal Jacobian. The count at this limit is $p_i p_j Q/(q_i q_j)$.

## 3. Total and simplicity

In each chart the holomorphic implicit function theorem gives exactly one simple solution near each scaled limiting tuple for all sufficiently small $\tau$. For fixed nonzero $\tau$ the substitutions are injective within a chart, and distinct limiting tuples have disjoint neighborhoods in the scaled variables including the unscaled nonvanishing roots. The position limits distinguish the three types and the site indices. No further solutions occur for arbitrarily small nonzero parameters. Otherwise the subsequences and bounds above would give a scaled limit among the listed tuples, contradicting local uniqueness. Summing gives
```math
Q+\sum_i (2p_i-q_i)Q/q_i+\sum_{i\ne j}p_i p_j Q/(q_i q_j)
=Q\left(1+\Big(\sum_i e_i\Big)^2-\sum_i(e_i-1)^2\right).
```
By §1 this is the length for all allowed parameters.

The locus of solutions where the square Jacobian of (2) in $z,w,r_1,\dots,r_n$ is singular is closed. Its image in $U$ is closed by finiteness of the family. Outside the image every fiber is simple by the Jacobian criterion. On each scaling line parametrized by $`\mathbb C^*`$ the inverse image of this bad set is proper by the small-mass proof, hence finite. This also proves generic simplicity for varying masses at **each fixed admissible configuration**.

For real centers with $b_i=\overline{a_i}$ and positive masses, the same analysis gives $n+1$ real equilibria on the positive-root sheet at sufficiently small positive scaling. Take $\tau>0$. At the origin limit and at each single-site limit there is just one choice with all ordinary and scaled roots positive, since $a_i b_i>0$ and the other squared distances there are positive. The involution $(z,w,r)\mapsto(\bar w,\bar z,\bar r)$ fixes each such limiting tuple (interchanging $Z,W$ with conjugation in the single-site chart). Local uniqueness preserves the fixed condition, and positivity persists. The mixed limits cannot be real because $i\ne j$. This small-mass statement gives no general sharp bound for real equilibria.
