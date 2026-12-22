# A second proof by mass scaling

We use (1) and the parameter strata of [proof.md](proof.md), with no reliance on the intersection calculation. We prove that the original family is finite locally free and then compute its rank by following solutions as all masses tend to zero. This gives explicit starting equations for continuation. The argument extends [the given scaling proof](base/continuation.md).

## 1. Specialization, including singular fibers

Fix the exponents, $d$ and a nonempty pattern. Write $U$ for the corresponding smooth irreducible parameter open in the affine space with the prescribed coefficients zero. It is affine since the conditions left after the specified linear equalities amount to invertibility of a product. The scheme $\mathcal X$ of (1) is affine, separated and of finite type over $U$.

**Valuative criterion.** Take any valuation ring $V$ over $\mathbb C$ with fraction field $K$, with data in $U(V)$ and a solution over $K$. Every parameter factor of $\Delta$ is a unit and so are the resultant and the leading coefficients of the specified restrictions. Write $H_i=m_i/r_i^{p_i}$. We first show $z,w\in V$.

If one coordinate is outside $V$, take $z$ to have the smaller (or equal) additive valuation, interchanging coordinates, site lists, equations and restricted degrees as needed. Then $1/z$ lies in the maximal ideal, $w/z\in V$, and $z-a_i$ is a pole for every $i$, meaning its valuation is strictly negative. Unless $w-b_j$ is in the maximal ideal for some $j$, all $r_i$ have strictly negative valuation and all $H_i$ are in the maximal ideal. Divide the forces by $z^d$. The right sides reduce to zero since $d\ge1$, while the left sides reduce to $F_d(1,\overline{w/z}),G_d(1,\overline{w/z})$, impossible by the unit resultant.

In the exceptional case $w$ is integral and $j$ is unique. We have
```math
G-\frac{w-b_j}{z-a_j}F
=\sum_{i\ne j} H_i\left(w-b_i-\frac{z-a_i}{z-a_j}(w-b_j)\right).
\tag{3}
```
For $i\ne j$, $w-b_i$ is a unit and $z-a_i$ has the same pole as $z-a_j$. Thus the bracket is integral and $H_i$ is in the maximal ideal, so every right-hand summand is in the maximal ideal. Divide by $z^{h_j}$. Since $\deg_z G\le h_j$ over $V$ (the pure degree-$`d`$ coefficient is required to vanish if $h_j=d-1$), the first term reduces to the nonzero leading coefficient of $G(z,b_j)$. The second reduces to zero, since $F/z^d$ and $z/(z-a_j)$ are integral, $d-h_j\le1$, and $w-b_j$ is in the maximal ideal. This is a contradiction. This entire argument at infinity also works when the masses are merely integral.

Now all $r_i$ are integral. At most two are nonunits by site separation. If just $r_i$ is a nonunit, both $H_i(z-a_i)$ and $H_i(w-b_i)$ must be integral. Their product $m_i^2 r_i^{q_i-2p_i}$ has strictly negative valuation. If two are nonunits, the residue position is $(a_i,b_j)$ for $i\ne j$. The columns $(z-a_k,w-b_k)^t$ for $k=i,j$ have invertible determinant over $V$. Moving the other summands across shows $H_i,H_j$ integral, again impossible. Thus all $r_i$ are units, giving the required unique extension.

The valuative criterion proves properness. An affine proper morphism is finite, so $\mathcal X$ is finite over $U$.

**Local freeness.** Write $U=\operatorname{Spec} A$, $\mathcal X=\operatorname{Spec} B$ and $b=\dim U$. At any closed point of $U$ take the regular local ring $R=A_{\mathfrak m}$ with regular parameters $t_1,\ldots,t_b$, and set $M=B\otimes_A R$. This is a finite $R$-module. At any maximal ideal of $M$ the ambient local ring in $U\times\mathbb A^2\times(\mathbb G_m)^n$ is regular of dimension $b+n+2$, since the maximal ideals lie over the closed point by finiteness. There the $n+2$ equations of (1), followed by $t_1,\ldots,t_b$, form a system of parameters since the fiber is finite. Regular local rings are Cohen–Macaulay, so this is a regular sequence. In particular the $t_i$ are regular in each such localization of $M$.

The Koszul resolution over $R$ of its residue field $k$ on these parameters therefore has no positive homology after tensoring with $M$, as can be tested at each maximal ideal of $M$. This includes $M=0$. Thus $\operatorname{Tor}_1^R(k,M)=0$. Lifting a basis of $M/\mathfrak m M$ gives a surjection $R^r\to M$ by Nakayama. The kernel reduces to zero modulo $\mathfrak m$ by the Tor vanishing and the basis property, so it vanishes by Nakayama and Noetherianity. This gives local freeness, since $B$ is finitely presented over $A$ and freeness at each maximal ideal spreads to a neighborhood. Its rank is constant by irreducibility. This justifies specialization of length even at repeated roots and special masses.

## 2. Choice of field

For any sites, masses and admissible nonconstant parts, we may change the two constant terms generically within the stratum to arrange all three conditions below.

1. Both rows are nonzero at **every** grid position $(a_i,b_j)$.
2. Each $F(a_i,w)$ and $G(z,b_i)$ has only simple roots. Constants have none.
3. $F=G=0$ has $d^2$ simple solutions, all outside the site lines.

The first two conditions exclude finitely many values of each shift by evaluation and the univariate derivative test. For the third, the polynomial map with components the two fixed rows has only finite fibers. Homogenization after subtracting any pair of values gives no intersection at infinity, hence no common curve since every projective plane curve meets the line at infinity. Plane Bézout gives length $d^2$ counting multiplicities for every value. The map is dominant and generically separable in characteristic zero. Its Jacobian consequently has full rank at the generic point. The closure of the critical values has dimension at most one, as does the closure of the image of the union of all site lines. Avoiding both proper closed subsets, with the sign corresponding to the chosen shifts, proves the assertion. These exclusions are simultaneous since the shift plane is irreducible.

## 3. All small-mass branches

Fix such a field. Replace $m_i$ by $\varepsilon m_i$, and use one common parameter $\tau$ with
```math
M_0=\operatorname{lcm}_{i}\{p_i,2p_i-q_i\},\qquad \varepsilon=\tau^{M_0}.
```
For each nonzero $\varepsilon$ fix **one** choice of $\tau$. Write $H_i=\varepsilon m_i/r_i^{p_i}$ from now on.

For a sequence of solutions with $\varepsilon\to0$ through nonzero values, the positions are bounded. Otherwise pass to a subsequence with $|z|\to\infty$, $|w|\le |z|$ (or swap), $w/z$ converging, and $w$ converging in $\mathbb P^1$. If $w$ tends to none of the $b_i$, then all $|r_i|\to\infty$ and division by $z^d$ contradicts the leading forms. If $w\to b_j$, (3) divided by $z^{h_j}$ has left side tending to the nonzero restricted coefficient, since $F=O(|z|^d)$, and right side tending to zero. Thus after further extraction we have finite limits of $z,w$ and every $r_i$, using the power equations.

Each root with nonzero limit has $q_i$ possible limiting values and is locally holomorphic in $z,w$ after the limiting value is chosen, by the unit derivative. Such root equations can be eliminated without changing simplicity because the eliminated Jacobian block is invertible. Each vanishing root requires a limiting position on at least one of its two site lines. By the two distinctness assumptions, the alternatives are no such line, the two lines of one site, two lines of different sites, or just one line. In particular there are at most two vanishing roots. In each chart below let $(A,B)$ be $(F,G)$ minus the scaled force summands for all **nonvanishing** roots, expressed by those local holomorphic functions. At $\tau=0$ this pair equals $(F,G)$. When the limit position is fixed, denote its two field values by $`F_*,G_*`$.

### Ordinary positions

With no vanishing root we have $`F_*=G_*=0`$. The $d^2$ positions in §2 have invertible force Jacobian at $\tau=0$. This gives $Qd^2$ simple branches by the implicit function theorem.

### A single site $(a_i,b_i)$

Both $`F_*,G_*`$ are nonzero. Write $p=p_i,q=q_i,m=m_i,r=r_i$. The force and root equations imply
```math
(z-a_i,w-b_i)=r^p(A,B)/(\varepsilon m),\qquad
r^{2p-q} AB=\varepsilon^2 m^2 .
```
Set $s=\tau^{M_0/(2p-q)}$ and $z=a_i+s^q Z$, $w=b_i+s^q W$, $r=s^2 R$. Then
```math
Z=R^p A/m,\qquad W=R^p B/m,\qquad R^{2p-q} AB=m^2 .
```
For nonzero parameter and root the equations give the same local ideal as the originals, using unit multiplication and substituting the force relations in the power equation. The last equation bounds $R$ above and away from zero, and then $Z,W$ are bounded. At parameter zero $A,B$ become constants $`F_*,G_*`$. The last equation gives $2p-q$ distinct nonzero roots and the first two determine $Z,W$. The Jacobian in that order is triangular with diagonal $`1,1,(2p-q)R^{2p-q-1}F_*G_*`$. The number of branches is $(2p_i-q_i)Q/q_i$.

### A crossing $(a_i,b_j)$ with $i\ne j$

Both $r_i,r_j$ vanish in the limit. The map to $((z-a_i)(w-b_i),(z-a_j)(w-b_j))$ has derivative $\operatorname{diag}(b_j-b_i,a_i-a_j)$. Solve for $z,w$ in terms of $r_i^{q_i},r_j^{q_j}$ locally. The two force columns are independent at the limit. Solving their linear system with right-hand side $(A,B)$ gives holomorphic $`H_i^*,H_j^*`$ with respective nonzero limits
```math
G_* /(b_j-b_i),\qquad F_* /(a_i-a_j).
```
Put $r_k=\tau^{M_0/p_k}R_k$ for $k=i,j$. The equations become $`R_k^{p_k}H_k^*=m_k`$, bounding both scaled roots above and away from zero. At parameter zero both $`H_k^*`$ are constant in the scaled variables, so the Jacobian is diagonal with nonzero entries. This gives $p_i p_j Q/(q_iq_j)$ branches for each ordered pair.

### Only one site line

Suppose $w\to b_i$ and $z\to\alpha$ outside all $a_j$. Write $p,q,m,r$ as for a single site. Then $H_i=A/(z-a_i)$ stays bounded, so $G(\alpha,b_i)=0$. By §2 we have $F(\alpha,b_i)\ne0$ and $G_z(\alpha,b_i)\ne0$. Conversely each of the $h_i$ roots $\alpha$ qualifies by the grid and ordinary-zero exclusions. Use the power equation to eliminate $w$ and put
```math
r=\tau^{M_0/p}R,\qquad w=b_i+r^q/(z-a_i).
```
The equations in $(z,R)$ are
```math
B-\frac{w-b_i}{z-a_i}A=0,\qquad R^p\frac{A}{z-a_i}=m .
```
The second equation bounds $R$ above and away from zero along the sequence. At $\tau=0$ the first equation is $G(z,b_i)=0$, independent of $R$. The second gives $p$ distinct nonzero roots at $\alpha$. The Jacobian is triangular with diagonal $G_z(\alpha,b_i)$ and $pR^{p-1}F(\alpha,b_i)/(\alpha-a_i)$. Thus this line contributes $h_i p_i Q/q_i$. Exchanging the coordinates and the rows gives $l_i p_i Q/q_i$ on $z=a_i$.

## 4. Exhaustion and rank

In all charts the eliminated variables have invertible derivative blocks. The remaining operations, including solving a linear force system, scaling variables, clearing powers of nonzero roots and taking row combinations, are invertible local changes or invertible changes of generators for fixed $\tau\ne0$. Thus the implicit function theorem gives one simple solution near each listed scaled tuple at every sufficiently small nonzero parameter. Distinct positions separate the different types. At a fixed position choose disjoint small neighborhoods of the finitely many limiting tuples including all ordinary root choices in scaled coordinates. The changes back are injective there for fixed $\tau\ne0$, with the scaled coordinates and eliminated root choices recovered from the original solution. Any unlisted solutions arbitrarily near parameter zero would yield a sequence as above. The bounds on every scaled variable and the lower bounds for the scaled roots give a convergent subsequence to a listed tuple, contradicting local uniqueness.

The number is therefore
```math
Qd^2+\sum_i(2p_i-q_i)\frac Q{q_i}
+\sum_{i\ne j}p_i p_j\frac Q{q_iq_j}
+\sum_i(l_i+h_i)p_i\frac Q{q_i}.
```
Since $2e_i-1=e_i^2-(e_i-1)^2$, this is (2) in [the theorem](proof.md). It exhibits integrality. Section 1 gives this length on the entire stratum.

The locus on $\mathcal X$ where the square Jacobian in $z,w,r_1,\ldots,r_n$ is singular is closed, with closed image by finiteness. The complement parametrizes simple fibers by the tangent space criterion and Nakayama. We exhibited simple fibers on every stratum. Moreover for **any** fixed masses and sites and any field meeting §2, only finitely many nonzero common mass scalings can give multiple solutions, since the bad set pulls back to a proper closed subset of $`\mathbb C^*`$. The Jordan example in [§5](proof.md) shows why one cannot omit all field qualifications in this last assertion.
