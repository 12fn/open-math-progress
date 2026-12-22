# A second count by scaling all masses

This gives explicit starting data for continuation, and a separate proof of the generic count and simplicity. It uses neither the product surface nor its intersection formula. Use the notation and hypotheses (1)–(2) of [the main proof](proof.md), and replace $m_i$ by $\varepsilon m_i$. The masses in the formulas below are the unscaled ones. Fix the centers and their nonzero mass vector.

**Claim.** For all sufficiently small nonzero complex $\varepsilon$ every signed solution is simple. They are exhausted by the following groups, where the size is per limit position.

| Limit $(z,w)$ | Number of positions | Size of each group |
|---|---:|---:|
| $(0,0)$ | $1$ | $2^n$ |
| $(a_i,b_i)$ | $n$ | $4\cdot 2^{n-1}$ |
| $(a_i,b_j)$ with $i\ne j$ | $n(n-1)$ | $9\cdot 2^{n-2}$ |

The last row is absent when $n=1$. Thus the total is
```math
2^n+4n2^{n-1}+9n(n-1)2^{n-2}
=2^{n-2}(9n^2-n+4).
```
The limiting equations below specify the branches with the common parameter $\varepsilon=\tau^6$. At each stage choose a **single** value of $\tau$ for the given $\varepsilon$. The roots of the limiting equations already account for all the choices.

## Exhausting the limits

For any sequence of solutions with $\varepsilon\to0$, take a subsequence with $z,w$ converging in the Riemann sphere. Write $h_k=\varepsilon m_k/r_k^3$. Suppose $z\to\infty$. If $w$ does not tend to any $b_j$, then $|r_k|\to\infty$ for all $k$, contradicting
```math
1=\sum_k h_k(1-a_k/z).
```
If $w\to b_j$, all other $h_k$ tend to zero. Then $h_j\to1$ by this equation, and the other force $w=\sum_k h_k(w-b_k)$ gives $b_j=0$, again impossible. The transposed argument rules out $w\to\infty$.

Now $z,w$ and the $r_k$ are bounded, so pass to finite limits of all coordinates. At most two distances can go to zero. If just one goes to zero and just one component of its numerator goes to zero, the other force bounds its $h_k$ since the other summands tend to zero. This would force the position coordinate in the vanishing component to go to zero, contradicting (2). Thus the only limits are the three rows above. Any nonvanishing distance has two choices of limiting sign and can be eliminated locally as a holomorphic function of $z,w$ by the implicit function theorem. Such eliminations preserve simplicity by the invertible diagonal Jacobian in these distances.

## The three sets of starting equations

**Ordinary points.** If all limiting distances are nonzero, both forces give position zero in the limit. Each $r_k^2=a_k b_k$ has two choices there. The reduced force map at zero mass is $(z,w)$, with identity Jacobian. Each choice gives one simple branch.

**One vanishing distance.** At $(a_i,b_i)$ write $A,B$ for $z,w$ minus their respective force sums over $k\ne i$. They tend to $a_i,b_i$. At every solution
```math
(z-a_i,w-b_i)=\frac{r_i^3}{\varepsilon m_i}(A,B),
\qquad r_i^4 A B=\varepsilon^2 m_i^2
```
by the distance relation and $r_i\ne0$. With $s=\tau^3$, so $s^2=\varepsilon$, put
```math
z=a_i+sZ,\quad w=b_i+sW,\quad r_i=sR.
```
The scaled variables are bounded with $R$ bounded away from zero by the displayed identities. The local equations become
```math
Z=R^3 A/m_i,\qquad W=R^3 B/m_i,\qquad R^4 A B=m_i^2.
```
These are equivalent as local equations for $s\ne0$, by unit rescalings and substitution of the first two into the distance equation. At $s=0$ the functions $A,B$ are constant $a_i,b_i$. There are four distinct nonzero choices of $R$ and then unique $Z,W$. The Jacobian is triangular with diagonal $1,1,4R^3 a_i b_i$ when written with the right sides subtracted in the first two equations. This gives four simple branches for each of the $2^{n-1}$ choices of the other roots.

**Two vanishing distances.** At $(a_i,b_j)$, $i\ne j$, the vector equation for $h_i,h_j$ has columns
```math
(z-a_i,w-b_i)^t,\qquad(z-a_j,w-b_j)^t.
```
They are independent in the limit, so the two coefficients converge to
```math
H_i=\frac{b_j}{b_j-b_i},\qquad H_j=\frac{a_i}{a_i-a_j},
```
both nonzero. The map $(z,w)\mapsto((z-a_i)(w-b_i),(z-a_j)(w-b_j))$ has invertible derivative there, with diagonal $b_j-b_i,a_i-a_j$ and zero off-diagonal. Thus $z,w$ can be solved locally in terms of $r_i^2,r_j^2$. Put $s=\tau^2$, so $s^3=\varepsilon$, and $r_i=sR_i,r_j=sR_j$. The scaled variables are bounded and bounded away from zero as $R_k^3=m_k/h_k$ for $k=i,j$. Resolve the two-column force equation with the other forces moved to the left, obtaining holomorphic functions $`h_k^*(z,w,\varepsilon)`$ with limits $H_k$. After substituting the solved position, the equations are
```math
R_i^3 h_i^*=m_i,\qquad R_j^3 h_j^*=m_j .
```
Again these are invertible local reductions for $s\ne0$. At $s=0$ we have two independent cubics with nonzero constants, giving nine solutions with invertible diagonal Jacobian for each of $2^{n-2}$ sign choices.

In every group the holomorphic implicit function theorem now supplies exactly one simple solution near each scaled limit for every sufficiently small parameter. Within a group the rescalings are injective for fixed $\tau\ne0$ and the distinct scaled limits have disjoint neighborhoods. Different groups have distinct position limits. If there were additional solutions for arbitrarily small parameters, a sequence of them would have a subsequence in one of these same neighborhoods by boundedness and the derived limiting equations, contradicting local uniqueness. This proves the claim.

For fixed real centers, positive masses and sufficiently small positive scaling, this also counts the **real positive-distance** solutions. Choose $\tau>0$ here. At the origin limit there is one choice of all positive distances. At a center the three nonpositive or nonreal fourth roots cannot give positive distances for small scaling, and the positive fourth root with the other distances positive gives one real solution. Indeed for positive real $s$ each indicated limiting tuple is fixed by $(z,w,r)\mapsto(\bar w,\bar z,\bar r)$, so its unique branch is fixed too. A mixed limit $(a_i,b_j)$ cannot be real when $i\ne j$. Hence there are $n+1$ on this sheet.

## Why this implies a generic degree on its own

For a fixed integer $N$, the condition that there are exactly $N$ distinct signed solutions, each with nonsingular Jacobian in the original variables, is constructible by Chevalley's theorem. Use the existence of $N$ pairwise distinct nonsingular solutions and exclude the existence of $N+1$ pairwise distinct solutions, clearing denominators on the open locus. Take $N$ equal to the displayed total. On every scaling line the constructible condition holds on a punctured complex neighborhood of zero by the claim. Its preimage on $`\mathbb C^*`$ is thus Zariski dense there, and its closure in parameter space contains the whole line with nonzero scaling. These lines cover the parameter open set (2), which is irreducible. A dense constructible subset of it contains a nonempty Zariski open set, since it is a finite union of locally closed sets. This recovers the generic assertion. The intersection proof additionally treats the multiplicities at all specialized data in (2).
