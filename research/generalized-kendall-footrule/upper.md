# The sharp upper bound for directed slots

> **Checking status** — written by an AI referee and checked by two more AI sessions. The second referee wrote this matching argument. The AI session building the page checked each step, including the two possible uses of each inversion, the reflection and the small sizes. It also wrote and ran [an independent integer check](checks/routes.py) through seven items. No human review or Lean proof.

Use the [directed slot sum](slots.md) with unit weights and any pseudometric $`d`$. The permutation $`s`$ gives ranks by item. There is no inverse averaging.

**Theorem (upper constant in $`T\le C K`$).** For the directed slots the least upper constant is 2 at $`n=2`$, 3 at $`n=3`$ and 4 for every $`n\ge4`$. Exhaustive exact LPs through seven items suggested this pattern. The two directions of motion each cost at most $`2K`$ by the matching argument below. At $`n=1`$ both costs are zero and ratios are undefined.

## Rightward payments

**Proof.** Consider just payments by rightward movers. For a payer $`j`$ the term $`d(j,i)`$ occurs exactly when $`j\le s(i)<s(j)`$. If $`i>j`$, charge that cost directly to inversion $`(j,i)`$. Otherwise $`i<j`$. Define the lists
```math
U_j=\{i<j\mid s(i)\ge j\}\quad\text{in decreasing order of }s(i),
\qquad
V_j=\{k\ge j\mid s(k)<j\}\quad\text{in increasing order of }s(k).
```
They have the same size by conservation across the cut before $`j`$. Match equal list indices. These lists use **all** items across the cut, even ones giving no term at $`j`$. For a charged term with $`i<j`$, let $`k`$ be the mate of $`i`$. Then
```math
i<j<k,\qquad s(k)<j\le s(i)<s(j).
```
Indeed $`k=j`$ is impossible since $`j`$ moves right. Route $`d(j,i)\le d(j,k)+d(i,k)`$ to the two indicated inversions.

An inversion $`(u,v)`$ is charged at most once in each of two roles.

1. **Payer $`u`$.** A direct charge requires $`s(v)\ge u`$, while a routed charge with $`j=u,k=v`$ requires $`s(v)<u`$. These are disjoint, and the matching at $`u`$ is injective.
2. **Earlier item $`u`$.** Suppose $`i=u`$ is matched to $`k=v`$ for terms at $`j<j'`$. At $`j'`$ the index of $`i`$ in $`U`$ must strictly increase. Every old predecessor has final rank greater than $`s(i)\ge j'`$ and remains a predecessor, and $`j`$ becomes a new predecessor since $`s(j)>s(i)`$. Meanwhile the index of $`k`$ in $`V`$ cannot increase. Every predecessor at $`j'`$ has label at least $`j'`$ and rank below $`s(k)<j`$, so it was already a predecessor at $`j`$. Equal indices at both matches are impossible.

This bounds all rightward payments by $`2K`$.

## Leftward payments

Reflect both axes by $`\rho(t)=n+1-t`$, using $`\rho s\rho`$ and distances $`d(\rho(u),\rho(v))`$. Inversions retain their costs and the original leftward intervals become rightward intervals with the same endpoint convention. A slot $`x`$ with $`s(j)<x\le j`$ is carried to $`\rho(j)\le\rho(x)<\rho(s(j))`$. Its final occupant becomes $`\rho(o(x))`$. This also handles a payment at the home rank. Thus leftward payments also cost at most $`2K`$. Adding proves the claim.

## Sharpness

For positive distances and a nonidentity permutation the bound 4 is strict. An adjacent descent gives an inversion with no intermediate $`j`$, so the second role is unavailable for that inversion. Thus the rightward estimate alone saves at least the positive cost of that inversion.

The [four-item example](slots.md#5-directed-slots-can-cost-more-than-three-times-kendall) gives $`T/K=(4q+2)/(q+2)\to4`$. Append fixed points in the first block to cover all larger sizes. Equivalently, set within-block distances to zero and cross distances to one to attain 4 for a pseudometric.

For $`n=2`$ the only swap costs $`2K`$. For $`n=3`$ all transpositions cost at most $`2K`$, and up to reflection the only other case is $`(2,3,1)`$. Here $`K=d_{13}+d_{23}`$ and $`T=2d_{13}+d_{23}+d_{12}\le3K`$ by a triangle. Taking $`d_{12}=d_{13}=1`$, $`d_{23}=\varepsilon\downarrow0`$ proves sharpness of 3. Indeed the adjacent transpositions give $`T=2K`$, and the long transposition on three items gives $`T=K+d_{13}`$. In the three-cycle calculation $`T\le3d_{13}+2d_{23}`$, so equality at positive $`K`$ needs a zero distance. At $`\varepsilon=0`$ the displayed family attains it.

## Independent finite check

For each order of final occupants through seven items, [routes.py](checks/routes.py) enumerates slot payments and inversions. It checks that each matched edge is an inversion and that neither role repeats within either direction. It also finds a second certificate without using the matching. Give each inversion $`C`$ copies. For every slot payment from $`i`$ to $`j`$, reserve an unused path from $`i`$ to $`j`$ in this multigraph. The program verifies all endpoints and edge multiplicities. Each reserved path costs at least the payment by the triangle inequality. Interchanging the demands and the available edges, with one copy per slot payment, verifies the [lower bound](slots.md) independently. These checks use no choice of distances.

The second referee's [exact linear programs](audit-slot/AUDIT.md#exact-counterexample-search) use nonnegative distances with all triangles and a unit cap on the denominator. Exact linear programming over the closed pseudometric cone gives $`\sup K/T=1/2`$ at $`n=2`$ and $`1`$ at each $`3\le n\le7`$, excluding zero denominators. The same suprema hold over positive off-diagonal metrics. For those metrics the value 1 is approached only as a limit. The identity has $`K=T=0`$. The same suprema for $`K/T`$ at larger sizes follow from [Theorem 1](slots.md) and its examples.
