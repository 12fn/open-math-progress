# A further theorem on the maximum

Write $K=\mathrm{RKf}_p$ as in [the main proof](proof.md). The following is an **eventual** answer to the maximum part of Din §8(1). It gives no explicit threshold.

**Theorem.** For all sufficiently large $h$, among catacondensed benzenoids with $h$ hexagons, the unique maximizer up to isomorphism is the starphene with $a+b+c=h-1$ and $\max(a,b,c)-\min(a,b,c)\le1$. Thus the eventual exact maximum is given by the formula in the main proof at these lengths, and
```math
\max K = \frac{32}{243}h^5+O(h^4).
```

We use the usual simply connected hexagonal systems, with no vertex in three hexagons. In fact the upper bounds hold for the abstract family made by gluing hexagons along a tree, with disjoint fusion edges on each hexagon and no additional identifications. A catacondensed benzenoid has this form. Indeed at each vertex there is either one cell or a pair sharing an edge. The cell adjacency graph is connected and if there are $e$ shared edges, the molecular graph has $6h-2e$ vertices, $6h-e$ edges and $h$ bounded faces. Euler gives $e=h-1$. Conversely the balanced starphene exists on the lattice, with three straight rays of centers separated by 120 degrees. Centers in distinct rays at positive steps $u,v$ have squared distance $u^2+uv+v^2>1$ in adjacent-center units. All permutations of the rays are realized by hexagon symmetries.

## 1. Matching ratios

Root a component of the cut cell tree at the edge $e$ exposed by the cut. Include this edge. Let $R$ be its perfect matching count divided by the count after deleting both endpoints of $e$. Equivalently the denominator counts the matchings using $e$. Here and below these counts are positive, as follows by induction.

For a single cell under consideration, attach the neighboring components across disjoint edges. Replace each such component by a weight $R_i$ on the corresponding edge of the cell. This gives the matching partition function up to a common factor, the product of the deleted counts. Indeed the component's vertices away from its two terminals have even cardinality. It must match either neither terminal or both, counting the shared edge as part of the component. These choices count respectively the deleted matchings or all matchings. Compressing a both-terminal choice to its shared edge thus leaves one of the two alternating matchings of the cell. In particular an unshared edge occurs precisely for its alternating class. On that class all factors multiply. This argument also works with an exposed root edge, then assigned weight one.

Number the root cell edges cyclically starting at 0 for the exposed edge. In computing $R$, the even class uses 0, so
```math
R=1+\frac{\text{product of child weights in the odd class}}
{\text{product of child weights in the even class}}.
```
This proves positivity from the leaf case $R=2$. Positions 1 and 5 are excluded. With a child at 3 (a straight continuation) this gives $1+R_3$. Otherwise it gives a number in $(1,2]$. Thus on a ray from a cell, with $s$ consecutive straight degree-two cells before the first leaf, turn or branch, the incoming ratio is $s+\theta$, $`1<\theta\le2`$. A shared edge has reciprocal probability $R_1+R_2-1$ from the two rooted sides. To see this, choose either side to cover both terminals, subtracting the double count of using the shared edge, then divide by the product of deleted counts. In particular every edge is allowed, and each shared edge has resistance $O(h)$.

## 2. A uniform transport bound

Suppress all straight degree-two cells in the cell tree. Label every remaining tree edge $e$ by the number $s_e$ of suppressed cells on it. Put $S=\sum_e s_e\le h$. At a branch $f$, let
```math
L_f=1+R_1R_2R_3,\qquad X_f=s_1 s_2 s_3
```
using the three incident segments. By the cell calculation each of the three unshared edges at $f$ has resistance $L_f$. We have
```math
\sum_f (L_f-X_f)=O(h^2).
\qquad\text{(M1)}
```
Indeed, expand with $R_i\le s_i+2$. Any pair of distinct segments occurs together at most once, each segment has at most two ends, and there are at most $h$ cells.

The total resistance of all shared edges and of all unshared edges away from branches is $O(h^2)$. Shared edges already satisfy this estimate. At a leaf the unshared resistances are at most $1+R_1$, at a turn at most $1+R_1R_2$, and the sum for turns is $O(h^2)$ by the same pair argument. Along a segment with $s$ straight cells, the cell at position $i=1,\ldots,s$ has two incoming ratios between $i$ and $i+1$ and between $s+1-i$ and $s+2-i$, respectively. Its two shared edges are opposite. The unshared resistances are therefore bounded by
```math
1+(s+1)/i + (s+1)/(s+1-i).
```
This gives even $O(h\log(h+1))$ for all straight cells.

Assign each molecular vertex to a containing cell. For a given pair of vertices, follow the unique cell path between their assigned cells. At each interface use an arbitrary fixed endpoint of the shared edge as transfer vertex, and within each cell send one unit between the designated vertices (zero if they coincide). In a nonbranch cell use a simple path. At a branch the vertices lie on one or two of the three shared edges. Within one such edge just use it. Between two, after contracting the shared edges conceptually to three points, send $2/3$ along the direct link and $1/3$ along the two-link route. Lift the two routes to simple paths inside the hexagon along shared edges as necessary. Thus the cost on the three unshared edges is at most $2L_f/3$, and each shared edge carries at most one unit within a cell. The overall flows add to the required divergence. Only shared edges may be charged by two cells, with absolute total current at most two. For any unit flow its energy bounds resistance from above, by summing $2I_e\Delta V_e-p_e(\Delta V_e)^2\le I_e^2/p_e$ and using the variational formula.

For a branch $f$ let $N_f$ count vertex pairs whose assigned path includes $f$. Within the three components of the cell tree minus $f$, let the assigned vertex counts be $b_1,b_2,b_3$. The pairs crossing between them number $`\sum_{i<j}b_i b_j\le n^2/3`$ by the sum of squares inequality. Pairs with an endpoint assigned to $f$ add at most $6n$, where $n=4h+2$. Consequently
```math
K\le \tfrac23\sum_f N_f L_f + O(h^4)
\le \tfrac23(n^2/3+6n)\sum_f L_f+O(h^4).
\qquad\text{(M2)}
```

## 3. Concentration of the cubic sum

For nonnegative masses $x_e$ of total at most 1 on segments, $F=\sum_f x_1x_2x_3\le1/27$. More generally this holds for a collection of triples with each pair in at most one triple, each index in at most two triples, and no four indices pairwise occurring together. Our triples have these properties since pairwise incident edges of a tree have a common endpoint, and degree is at most three.

For finite support, if two positive indices do not occur together, move their combined mass to the one with larger partial derivative (either in a tie). This cannot decrease $F$, which is affine in these two variables together. Continue until the support is pairwise adjacent, hence has at most three indices, and apply AM–GM. Equality requires just one positive triple of equal weights. Indeed if a reduction passed through support size four at equality, at most one triple could lie in those four, since two triples would require at least five indices. Its mass would be less than one.

We need the following stability statement, including when the number of segments varies. If $F\to1/27$, some triple has mass tending to one, with all three entries tending to $1/3$. To verify this, assume a sequence violating this conclusion by a fixed tolerance. Sort masses decreasingly, pad by zeros and pass to a diagonal subsequence on which each coordinate converges and membership of each fixed triple stabilizes. The three combinatorial properties persist (a forbidden configuration has finite witnesses). Terms involving an index greater than $k$ have total at most $1/(2(k+1))$, since each such term can be bounded by $1/(k+1)$ times the product on the other pair, and no pair repeats. The limit has mass at most 1 and value $1/27$. The bound itself holds for infinite support by truncation. At equality the mass must be one by scaling, and moving mass in either direction between any two positive indices shows their derivatives are equal. Multiplying by the masses and summing gives common derivative $3F=1/9$. This is impossible on infinite support. Outside the finitely many triples touching the first $k$ indices, derivatives of indices incident only with tail triples are at most $2/(k+1)^2$. Thus finite-support equality applies and contradicts the violation.

Use $x_e=s_e/h$. By (M1) and (M2),
```math
K\le \tfrac23(n^2/3+6n) h^3 F+O(h^4).
```
Conversely, in any starphene contracting each entire arm (including its root pair) gives a triangle of resistance $M$ per link. Restricting voltages to be constant on arms gives
```math
K\ge B(a,b,c):=\tfrac23 M\sum_{i<j} n_i n_j,\qquad
n_i=4a_i+2,\quad M=1+\prod_i(a_i+1).
\qquad\text{(M3)}
```
Indeed a triangle has resistance $2M/3$ per pair. For balanced arms the lower bound is $32h^5/243+O(h^4)$ and the upper bound has the same leading term. Hence for any sequence of maximizers as $h\to\infty$, $F\to1/27$ and there is a branch $f$ with three incident lengths $s_i=h/3+o(h)$.

## 4. Excluding hidden turns and branches

On this sequence cut at $f$. Each side consists of the $s_i$ straight cells, then a first nonsuppressed cell, then possibly other cells. Write
```math
d=h-4-\sum_i s_i=o(h).
```
This counts exactly the other cells. If $d=0$ we have a starphene. Suppose along a subsequence $d\ge1$.

Refine the unit flow bound as follows. Partition the graph vertices into the three rooted components including the two shared vertices on each side of $f$. These are disjoint and exhaustive because the three shared edges cover the six vertices of $f$. Assign each vertex to a cell on its side. Within one side the path misses $f$, so at most $n^2/3$ pairs use $f$.

All shared edges in the three long segments including the end interfaces number $O(h)$, but a per-edge $O(h)$ bound could be too expensive. **In these straight cells route along the rails**, using no shared edges. More precisely, whenever a cell path passes through consecutive straight cells, choose the transfer vertices consistently on one rail across that run. If a run contains an endpoint of the path, it may require a change of rail, made on an end shared edge of the endpoint cell. If both endpoints occur in one straight cell a single such change suffices. Each straight cell consists of the two opposite shared edges and two two-edge rails, so this construction needs at most two changes in all. Neighboring nonstraight cells accommodate any chosen transfer vertex by the routing in §2. There are $4+d$ nonstraight cells, so the total shared-edge cost per pair is $O(h(d+1))$.

Unshared straight-cell costs remain $O(h\log(h+1))$. For the other nonsuppressed cells except $f$, at most one incident segment per cell is among the three long ones, since the suppressed tree is simple. The sum of the remaining segment lengths is at most $d$. The sum over those cells of products of incident $(s_e+2)$ is $O(h(d+1)^2)$. Indeed for the three far endpoints of the long segments use $O(h)$ times two factors at most $d+2$ each (absent factors count as one). Elsewhere the sum of all incident factors is $O(d+1)$ by counting endpoints, so products of up to three factors sum to $O((d+1)^3)$. These estimates include leaves and turns. Thus
```math
K\le \tfrac23(n^2/3)L_f + O\big(h^3\log(h+1)+h^3(d+1)^2\big).
\qquad\text{(M4)}
```

By AM–GM, $L_f\le1+((h+2-d)/3)^3$. In the balanced starphene $`M_*=1+((h+2)/3)^3+O(h)`$, by rounding with deviations summing to zero, and $\sum n_i n_j$ over $`i<j`$ equals $n^2/3-O(1)$. Hence $`M_*-L_f\ge c_0 d h^2`$ for some absolute $c_0>0$ eventually, by expanding the cubes and using $d=o(h)$. The error in (M4) is $o(dh^4)$, as is the rounding loss $O(h^3)$ from the pair count in (M3). This contradicts maximality. Every sufficiently large maximizer is therefore a starphene.

## 5. Rounding the arms

The preceding argument gives $a_i=h/3+o(h)$ for a sequence of maximizing stars. The remaining issue is a discrete one. We show that after subtracting (M3), moving a few rings changes the residual by $o(h^3)$, while the leading expression has a gap of order at least $h^3$.

Use the notation of the [main formula](proof.md), with root index 0. Here $M\asymp h^3$, $P_i\asymp h^2$. For one arm of length $l$ put $x=l+1$, $z=2l+1$, $\epsilon=1/P_i$, $H_l=\sum_{k=1}^l 1/k$. Its longitudinal sum satisfies
```math
L(l)=x\{8l^2+z(n-2z)H_l\}+O(h+\log h).
\qquad\text{(M5)}
```
Indeed the two reciprocal rail conductances in step $j$ are $(x+\epsilon)/(l-j)$ and $(x+\epsilon)/(j+1+\epsilon)$, $`0\le j<l`$. Replacing $\epsilon$ by 0 costs at most $O(h^2\epsilon(H_l+x\sum_{k\le l} k^{-2}))$, using the $O(h^2)$ numerators. The even terms after division by $x$ sum to $2nl-4l(l+1)$. For the odd ones expand $(z-2k)(n-2z+4k)/k$ with $k=j+1$. This gives (M5).

For the transverse matrix $A$ of this arm write $G=A^{-1}$, $r=2G_{00}$ and $r'=-2\sum_j G_{0j}^2$. We record
```math
\mathrm{tr}\,G=o(h^2),\qquad r/h\longrightarrow \gamma
\qquad\text{(M6)}
```
with the *same* constant for every such near-balanced sequence. For the first assertion, view $A$ as the grounded Laplacian of the column path with conductances $2/(x+\epsilon)$ to ground at even positions. The diagonal $G_{jj}$ is resistance to ground, by completing the square. It is $O(h)$ everywhere, by moving at most one step to an even site and then to ground. Away from the first and last $\lceil h^{2/3}\rceil$ columns, spread one unit evenly to $\lfloor h^{1/3}\rfloor$ consecutive even sites nearby and then to ground. They may all be taken to the right within $2\lfloor h^{1/3}\rfloor$ steps. All rail resistances used are $O(h^{1/3})$ by the displayed reciprocals above, currents on the path are at most one and the ground-edge cost is $O(h^{2/3})$ in total. This proves even $`\mathrm{tr}\,G=O(h^{5/3})`$. Also $`|r'|\le 2(\mathrm{tr}\,G)^2`$ by positive definiteness.

For the second assertion minimize the energy of $(x+\epsilon)A$ with root value one. Its minimum $m_l(\epsilon)$ equals $(x+\epsilon)/G_{00}$ by the constrained square completion (the minimizing vector is $G e_0/G_{00}$). Eliminate the odd sites by two resistors in series. On the $l+1$ remaining sites the ground conductance is 2 and the edge from $j$ to $j+1$ has conductance
```math
(l-j)(j+1+\epsilon)/(l+1+\epsilon).
```
At $\epsilon=0$ these coefficients increase with $l$ for each fixed $j$, and adding a last site contributes only nonnegative energy. Thus $m_l(0)$ is increasing, between 2 and 3 by the root term and the test vector supported at 0. For $\epsilon\ge0$ the conductances lie between their zero-parameter values and $(1+\epsilon)$ times those values. Hence $m_l(\epsilon)$ has the same positive limit, as $\epsilon\to0$ and $l\to\infty$. Now $r/h=2(x+\epsilon)/(h m_l(\epsilon))$, proving (M6).

In the main formula the transverse sum $`n\sum_i(\mathrm{tr}\,G_i+r_i'/T)`$ is $o(h^3)$ by (M6) and $T\ge3M$. With $S_r=\sum_i r_i$, the remaining factor for an arm pair is
```math
D_{ij}-D_{ij}^2/T-(r_i+r_j)/4
= 2M/3 + S_r/9 -(r_i+r_j)/12 + O(h^2/M),
```
by expanding $1/(3M+S_r)$ to first order with remainder $O(S_r^2/M^3)$. Consequently the sum of these pair terms weighted by $n_i n_j$, minus $B$, divided by $h^3$, converges to a universal constant on near-balanced sequences. This follows since $n_i/h\to4/3$ and $r_i/h\to\gamma$.

Let $V=\sum_i(a_i-(h-1)/3)^2$ and use stars on quantities for the balanced triple. The balanced triple minimizes $V$ by pairwise smoothing. For an unbalanced triple $`V-V_*\ge2`$, since a unit transferred from the largest arm to the smallest reduces $V$ by at least 2. Put $t=(h+2)/3$. Expanding $\prod_i(a_i+1)$ gives $t^3-tV/2$ plus a product of deviations bounded by $V^{3/2}$. Since $V=o(h^2)$ and $`V_*\le 2/3`$, we have $`M_*-M\ge c_1 h(V-V_*)`$ for some absolute $c_1>0$ eventually on any unbalanced subsequence. The pair count is exactly $n^2/3-8V$. Thus $`B_*-B\ge c_2 h^3(V-V_*)`$ there.

By (M5) and (M6) the whole residual $K-B$ is $O(h^3\log h)$, forcing $V=O(\log h)$ for any maximizing sequence. But now the main expression in (M5) changes by only $O(h^2\log h)$ per unit change of $l$ with $n$ fixed, by the polynomial differences and $H_{l+1}-H_l=1/(l+1)$. There are only $O(\sqrt{\log h})$ units of difference from balanced arms. So the longitudinal sums differ by $o(h^3)$, and the other residuals differ by $o(h^3)$ as just proved. This contradicts the gap for every unbalanced subsequence and proves the theorem.
