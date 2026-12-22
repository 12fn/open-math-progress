# Exponential accuracy of an even-trace pressure bracket

All logarithms are natural. We use the free patches and marked cylinders of the [supplied base proof, §§1–3](base/proof.md). The strip argument goes back to [Calkin and Wilf](https://doi.org/10.1137/S089548019528993X) and [Zhang](https://arxiv.org/abs/0810.0866). For background on hard-core tree methods, periodic approximations and the limits of the literature search see PRIOR.md (unpublished note). We give the comparison and all decay estimates directly.

## 1. The estimate

At each grid point there is a port for each incident grid edge. Across a grid edge join its two ports. Within a grid point join every horizontal port to every vertical port. There are no other adjacencies. This is the square–octagon lattice, with a four-cycle at each full grid point. Keep just the indicated ports also at the boundary, so that missing grid edges give no ports. Use weight $\lambda^{|I|}$ for each independent set $I$, including weight one for the empty set.

Let $F(m,n)$ denote the partition function on the grid $[0,n]\times[0,m]$ in integer coordinates. There are $4mn+2m+2n$ ports. Write $Z_m(w)$ for the partition function on $(\mathbb Z/w)\times[0,m]$ with the same construction, $w\ge4$. It has $4mw+2w$ ports, with one fixed origin. For $\lambda\ge0$ put
\[
 P=\lim_{m,n\to\infty}\frac{\log F(m,n)}{4mn+2m+2n},
 \qquad b_w=\lim_{m\to\infty}\frac{\log Z_m(w)}m .
\]

**Theorem.** These limits exist. For even $w\ge4$,
\[
 L_w:=\frac{b_{w+2}-b_w}{8}\le P\le
 U_w:=\frac{b_{w+2}}{4(w+2)}.
\]
To give error bounds, choose $\beta$ satisfying
\[
 0<\beta\le 27/50,\qquad
 0\le\lambda\le\Lambda\le \frac{27\beta}{(2-\beta)^3}.
\qquad\text{(1)}
\]
Define
\[
 S=2\beta^3,\quad T=2\beta^2+\beta^4,\quad a=\frac{T}{1-S},
 \quad Q=S+Ta,\qquad D_j=\sqrt{6\Lambda(\beta+Q)Q^{j-2}} .
\qquad\text{(2)}
\]
Here $S,T>0$, and $S+T<1$ by substitution at $27/50$ and monotonicity. Thus $0<a<1$ and $0<Q<1$. Then
\[
 \begin{split}
 0\le b_w-4wP&\le D_w,\\
 0\le P-L_w&\le D_w/8,\qquad
 0\le U_w-P\le D_{w+2}/(4(w+2)),\\
 0\le U_w-L_w&\le D_w/8.
 \end{split}\qquad\text{(3)}
\]
For $\Lambda>0$ the last expression is $C e^{-cw}$ with
$C=\sqrt{6\Lambda(\beta+Q)}/(8Q)$ and $c=\tfrac12\log(1/Q)$.
One may also use $\lambda$ itself instead of $\Lambda$ in $D_j$.

* At $\beta=1/2$ one can take $\Lambda=4$. Then $S=1/4$, $T=9/16$, $a=3/4$, $Q=43/64$, and $6\Lambda(\beta+Q)=225/8<64Q^2$. Hence **$U_w-L_w\le (43/64)^{w/2}$**.
* At $\beta=53/250$ one can take $\Lambda=1$. Substitution gives $Q<1/36$ and $6(\beta+Q)<64/36$. Hence **$U_w-L_w\le6^{1-w}$** throughout $[0,1]$.
* At $\beta=27/50$ the allowed upper activity is $1822500/389017>4.68$.

For instance, to ensure error at most $\epsilon>0$ it suffices to use the smallest even integer at least $\max(4,\log(C/\epsilon)/c)$. The stopping rule concerns exact strip pressures. Any numerical errors in evaluating them must be handled separately.

## 2. Weighted strips and limits

At $\lambda=0$ every partition function is one, both limits and both endpoints are zero, and all claims follow. Assume $\lambda>0$. A column state $q$ specifies on each of $m$ vertical grid edges whether neither, the first, or the second port is occupied. Let $d(q)=\lambda^{|q|/2}$ where $|q|$ counts chosen ports, and write $s_i(q)$ for the bit indicating any chosen vertical port at level $i$. For consecutive states define
\[
 K=\begin{pmatrix}1+2\lambda&1+\lambda\\1+\lambda&1\end{pmatrix},
 \qquad
 T_m(q,q')=d(q)d(q')\prod_{i=0}^m K_{s_i(q),s_i(q')}.
\]
A horizontal edge contributes one for neither endpoint, plus $\lambda$ for each allowed single endpoint. The choices on these edges are conditionally independent since there are no between-edge adjacencies among horizontal ports. Interior states receive two half weights. Thus
\[
 F(m,n)=d^t T_m^n d,\qquad Z_m(w)=\mathrm{tr}(T_m^w).
\]
The trace closes all horizontal edges, with no quotient by rotation. Taking cyclic row states on the $w$ horizontal edges instead gives $Z_m(w)=e^t B_w^m e$, where $e$ gives the corresponding half weights and $B_w$ uses the same rule with $w$ grid points around the cycle. In particular both free ends receive their full weight. The matrices are real symmetric and strictly positive. By Perron–Frobenius and the nonzero projection of $e$ onto the positive Perron vector, $b_w=\log\rho(B_w)$. At activity one this is exactly the base matrix.

Write $r_m=\rho(T_m)>0$. Then for $n\ge1$
\[
 \min(1,\lambda)^m r_m^n \le F(m,n)\le (1+2\lambda)^m r_m^n .
\]
Indeed, the sum of the nonnegative entries of $T_m^n$ dominates its Frobenius norm, which is at least $r_m^n$. Each pair of end weights is at least $\min(1,\lambda)^m$. For the upper bound use the operator norm and $\|d\|_2^2=(1+2\lambda)^m$. Thus with $p_m=\log r_m/m$ and $K_0=\max(|\log\lambda|,\log(1+2\lambda))$,
\[
 \left|\frac{\log F(m,n)}{mn}-p_m\right|\le K_0/n.
\]
Rotation gives $|p_m-p_n|\le K_0(1/m+1/n)$, so $p_m$ converges. The joint limit of $\log F(m,n)/(mn)$ equals its limit and the vertex count divided by $mn$ tends to four. This proves $p_m\to4P$.

For even $w$ the real eigenvalues, raised to even powers, give
\[
 r_m^{w+2}\le Z_m(w+2)\le r_m^2 Z_m(w),\qquad r_m^w\le Z_m(w).
\qquad\text{(4)}
\]
Taking logs, dividing by $m$ and passing to the limit proves the bracket and nonnegativity of $\delta_w=b_w-4wP$. It remains to bound $\delta_w$ from above.

## 3. Message comparison with squared errors

In any residual induced graph $G$ let $R(G,v)$ be the total weight with $v$ occupied divided by that with $v$ empty. Write $Z(G)$ for its partition function. Fix an order $u_1,\ldots,u_d$ of the neighbors at each call and use children
\[
 G_i=G-\{v,u_1,\ldots,u_{i-1}\},\qquad R_i=R(G_i,u_i).
\]
Then
\[
 \log Z(G)-\log Z(G-v)=\log(1+R(G,v)),\qquad
 R(G,v)=\lambda\prod_{i=1}^d(1+R_i)^{-1}.\qquad\text{(5)}
\]
In fact the ratio is $\lambda Z(G-N[v])/Z(G-v)$, and deletion of the neighbors in order telescopes. This recursion terminates since a vertex is removed at every step. The graph has maximum degree three and the parent has been removed at every nonroot call, so there are at most two children there.

Use the standard potential $x=\mathrm{arsinh}\,\sqrt R$. Every message belongs to $[0,\sqrt\lambda]$ by (5) and $\sinh x\ge x$ for $x\ge0$. Compare two calls with the same number and matching order of children, denoting their message differences by $\Delta$ and $\Delta_i$. We claim
\[
 \begin{array}{ll}
 \Delta^2\le\beta\sum_i\Delta_i^2 & (d\le2),\\[2mm]
 \big(\Delta\log(1+R)\big)^2\le6\beta\sum_i\Delta_i^2 & (d\le3).
 \end{array}\qquad\text{(6)}
\]
Here $\Delta\log(1+R)$ means the difference of the two log factors. One may pad with zero input messages.

Indeed the update on input messages $x_i$ is
\[
 f(x_1,\dots,x_d)=\mathrm{arsinh}\,\left(\sqrt\lambda\prod_i(\cosh x_i)^{-1}\right).
\]
Its partial derivatives are $-\tanh f\,\tanh x_i$. Put $p=\tanh^2 f=R/(1+R)$ and $p_i=\tanh^2 x_i$. For any pair take $s=\sqrt{(1-p_i)(1-p_j)}$. Then $0\le s\le1$, $p_i+p_j\le 2(1-s)$ by AM–GM and $R\le\Lambda s^2$. Therefore
\[
 p(p_i+p_j)\le\frac{2\Lambda s^2(1-s)}{1+\Lambda s^2}\le\beta .\qquad\text{(7)}
\]
The last inequality is equivalent to $\Lambda s^2(2-\beta-2s)\le\beta$. With $u=(2-\beta)/3$, use
$u^3-s^2(3u-2s)=(s-u)^2(2s+u)\ge0$ and (1).
For two inputs (7) bounds the squared gradient norm by $\beta$. For three, summing over the three pairs and dividing by two bounds it by $3\beta/2$. Finally $\log(1+R)=2\log\cosh f$ has derivative with respect to $f$ bounded in absolute value by two. The mean value theorem along a segment and Cauchy–Schwarz prove (6).

## 4. Comparing one deletion on two cylinders

Fix $m,w\ge1$ with $w\ge4$, and a positive integer $k$. In the cylinder of width $w$, mark the east port at column $w-1$ on each of the $m+1$ levels. Delete these ports one at a time in order of increasing level. In the cylinder of width $kw$, project columns modulo $w$, preserving levels and port directions. This map is a bijection on each vertex's neighbor set onto that of its image, even at the free ends. For each base deletion delete the $k$ lifts in any order before moving to the next level.

Compare the call (5) for the base deletion with the call for **any** of these $k$ deletions. The initial deletions on the large cylinder are all lifts of previously deleted levels' marked ports, together with some other lifts of the current root. In the recursion order all within-point neighbors before the across-edge neighbor, breaking ties by a fixed order of compass directions.

Call a step of the recursion horizontal if it crosses a horizontal grid edge. Within-point steps never count. Compare the two trees down each branch until the branch has made $w-1$ horizontal steps, stopping immediately upon the last such step. Up to these stops the trees agree, in the sense that at every node with fewer than $w-1$ such steps the ordered child lists correspond exactly. Here is the verification.

* Start at the chosen lift, and give each visited column an integer coordinate by following the steps before reduction modulo $w$ or $kw$. At a node reached with $h\le w-2$ horizontal steps, the range of coordinates on the path including **any one candidate next step** has length at most $h+1\le w-1$ (maximum minus minimum).
* Besides initial deletions, the only vertices removed along this branch are ancestors and earlier siblings in (5). Each removed sibling is at the same grid point as its parent, since the only across-edge neighbor is last. All removed vertices therefore have coordinates in the same range, aside from the initial deletions. Within this range, equality of projected columns implies equality of integer coordinates. Together with level and direction this tests equality of vertices in either graph identically.
* The earlier levels' initial deletions correspond everywhere. A candidate projecting to the current root can only be the chosen lift within this range, so deletion of some other lifts cannot change the test. These observations, starting from the root and applying the neighbor bijection at each call, prove agreement by induction.

At a stopped node no child correspondence is required and its squared message difference is at most $\Lambda$. A branch that terminates earlier at a leaf has zero difference by (5). This argument avoids taking any infinite-volume marginal and is uniform in the height, including levels adjacent to a free end.

## 5. Accumulating squared errors through a square

A node reached by crossing a grid edge enters a grid point through one port. We call this an H or V arrival according as the crossed edge was horizontal or vertical. Until the next crossing, the path stays inside the four-cycle or a subgraph of it. Its entering port cannot immediately cross back since its parent was deleted. Suppose the arrival is not stopped. Expand the first inequality of (6) until the next crossings. Each such exit after $\ell$ internal steps contributes $\beta^{\ell+1}$ times the squared error at the next arrival. There is no other contribution, since any terminal calls inside the square agree.

* With one internal step there are at most two exits, both of the perpendicular orientation.
* With two internal steps there are at most two exits, both of the original orientation at the opposite port.
* With three internal steps there is at most **one** exit, of perpendicular orientation. Such a path must go to one adjacent port, through the opposite port, and then to the other adjacent port. If both adjacent ports are available at entry, the branch to the later one deletes the earlier, forbidding one of these paths. If one is unavailable no such path exists.
* A fourth internal step is impossible since (5) removes each visited vertex.

Thus the total coefficients for the same and perpendicular orientations are bounded by $S$ and $T$ from (2). This argument counts branches, even if they reach the same physical port in different residual graphs. Missing ports at free ends and prior deletions can only restrict these counts.

Let $n$ be the remaining number of horizontal steps until stopping, including any next horizontal crossing. For H arrivals with $n\ge0$ and V arrivals with $n\ge1$ the squared errors are bounded respectively by
\[
 H_n=\Lambda Q^n,\qquad V_n=\Lambda a Q^{n-1}.\qquad\text{(8)}
\]
For a proof use induction from the leaves of the finite comparison tree, or on the number of vertices remaining in the base call. At $n=0$ the arrival is H and $H_0=\Lambda$ suffices. At $n\ge1$ every next arrival has a smaller residual graph, even when $n$ is unchanged. For H and V the respective bounds follow from
\[
 S H_{n-1}+T V_n=H_n,\qquad
 T H_{n-1}+S V_n=V_n .
\]
The second identity uses $a=T+Sa$.

The marked root is a horizontal port. Its direct crossing child, if present, has squared error at most $H_{w-2}$. For its internal children expand as above, leaving out the first factor $\beta$ because we are bounding the **sum of child errors squared** before applying the root inequality. The same count of internal paths applies since the root cannot be revisited. This part of the sum is at most $(S H_{w-2}+T V_{w-1})/\beta=H_{w-1}/\beta$. Thus (6) bounds the square of the difference of the two root log factors by
\[
 6\beta(H_{w-2}+H_{w-1}/\beta)=6\Lambda(\beta+Q)Q^{w-2}=D_w^2.\qquad\text{(9)}
\]

## 6. From one deletion to the ratio

After all marked ports have been deleted the large graph is the disjoint union of $k$ copies of the remaining small graph. Indeed every edge across a cut has lost its east port, and its west port belongs to the block on its own side of the cut. Each block has $w$ columns and exactly the internal edges and surviving ports of the cut base cylinder. The partition functions therefore multiply. Add (5) over the deletions, matching each small-graph log factor with the average of the $k$ corresponding factors. By (9)
\[
 \left|\log Z_m(w)-k^{-1}\log Z_m(kw)\right|\le (m+1)D_w.\qquad\text{(10)}
\]
In particular there is no factor $w$ from summing over all vertices.

For even $w$ we have $r_m^{kw}\le Z_m(kw)\le 3^m r_m^{kw}$ by the spectral theorem. Letting $k\to\infty$ at fixed $m$ in (10) and using (4) gives the finite-height estimate
\[
 0\le\log Z_m(w)-w\log r_m\le(m+1)D_w.
\]
Divide by $m$ and let $m\to\infty$ to get $0\le\delta_w\le D_w$. Finally
\[
 P-L_w=\frac{\delta_w-\delta_{w+2}}8,\qquad
 U_w-P=\frac{\delta_{w+2}}{4(w+2)},\qquad
 U_w-L_w=\frac18\left(\delta_w-\frac{w}{w+2}\delta_{w+2}\right).
\]
The signs follow from (4). Dropping the subtracted nonnegative terms gives (3) for the actual bracket, including $w=4$. This completes the proof.

