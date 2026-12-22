# The maximum resonance-weighted Kirchhoff index at every ring count

Let $K$ be Din's sum of effective resistances over unordered pairs of distinct vertices, with bond conductance its probability of occurrence in a uniformly random perfect matching.

**Theorem.** For $h\ge3$ put $H=h-1$ and take
$$
 (a,b,c)=\big(\lfloor H/3\rfloor,\lfloor(H+1)/3\rfloor,
                  \lfloor(H+2)/3\rfloor\big).
$$
Let $\mathcal B_h$ be the family of catacondensed benzenoids with $h$ hexagons. The unique maximizing isomorphism type in $\mathcal B_h$ is the hexagon with straight runs of $a,b,c$ further cells attached on alternate edges. Thus the maximum is the value of [the star formula (1)–(3)](../resonance-kirchhoff-din-open-problem-1/proof.md) at this triple. At $h=3$ this means phenanthrene, with value $12057/26$. All three arms are positive from $h=4$ on.

We give a proof with finite integer and rational checks. Sections 1–3 give upper bounds for general systems and eliminate those with at least two turns or branches for $H\ge120$. Section 4 handles all stars, allowing empty arms, for $h+2\ge120$. Section 5 covers both finite remainders. The starting point is the matching-ratio method and the leading triangle term of [the earlier eventual argument](../resonance-kirchhoff-din-open-problem-1/maximum.md). We keep a separate account of all the straight runs, including the costs of transferring currents between their two rails.

## 1. Tree of ladders

A catacondensed benzenoid has a tree of cells, with pairwise disjoint fusion edges on each cell. Indeed each vertex lies on one cell or two sharing an edge. With $e$ shared edges there are $6h-2e$ vertices, $6h-e$ edges and $h$ bounded faces, so Euler gives $e=h-1$. The cell graph is connected. In particular $n=4h+2=4H+6$. Our upper bounds also allow abstract gluings along such a tree with no additional identifications. So the theorem holds whether or not helicene-type systems, which overlap when drawn on the lattice, are counted in $\mathcal B_h$.

Call a cell of degree three a branch, and one of degree two with nonopposite fusions a turn. Call these two kinds of cells nodes. Let $q$ count the nodes and $b_3$ the branches. Any system with $q\le1$ is a star as in the theorem, possibly unbalanced or with empty arms. In a straight acene use a terminal cell as center. Otherwise use the single node. Every permutation of three alternate edges is realized by a symmetry of the hexagon. The proposed maximizing graph exists on the lattice. Centers on distinct arms at positive distances $u,v$ from the center are at squared distance $u^2+uv+v^2>1$ in adjacent-center units, so no unintended contacts occur.

For $q\ge1$ suppress the straight degree-two cells, retaining nodes and leaves. The resulting tree has $b_3+2$ leaves and $E=q+b_3+1$ edges. Indeed the degree sum gives the leaf count. Its edges are called segments, each of length $k\ge1$ equal to the number of original tree edges on it. Thus $\sum k=H$. At a node the three alternate edges that include the fusions are its ports. At a turn include an external dummy segment of length zero at the unused port, outside the count $E$. Call the other three edges of the node joins.

Deleting the joins leaves vertex-disjoint ladders. For an external segment ending at a leaf take $l=k$, also for the dummy. For an internal segment between two nodes take $l=k-1$. The ladder has two rows, columns $0,\ldots,2l$, rails along the rows and a rung at each even column. Each straight cell between opposite rungs adds two rail steps, as does the final cell at an external tip. A port is a terminal rung, and adjacent nodes have just one common rung as their whole intervening ladder. Deleting only the joins of a given node leaves three parts of sizes
$$
 N_i=4t_i+2,\qquad \sum_i t_i=H.
$$
Here $t_i$ is the sum of segment lengths on that side including the incident segment, or zero for the dummy. Starting from the two port vertices, each additional cell contributes four vertices. Equivalently, $t_i$ counts those cells. Call it the mass of that side.

### Bond probabilities

We recall the counting proof to fix the parameters. On one side of a cut through a fusion edge, include the edge and let $R$ be the perfect matching count divided by the count after deleting the two terminals. To evaluate a cell, give each fusion the incoming weight $R$ and each other edge weight one. A component beyond the cell covers both terminals or neither by parity, with the shared edge assigned to that component. The two counts differ by the factor $R$. Replacing the both-terminal choice by the fusion edge therefore gives the two alternating matchings of the cell with their product weights, up to common deleted counts. In particular an unshared edge occurs with the probability of its class. For the outgoing ratio across a port, treat that edge as weight one. Its use forces its alternating class and is counted by the deleted count. Thus the ratio is one plus the opposite-class product divided by the port-class product. This proves positivity inductively from a leaf, whose ratio is two. For a shared edge the reciprocal probability is $R_1+R_2-1$ by counting both choices of the side covering the terminals and subtracting the duplicate use of the edge.

At a node put $R_i$ equal to the incoming ratio at port $i$, using one at a dummy. The three joins have resistance
$$
 C=1+R_1R_2R_3.
$$
The outgoing ratio at port $i$ is $1+\alpha$ with $\alpha=1/\prod_{j\ne i} R_j\le1$. A straight continuation increments the ratio by one. Consequently $R_i\le k_i+1$ on every port, with equality for external segments.

Orient a ladder from a node. At an internal ladder's far end use the corresponding outgoing parameter $\beta$ of that node, and at an external end put $\beta=0$. Write $U=l+1+\alpha+\beta$. Each rung has resistance $U$, and the conductances on both rails for step $j$ to $j+1$ are
$$
 p_{2d}=\frac{l-d+\beta}{U},\qquad
 p_{2d+1}=\frac{d+1+\alpha}{U}\qquad(0\le d<l).
\qquad\text{(1)}
$$
Indeed the cell in that step pair has opposite weights $d+1+\alpha$ on the left and $l-d+\beta$ on the right, using one at the final unshared tip. The first rail edges belong to the right class. The shared-edge rule gives the rung assertion, and the unshared tip or dummy rung follows by the alternating-class rule. In particular $U\le k+2$. These formulas work as well for a designated star center with two unused ports.

For stars, the matching count $M=1+(a+1)(b+1)(c+1)$ and the perimeter bond frequencies are known. See Fowler, Myrvold, Jenkinson and Bird, [*Perimeter ring currents in benzenoids from Pauling bond orders*, §7(iii)](https://eprints.whiterose.ac.uk/id/eprint/117226/1/AcceptedMs.pdf#page=7), PCCP 18 (2016), 11756–11764, and Chou, Li and Witek, [MATCH 68 (2012), 31–64, eq. (22)](https://match.pmf.kg.ac.rs/electronic_versions/Match68/n1/match68n1_31-64.pdf#page=9), who credit earlier counts. We claim no novelty for these.

## 2. Comparison with a network of triangles and paths

For a star count its designated center as the only node even if the star is straight. For node $f$ use $P_f=\sum_{i<j}N_iN_j$. For rail step $j$ let $d_j$ be the number of vertices on the initial side when both rail edges of that step are deleted. With $t$ the mass of the side reached along this segment from its initial node,
$$
 d_j=4(H-t)+4+2(j+1).
$$
Indeed the other two ports account for $4(H-t)+4$. Use the sums
$$
 B=\frac23\sum_f C_f P_f,\qquad
 L=\sum_{\rm ladders}\sum_{j=0}^{2l-1}\frac{d_j(n-d_j)}{2p_j}.
$$
On a ladder let $G=A^{-1}$ for the positive definite matrix with form
$$
 v^TAv=\sum_j p_j(v_{j+1}-v_j)^2+\frac2U\sum_{j\ {\rm even}}v_j^2.
$$
At each port write $W_i=U_i$, doubled only for an internal ladder of length parameter $l=0$. Define
$$
 Q_f=\frac1{36}\sum_{i<j}N_iN_j(W_i+W_j+4W_r),
 \qquad \{i,j,r\}=\{1,2,3\}.
$$

**Comparison lemma.**
$$
 B+L\ \le K\ \le B+L+n\sum_{\rm ladders}\mathrm{tr}\,G+\sum_f Q_f .
\qquad\text{(2)}
$$

For a pair put $b=e_x-e_y$. Its resistance is the maximum over voltages of twice the load pairing $2b^TV$ minus the conductance-weighted sum of squared drops. This follows by completing the square on the orthogonal complement of constants in the Laplacian form.

First constrain the voltages to agree within every column. This gives paths of edge conductances $2p_j$ linked by triangles with equal edge resistances $C_f$. The paths and triangles are connected according to a tree, meeting at single vertices. More explicitly, there is one vertex per column, an edge per ladder step and a triangle per node. Deleting a path edge separates two parts, and deleting a triangle's edges separates three. Flow along a path edge is fixed by the net load on either side. At a triangle with the pair in two different parts the unit transfer has currents $2/3$ on the direct join and $1/3$ along each edge of the other route. If both endpoints are in the same part take zero triangle currents. These choices satisfy conservation, since at each column the currents into the incident parts are the negatives of their net loads. They are electrical currents since around every triangle the resistance times current sums to zero with consistent orientation, and these are the only simple cycles. Thus the constrained resistance is the sum of the path-edge costs and $2C_f/3$ for each separating triangle. Summing gives the lower bound.

To bound the unconstrained resistance from above, keep these currents $J$ on the joins. For an oriented join of drop $\Delta$ replace $-\Delta^2/C_f$ in the voltage objective by $C_f J^2-2J\Delta$, an upper bound by squaring. The loads remaining on each ladder are the original loads minus the join divergences, and have sum zero. Write the voltages in column $j$ as $x_j+v_j,x_j-v_j$. The ladder energy splits as
$$
 2\sum_j p_j(x_{j+1}-x_j)^2 +2v^TAv .
$$
Maximizing in the means gives the same path costs as before. Indeed the total residual load on a prefix equals its net outward path current in the constrained solution, so optimizing each increment gives that current squared divided by $2p_j$.

Let $z$ be the original top minus bottom load vector, and $w$ the change to those differences from subtracting join divergences. Maximizing in $v$ adds
$\tfrac12(z+w)^TG(z+w)$. Over all pairs the mixed term cancels. Swapping the rows in every column at both endpoints permutes pairs, negates $z$ and preserves the constrained currents and $w$. Reversing pair orientation negates both vectors and has no effect on the form. The sum of $zz^T$ is $2nI$, by applying the column difference map on both sides of $\sum_{x<y}bb^T=nI-\mathbf1\mathbf1^T$. This yields the trace cost in (2).

The vector $w$ is supported on even columns. Hence $w^TGw\le (U/2)\|w\|^2$, by dropping path terms in the maximization of $2w^Tv-v^TAv$. This controls the two ends simultaneously. At a separating triangle the magnitudes contributed to $w$ are $1/3,1/3,2/3$ at the two active ports and the remaining port respectively. Indeed the two joins incident at a port use opposite vertices, and at the remaining port one enters and one leaves. Two contributions in the same column are possible only for adjacent nodes sharing a rung, where we use $(a+b)^2\le2a^2+2b^2$. With the factor $1/2$ this gives exactly the bound $\sum_f Q_f$ and proves (2).

We will use
$$
 \mathrm{tr}\,G\le(2l+1)U/2+l.\qquad\text{(3)}
$$
Even diagonal entries are at most $U/2$ as above. An odd site is connected to two even neighbors with conductances summing to one. Completing the square in its voltage eliminates it, putting the product of the two conductances between its neighbors. In the inverse its own diagonal is one plus the inverse form on the even sites evaluated on the vector of those two conductances. This follows by including a unit linear load there in the square completion. That form is at most $U/2$ since the vector has norm at most one. More precisely, convexity bounds it by the larger neighboring diagonal of the inverse on the even sites. These diagonals agree with the corresponding full inverse entries by the same elimination with loads supported on even sites. This proves (3).

## 3. Excluding two or more nodes when $H\ge120$

Use normalization $D_0=2n^2/9$ and write $\mathcal H_s=\sum_{i=1}^s 1/i$, with $\mathcal H_0=0$. We will use $\mathcal H_s\le s/20$ for $s\ge120$, since the averages decrease and $\mathcal H_{120}\le1+\log120<6$ (already the exponential series through degree seven gives $e^5>120$).

### Main cost and node corrections

Since $P_f\le n^2/3$, (2) gives
$$
 \frac{B+\sum_f Q_f}{D_0}
 \le\sum_f\left(1+\prod_{i=1}^3(k_i+1)\right)
    +\frac16\sum_{\rm ports} W_i.\qquad\text{(4)}
$$
The last sum before division by six is at most $2H+12q$. Count each length at most twice, add two per port, and add at most six per internal segment for doubling.

Set $X=H-E$ and distribute this excess among real segments as $x_e=k_e-1$. For the product sum in (4) there exists a redistribution with all excess on segments incident to a single node and with at least the original value. Indeed for two nonincident positive entries the sum is affine as they vary with their sum fixed. Move all their excess to one of them without decreasing the sum. Repetition ends with pairwise incident support. In a tree such edges have a common endpoint, and for singleton or empty support choose any applicable node.

At this node the product is at most $((H+4-q)/3)^3$. For a branch use AM–GM on three factors of sum $X+6\le H+4-q$ because $b_3\ge1$. For a turn their sum including the dummy is $X+5\le H+4-q$. Every other node has at most one incident positive excess. There its product plus one is at most nine plus four times that excess, and each excess is counted at most once outside the chosen node. Thus the right side of (4) is at most
$$
 \frac{(H+4-q)^3}{27}+1+9(q-1)+4X+\frac H3+2q
 \ \le\ \frac{(H+2)^3}{27}+\frac{13H}3+14.\qquad\text{(5)}
$$
For the last step use $X\le H-q-1$ and
$(H+2)^3-(H+4-q)^3\ge(q-2)H^2$ for $q\ge2$, which absorbs $7(q-2)$ after division by 27.

### Ladder costs

On a segment of positive length the sum of reciprocal rail conductances, counting one row, is at most $2(k+2)\mathcal H_k$ by (1). For $1\le k\le H$ the ratio $(k+2)\mathcal H_k/k$ is nondecreasing, since $2\mathcal H_k/k\le 1+1/k\le1+2/(k+1)$ by bounding all terms after the first by $1/2$. As $d_j(n-d_j)\le n^2/4$, this proves
$$
 \frac L{D_0}\le\frac98(H+2)\mathcal H_H.
$$
By (3), $\sum\mathrm{tr}\,G\le H^2+11H/2$. Indeed each real segment costs at most $k^2+7k/2+1$, each dummy at most one, and $E,q\le H$.

For the balanced star put $t=(H+3)/3$, and denote its quantities by stars. Its join resistance $M_*=1+(a+1)(b+1)(c+1)$ lies between $t^3-t/3$ and $t^3+1$ by the three residue classes. Also $P_*\ge n^2/3-16/3$ since $\sum(a_i-H/3)^2\le2/3$. Consequently
$$
 K_*/D_0\ge M_*(1-16/n^2)\ge t^3-H/4,
$$
using $(H+3)/9+(t^3+1)/H^2\le H/4$ for $H\ge120$.

The difference $t^3-(H+2)^3/27$ exceeds $H^2/9$. All the errors above fit strictly inside this difference, since
$$
 \frac H4+\frac{13H}3+14+\frac98(H+2)\frac H{20}
       +\frac9{8H}(H^2+11H/2)<\frac{H^2}9 .
$$
Divide by $H^2$ and check at $120$, after which the left side so divided decreases. Here $n/D_0\le9/(8H)$. This excludes every $q\ge2$ in this range.

## 4. Star comparison for $m=h+2\ge120$

Write $x_i=a_i+1\ge1$ for the three shifted lengths. Set
$$
 m=\sum x_i=H+3,\quad n=4m-6,\quad N_i=4x_i-2,\quad
 M=1+\prod x_i,\quad P=\sum_{i<j}N_iN_j,\quad B=\tfrac23 MP.
$$
For an individual arm write $x=x_i$, $l=x-1$, $\epsilon=x/(M-1)$. It has $U=x+\epsilon$ in (1). Stars still mark balanced quantities. Let
$$
 V=\sum(x_i-m/3)^2,\qquad D=V-V_*.
$$
For any unbalanced triple, $D\ge2$ and $V_*\le2/3$. Indeed moving a unit from largest to smallest when their gap is at least two decreases $V$ by twice the gap minus two and eventually reaches balance.

### Rail comparison

For an arm let $F(x)$ be its contribution to $L$ with $\epsilon$ replaced by zero. Then
$$
 F(x)=x\{8(x-1)^2+(2x-1)(n-4x+2)\mathcal H_{x-1}\}.
\qquad\text{(6)}
$$
In fact the number of columns after step $j$ is $2l-j$, each with two vertices. Dividing the even-step sum by $x$ gives $\sum_{k=1}^l 2(n-4k)$, using $k=l-j/2$. For odd steps the corresponding sum is
$\sum_{k=1}^l (2l+1-2k)(n-2(2l+1)+4k)/k$, using $k=(j+1)/2$. Expansion gives (6). For the true arm contribution $L_i$,
$$
 -\frac{n^2}4 x\epsilon\ \le L_i-F(x)
       \ \le \frac{n^2}8\epsilon\mathcal H_{x-1}.\qquad\text{(7)}
$$
Each step numerator $d_j(n-d_j)/2$ is at most $n^2/8$. Even-step reciprocals increase by $\epsilon/k$, while odd ones decrease by $\epsilon(x-k)/(k(k+\epsilon))\le x\epsilon/k^2$. Use $\sum_{k=1}^l k^{-2}\le2$ by telescoping $1/(k(k-1))$ from two on.

For $2\le x<m$ the second difference of (6) at fixed $n$ is
$$
 F(x+1)-2F(x)+F(x-1)
 =8x-24-2/x+(6+1/x)n+(4n+16-48x)\mathcal H_{x-1}.
$$
This follows by replacing $\mathcal H_x,\mathcal H_{x-2}$ by $\mathcal H_{x-1}+1/x,\mathcal H_{x-1}-1/(x-1)$. The expression is at most $(4\mathcal H_m+7)n$, since $\mathcal H_{x-1}\ge1$ absorbs $8x$ from the nonharmonic part via $16-48x$. For a balancing step from lengths $u,v$ to $u-1,v+1$ with $u\ge v+2$, the old sum of $F$ minus the new one is a sum of $u-v-1$ consecutive second differences. The decrease in $V$ is $2(u-v-1)$. Hence
$$
 \sum F(x_i)-\sum F(x_{i*})
 \le n(2\mathcal H_m+7/2)D
 < \frac1{200}m^3D.\qquad\text{(8)}
$$
The last inequality uses $m\ge120$ and $\mathcal H_m\le m/20$. No parameter of the inverse matrices is held fixed in the comparison below.

### Transverse bound

We sharpen (3) on a star arm to
$$
 \mathrm{tr}\,G\le 2xU/3+U+x.\qquad\text{(9)}
$$
Eliminating the odd sites leaves ground conductance $2/U$ at each even site. In units $1/U$ each edge between consecutive even sites has conductance
$$
 (l-j)(j+1+\epsilon)/(x+\epsilon)\ \ge\ (x-1)/x,\qquad 0\le j<l.
$$
The fraction increases in $\epsilon$ and $(l-j)(j+1)\ge l$. For $x\ge3$ an interior even site thus has two neighbors reached with conductance at least $2/3$ in those units. Keeping only its own ground edge and the two routes through these neighbors to ground gives conductance at least $2+2(1/(3/2+1/2))=3$. Dropping other terms in the variational formula therefore gives diagonal at most $U/3$. The two end diagonals are bounded by $U/2$. By the odd-site calculation for (3), odd diagonals are at most $1+U/3$ except at up to two sites next to ends, where $1+U/2$ suffices. These counts, also valid when $x\le2$ with all sites exceptional, give (9).

Since $U_i\le x_i+1$ and $P\le n^2/3$, (9) and the definition of $Q$ for the single center give
$$
 n\sum\mathrm{tr}\,G\le
 4m\left(\frac29m^2+\frac23 V+3m\right),\qquad
 Q\le\frac4{27}m^2(m+6+3\max x_i).\qquad\text{(10)}
$$
Here $\sum x_i^2=m^2/3+V$ and $(8/3)m+3\le3m$.

### The strict gap

Put $y_i=x_i-m/3$. Direct expansion gives
$$
 M=1+m^3/27-mV/6+y_1y_2y_3,\qquad P=n^2/3-8V,
$$
$$
 B_*-B=\tfrac23\{P_*(M_*-M)+8DM\},\qquad P_*\ge (26/5)m^2.
\qquad\text{(11)}
$$
The last bound follows from $n/m\ge79/20$ and $V_*\le2/3$. Also
$$
 |y_1y_2y_3|\le V^{3/2}/(3\sqrt6),
 \qquad |y_{1*}y_{2*}y_{3*}|\le2/27.
$$
Indeed the two deviations of like sign have absolute sum $s$ equal to the absolute value of the third. Their product is at most $s^2/4$ and $V\ge3s^2/2$. The balanced bound follows from the residues modulo three.

**Near balance, $2\le D\le m^2/300$.** We have $V\le m^2/289$, $V\le4D/3$, and $m/4\le x_i\le 2m/5$. Thus
$$
 M_*-M\ge mD/6-mV/119-2/27\ge (3/20)mD,\qquad
 M\ge (9/250)m^3 .
$$
For the first inequality use $3\sqrt6>7$ and $\sqrt V\le m/17$. For the second bound on $M$ use $1/27-(1/6+1/119)/289>9/250$. Equation (11) now gives $B_*-B>(7/10)m^3D$. From (10) the trace term is at most $m^3$ since $8/9+8/(3\cdot289)+12/120<1$, and $Q\le m^3/3$.

Each $\epsilon$ on either star is at most $16/m^2$. The combined possible loss from (7) in bounding $L-L_*$ from above is at most $96\mathcal H_m+64m\le m^3/200$. Here the first term bounds the three positive errors, the second the balanced negative errors using $\sum x_{i*}=m$. Combining (2), (8) and (10) proves $K_* > K$, since
$$
 (7/10-1/200)D>4/3+1/200.
$$

**Farther from balance, $D>m^2/300$.** Now $D>48$ and $V\le 2m^2/3$ by $\sum x_i^2\le m^2$. Thus $|y_1y_2y_3|\le mV/9$, giving
$$
 M_*-M\ge mD/18-mV_*/9-2/27\ge mD/20 .
$$
Equation (11) gives $B_*-B>m^3D/6$. In (10) the two costs are bounded by $3m^3$ and $m^3$ respectively. In (7) use $\epsilon\le1$ on the unbalanced star. The possible loss is at most $6m^2\mathcal H_m+64m<m^3$. Thus (2) and (8) give $K_*>K$ since $(1/6-1/200)D>5$. This proves the large-star assertion, including all cases with an empty arm.

## 5. Finite certificate

All bounds in this section are evaluated with integer or rational arithmetic. The exact balanced values use [base/formula.py](base/formula.py) from [the proved formula](../resonance-kirchhoff-din-open-problem-1/proof.md), with matching count $M$ as above. For clarity, in the notation of §2 that formula uses
$$
 r_i=2(G_i)_{00},\qquad r_i'=-2(G_i^2)_{00},\qquad
 T=3M+\sum_i r_i,\qquad D_{ij}=M+(r_i+r_j)/2 .
$$
The exact maximum specified in the theorem can thus be written
$$
 \boxed{\displaystyle
 L+n\sum_i(\mathrm{tr}\,G_i+r_i'/T)
 +\sum_{i<j}N_iN_j\left(D_{ij}-D_{ij}^2/T-(r_i+r_j)/4\right)}
\qquad\text{(12)}
$$
at the balanced triple, including the empty arm at three rings.

Here is a derivation adapting equations (4)–(6) of the earlier proof. Orient the joins cyclically from bottom of arm $i$ to top of arm $i+1$, numbering rows accordingly. Fix a pair load, and allow any join currents $J_i$ such that $J_i-J_{i-1}$ equals the total load on arm $i$. They differ by a common additive shift. As in §2 optimize the ladder objectives after subtracting join divergences. Besides the unchanged path costs this gives
$$
 M\sum_i J_i^2+
 \frac12\sum_i(z_i+(J_i+J_{i-1})e_0)^TG_i(z_i+(J_i+J_{i-1})e_0).
$$
Minimizing in the shift gives equality. Indeed the optimizing half-differences $v_i$ are $G_i(z_i+(J_i+J_{i-1})e_0)/2$. The stationarity equation is $M\sum J_i+2\sum v_{i0}=0$. This lets us choose the three additive constants for the ladder means so that every join drop is $MJ_i$, giving equality in the square bounds of §2.

The shift minimum is a quadratic form in the arm totals and $z$, by linearity of the minimizing currents. Its mixed part cancels by the row swap of §2. For zero arm totals all $J_i$ equal the same shift. The quadratic coefficient in that shift is $T$ and the linear coefficient is $2\sum_i e_0^TG_i z_i$. Minimizing subtracts $(\sum_i e_0^TG_i z_i)^2/T$ from $\tfrac12\sum_i z_i^TG_i z_i$. Summing by the identity $\sum zz^T=2nI$ for all columns together yields the trace and $r_i'$ terms. For zero $z$ a pair across arms $i,j$ can be oriented so that the direct current is $1+s$ and the others $s$. The cost is $M+(r_i+r_j)/4+2D_{ij}s+Ts^2$. Its minimum gives the bracket of (12), and pairs within an arm have zero cost in this part.

For the finite comparisons let $f_j$ be the trailing determinant starting at column $j$ of $A+tI$ for one ladder. Writing $a_j=A_{jj}$ and $p_{2l}=0$, expansion gives
$f_j=(a_j+t)f_{j+1}-p_j^2 f_{j+2}$ with $f_{2l+1}=1,f_{2l+2}=0$. At zero the logarithmic derivative of $f_0$ gives the trace by the cofactor expansion, and $f_1/f_0$ gives the root inverse entry. Differentiating that ratio gives half of $r_i'$ because the derivative of $(A+tI)^{-1}$ at zero is $-G^2$. These are exactly the scalar operations in the evaluator.

### At most one node

For $6\le h$ and $m<120$, [check.py](check.py) loops over $1\le x\le y\le z$ of sum $m$, excluding $z-x\le1$. With $a=4x-2,b=4y-2,c=4z-2$ in this paragraph, the upper bound used for each competitor is
$$
 \frac23 MP+
 \sum_{u\in(x,y,z)}\left(F(u)+\frac{n^2u\mathcal H_{u-1}}{8(M-1)}\right)
 +n\left(\frac{(2(x^2+y^2+z^2)-m)M}{2(M-1)}+m-3\right)
 +\frac{M(Pm+3(abz+bcx+cay))}{36(M-1)} .
$$
The sum counts occurrences. We compare this expression strictly against (12). The upper bound is (2) using (7), (3) and $U_i=x_iM/(M-1)$. In particular the perturbation terms also cover the zero-arm cases. The $47\,267$ comparisons all give a ratio of upper bound to balanced value below $9997156/10^7$.

### At least two nodes

For $6\le h\le120$, [bounds.cpp](bounds.cpp) computes integer upper bounds for **all** these systems. We detail the dynamic program to specify its shape coverage and rounding.

For a side of mass $t$ beginning with a segment of length $k$, we have $t=k$ exactly for an external segment, including $(0,0)$ for a dummy. Otherwise there is another node with at least one further positive segment, so $1\le k<t$. Use the following two charges.

* $J(t,k)$, the ladder charge, starts at $\lceil n((2l+1)(k+2)/2+l)\rceil$. Add the ceiling of each step term of $L$ with reciprocals in (1) replaced by
$$
 \frac{l+2}{l-d}\quad (j=2d),\qquad
 \frac{l+2-\mathbf1_{t=k}}{d+1}\quad (j=2d+1).
$$
These are upper bounds by increasing the opposite weight to its maximum and decreasing the numerator of the conductance to its minimum. In detail the reciprocals are $1+(d+1+\alpha)/(l-d+\beta)$ and $1+(l-d+\beta)/(d+1+\alpha)$, with $\beta=0$ externally. This charge covers $L$ on the ladder and (3). For internal segments the charge is independent of direction since reversal interchanges the step bounds and swaps the two sides.
* $A((t_i,k_i)_{i=1}^3)$, the node charge, uses $N_i=4t_i+2$, $P=\sum_{i<j}N_iN_j$, $\widehat C=1+\prod(k_i+1)$ and $w_i=k_i+2$, doubled when $k_i=1<t_i$. The charge is
$$
 \left\lceil\frac{24P\widehat C+P\sum_i w_i+
       3\sum_{i<j}N_iN_j w_r}{36}\right\rceil ,
 \qquad \{i,j,r\}=\{1,2,3\}.
$$
This covers the node's share of $B$ and $Q_f$ by §1 and (2).

Orient an internal segment of length $k$ toward a node whose two remaining sides have total mass $s$. Write $S(s,k)$ for the bound on the node and everything beyond, **excluding** the entering ladder. Here $s,k\ge1$, $s+k<H$. The other side of the cut has at least one positive segment besides the cut segment. Use
$$
 C(t,k)=J(t,k)+
 \begin{cases}0 & t=k,\\ S(t-k,k)&t>k,\end{cases}
$$
$$
 S(s,k)=\max_{u+v=s,\ u\ge v\ge0,\ j,i}
 \left\{A((H-s,k),(u,j),(v,i))+C(u,j)+C(v,i)\right\}.
$$
Here $1\le j\le u$, and $1\le i\le v$ for positive $v$, with $i=0$ for $v=0$. The last option is exactly a turn. The other options cover every branching, including either order of the two children since the charge is symmetric. All recursive calls have smaller first argument and valid indices because each child mass is at most $s<H$. This proves the bound by induction. Finally take
$$
 \max_{\substack{s+k+u=H\\s,k,u\ge1}}
   \{S(s,k)+J(k+u,k)+S(u,k)\}.\qquad\text{(13)}
$$
Any tree with at least two nodes has an internal segment. Cutting it gives one of these splits. The two orientations of fusions and the spatial realizability of a tree cannot invalidate this upper bound. All currents used in (2) were bounded independently of those choices.

The columns of [bounds.txt](bounds.txt) give $h$ and (13). The upper bound divided by the balanced value is below $9976366/10^7$ in every row. For example $h=6$ gives $4346$ and $h=120$ gives $3404898126$. The C++ program uses at least 31 value bits for ordinary signed integers and 63 for the large products and sums. In this range $n\le482$, $k+1\le120$ and $w_i\le121$. In the node expression the factor $24\widehat C+\sum w_i$ is below $42\cdot10^6$, and $3\sum N_iN_jw_r\le9\cdot482^2\cdot121<2^{31}$. The product with $P$ uses the wide type. The ladder numerators before division are at most $482^2\cdot121$ for a step and $482(239\cdot121+238)$ for the trace. Even bounding each node or ladder charge by $10^{14}$ and adding fewer than $3\cdot120$ charges stays below $2^{63}$. The run also checks for undefined arithmetic.

### Three through five rings

[small.py](small.py) directly constructs all cases, with repetition allowed. For a path start by attaching on edge zero and always number the entering edge zero in each new cell. Each further attachment is on edge two, three or four since the fusions must be disjoint. At $h=3$ the two turning choices give the balanced graph. A branch requires at least four cells, and two branches at least six by the leaf count. The four-cell branch uses edges zero, two and four. At five cells with a branch, the extra cell extends one of the three equivalent sides by the same three choices, with three giving the balanced graph. These words include even abstract gluings, so no test for lattice overlap is needed. This yields respectively $3,10,30$ words.

For each graph the program counts perfect matchings recursively by the unique partner of the least remaining vertex, with one matching on the empty graph. Deleting the endpoints of each edge gives its multiplicity. Ground the last vertex in the Laplacian of these integer weights, and compute the rational inverse $Z$, verified by matrix multiplication. For matching count $M$ the index is $M(n\mathrm{tr}\,Z-\sum Z_{ij})$ by the pair-load identity in §2, padding the inverse with a zero row and column at ground. The three maxima are $12057/26$, $15921/14$ and $14925432233/6500970$ respectively. All designated balanced words give equality, and all others give strict inequality.

### Reproduction and cross-checks

From this directory run

~~~sh
systemd-run --user --scope -q -p MemoryMax=8G bash run.sh
~~~

This regenerates (13), compares the table byte for byte and runs the exact comparisons. The optional second verifier [audit.py](audit.py) evaluates (13) with arbitrary-size Python integers and checks the balanced values independently via [the six-state determinant](../resonance-kirchhoff-din-open-problem-1/general.md). Run it with

~~~sh
systemd-run --user --scope -q -p MemoryMax=8G python3 -B audit.py
~~~

For efficiency the second verifier takes the maximum of affine expressions in the parent length before rounding up, with a separate evaluation at length one for the doubled weight. For a child of fixed mass $t$ it discards intermediate lengths $1<k<t$ if $C(t,k)$ is at most the linear interpolation of $C(t,1)$ and $C(t,t)$. This leaves the maximum unchanged. For fixed other choices the node numerator is affine in that child length apart from a nonnegative bonus at one. Thus the unrounded total at a discarded length is at most the larger endpoint total. The two child charges are integers, so rounding the node charge alone is equivalent to rounding the total. This justification applies to one child at a time.

The ranges in §§3–5 exhaust all $h\ge3$. Every unbalanced or multiple-node case is strictly below the balanced one. Together with the isomorphisms and lattice realization in §1 this proves the theorem. $\square$
