# Pauling-weighted resistance on a starphene

## Question and earlier results

The source is Qamar Din, *A Resonance-Weighted Kirchhoff Index Based on Pauling Bond Orders of Kekuléan Molecular Graphs*, MATCH **97** (2027), 561–588, [DOI](https://doi.org/10.46793/match.97-2.15326). [Section 8(2), p. 586](https://match.pmf.kg.ac.rs/electronic_versions/Match97/n2/match97n2_561-588.pdf#page=26) reads

> (2) Extend the linear-acene formula in Theorem 13 to other catacondensed chains, especially helicene-type and branched families.

The candidate (unpublished note) specifies one such family. Fuse straight arms of $a,b,c$ **additional** hexagons to three alternating edges of a central hexagon. We give a closed finite formula for every $a,b,c\ge1$. It also works for zero-length arms. A general cell-tree extension appears [separately](general.md).

We follow Din's Definitions 1 and 3, pp. 565 and 567. Use the uniform distribution on all perfect matchings. Every edge $e$ has conductance $p_e=\Pr(e\text{ is selected})$, and $K=\mathrm{RKf}_p$ sums effective resistance over unordered distinct vertex pairs.

The total matching count and part of the edge profile are prior work. P. W. Fowler, W. Myrvold, D. Jenkinson and W. H. Bird, [*Perimeter ring currents in benzenoids from Pauling bond orders*, §7(iii)](https://eprints.whiterose.ac.uk/id/eprint/117226/1/AcceptedMs.pdf#page=7), PCCP **18** (2016), 11756–11764, give the total, the single occurrence of each central perimeter edge for positive arms, and the count $(a+1-k)(b+1)(c+1)$ on a perimeter edge in ring $k$ of arm $a$. Their ring currents are conjugated-circuit quantities. C.-P. Chou, Y. Li and H. A. Witek, [*Zhang–Zhang Polynomials of Various Classes of Benzenoid Systems*, (22)](https://match.pmf.kg.ac.rs/electronic_versions/Match68/n1/match68n1_31-64.pdf#page=9), MATCH **68** (2012), 31–64, also give the total at polynomial variable zero with parameters $(a+1,b+1,c+1)$. They credit Zhang and Zhang [2] for the polynomial and earlier counts [19,20] in their bibliography. Din's [Theorem 13](https://match.pmf.kg.ac.rs/electronic_versions/Match97/n2/match97n2_561-588.pdf#page=19) treats linear acenes and uses symmetric and antisymmetric rail coordinates. Our computation couples the three ladders, for which there is no need for a global reflection symmetry.

## 1. Graph and bond orders

Let $(a_1,a_2,a_3)=(a,b,c)$ with cyclic indices. Arm $i$ is a disjoint ladder with columns $0,\ldots,2a_i$ from root to tip, each with a top and a bottom vertex. Use rail edges between successive columns in each row and a rung at every even column. Add a join from the bottom of root $i$ to the top of root $i+1$. The three root rungs and three joins form the central hexagon. Thus
$$
 n_i=4a_i+2,\qquad n=\sum_i n_i,\qquad
 P_i=\prod_{k\ne i}(a_k+1),\qquad M=1+\prod_i(a_i+1).
$$

An arm has even order, so a perfect matching uses both joins incident to it or neither. Hence all three joins occur together or none occurs. In the first case removal of the root pairs leaves exactly one matching, with no rung. Indeed a first remaining rung would leave an odd initial row segment, and without rungs both remaining even row paths are forced. In the second case each ladder uses exactly one rung. The rows have odd order, and between any consecutive selected rungs the row length would be odd. Every rung choice leaves only forced even paths. This proves the count $M$.

On arm $i$ put $l=a_i$, $u=P_i/M=1/(l+1+1/P_i)$. Each rung has conductance $u$, and every join has conductance $1/M$. Both rail edges from column $j$ to $j+1$ have conductance $p_j$ given by
$$
 p_{2k}=(l-k)u,\qquad p_{2k+1}=1-(l-k)u \qquad(0\le k<l).
\qquad\text{(1)}
$$
Indeed the first edge requires the chosen rung strictly farther out than $2k$, and at the odd vertex the second is complementary. In particular the exceptional matching with all joins affects the second edge. Every conductance is positive, so the graph is resonance-connected.

## 2. Closed scalar formula

For each arm use $m=2l$, $p_{-1}=p_m=0$, and
$$
 d_j=p_{j-1}+p_j+2u\,\mathbf 1_{j\text{ even}}\quad (0\le j\le m).
$$
Use the finite product
$$
 \binom{F_i(t)}{H_i(t)}
 =\left(\prod_{j=0}^{m}
 \begin{pmatrix}d_j+t&-p_j^2\\1&0\end{pmatrix}\right)\binom{1}{0},
\qquad\text{(2)}
$$
in increasing order from left to right. Only constant and linear coefficients are needed, so one may multiply modulo $t^2$. Define
$$
 g_i=\frac{F_i'(0)}{F_i(0)},\qquad
 r_i(t)=2H_i(t)/F_i(t),\quad r_i=r_i(0),\quad r'_i=\left.\frac{d}{dt}r_i(t)\right|_{t=0},
$$
and put
$$
 L_i=\sum_{j=0}^{m-1}\frac{(m-j)(n-2(m-j))}{p_j},\qquad
 T=3M+\sum_i r_i,\qquad D_{ik}=M+\frac{r_i+r_k}{2}.
$$

**Theorem 1.** The starphene index is
$$
\boxed{\displaystyle
 K=\sum_i\left[L_i+n\left(g_i+\frac{r'_i}{T}\right)\right]
 +\sum_{i<k}n_i n_k
 \left[D_{ik}-\frac{D_{ik}^2}{T}-\frac{r_i+r_k}{4}\right].}
\qquad\text{(3)}
$$
Every object on the right is a scalar or a product of two-by-two matrices specified by the lengths. [formula.py](formula.py) evaluates it in $O(1+a+b+c)$ rational arithmetic operations with a bounded number of running scalars. This operation count does not assume bounded bit length.

### Proof

Use a load $b$ of total zero. Its resistance quadratic form is
$$
 b^T L_p^+ b=\max_V \left(2b^TV-\sum_{e=xy}p_e(V_x-V_y)^2\right).
\qquad\text{(4)}
$$
Indeed $L_p$ has kernel exactly the constants by connectedness and the edge energy. On their orthogonal complement complete the square about $L_p^+b$. In particular use $b=e_x-e_y$ for a pair.

Write the voltages in a column as $x_j+d^*_j,x_j-d^*_j$, and let $q_j,z_j$ be the sum and difference of the two loads. In what follows write $v_j=d^*_j$ to distinguish it from (2)'s diagonal. In one arm, omitting joins, the energy is
$$
 2\sum_j p_j (x_{j+1}-x_j)^2+2v^T A v,
$$
where $A$ has diagonal $d_j$ and successive off-diagonal entries $-p_j$. Thus $v^TAv=\sum p_j(v_{j+1}-v_j)^2+2u\sum_{j\text{ even}} v_j^2$, positive for every nonzero $v$. Write $G=A^{-1}$ and $e=e_0$ for its root coordinate vector.

The suffix determinants of $A+tI$ satisfy $f_j=(d_j+t)f_{j+1}-p_j^2 f_{j+2}$ by expanding the first row, with $f_{m+1}=1$, $f_{m+2}=0$. Thus $F=f_0$, $H=f_1$. The diagonal cofactor formula, differentiation of the determinant in its diagonal, and differentiation of $(A+tI)^{-1}(A+tI)=I$ give
$$
 g=\mathrm{tr}\,G,\qquad r=2e^T G e,\qquad r'=-2e^T G^2 e.
\qquad\text{(5)}
$$
All denominators in (2)–(3) that arise after division are positive.

Let $Q_i=\sum_j q_{ij}$. Introduce one real current $J_i$ for each oriented join, with $J_i-J_{i-1}=Q_i$. These equations leave one free scalar, a common additive shift. For voltage drop $\Delta_i=x_{i0}-v_{i0}-x_{i+1,0}-v_{i+1,0}$ we have
$$
 -\Delta_i^2/M\le M J_i^2-2J_i\Delta_i,
$$
with equality at $\Delta_i=MJ_i$. Substitute these upper bounds in (4). Root means cancel. Maximizing over successive mean increments and all $v$ now gives
$$
 \sum_{i,j}\frac{(\sum_{k>j}q_{ik})^2}{2p_{ij}}
 +\mathcal E(J,z),\qquad
 \mathcal E=M\sum_i J_i^2+
 \tfrac12\sum_i(z_i+(J_i+J_{i-1})e)^TG_i(z_i+(J_i+J_{i-1})e).
\qquad\text{(6)}
$$
Here $j$ in the first sum ranges over rail steps. The load paired with increment $x_{i,j+1}-x_{ij}$ is the suffix sum, and the maximizing $v_i=G_i(z_i+(J_i+J_{i-1})e)/2$.

**The best bound is attained.** Minimize $\mathcal E$ in the common shift. Its quadratic coefficient is $T>0$. At the minimum the derivative is $2M\sum_i J_i+4\sum_i v_{i0}=0$. This is exactly the consistency condition for the three equations $x_{i0}-x_{i+1,0}=M J_i+v_{i0}+v_{i+1,0}$. Choose root means accordingly and use the optimizing increments and differences. Then all join inequalities are equalities. This proves (6) with the minimum taken, without any interchange assumption for the two optimizations.

It remains to sum (6) over pairs.

* **Mean increments.** On a step $j$ the distal side has $2(m-j)$ vertices, so the squared suffix load is one on $2(m-j)(n-2(m-j))$ unordered pairs and zero elsewhere. This gives $L_i$.
* **Separation of the other terms.** Choose a particular $J$ linearly in $Q$, for example $(Q_1,-Q_3,0)$. After minimizing a quadratic in its common shift, the result is a quadratic form in $(Q,z)$. Its mixed term sums to zero. Swapping top and bottom at both pair endpoints everywhere permutes the pairs, preserves $Q$ and negates $z$ (orient the images correspondingly). Reversing pair orientation changes neither the quadratic nor its mixed part. This cancellation needs no graph automorphism.
* **Pure $z$.** Take $Q=0$, so all currents equal a common $s$. The minimum is
$$
 \tfrac12\sum_i z_i^T G_i z_i -
 \frac{(\sum_i e^T G_i z_i)^2}{T},
$$
since the linear coefficient is $2\sum_i e^T G_i z_i$. Across unordered pairs $\sum b b^T=nI-\mathbf1\mathbf1^T$, entry by entry. The matrix taking column differences has orthogonal rows of squared length two and kills $\mathbf1$, hence $\sum zz^T=2nI$. By (5) the contribution is $n\sum_i(g_i+r'_i/T)$.
* **Pure $Q$.** Pairs within the same arm give zero. For a pair across arms $i,k$ orient the pair so the direct join carries a particular current 1 and the others 0. With $z=0$, (6)'s $\mathcal E$ at common shift $s$ is
$$
 M(1+2s+3s^2) + \tfrac14(r_i+r_k)(1+2s)^2+
 r_{\rm third}s^2.
$$
Its minimum is $M+(r_i+r_k)/4-D_{ik}^2/T$. There are $n_i n_k$ such pairs.

Adding proves (3). $\square$

## 3. A pair formula and the Lean theorem

Here is a second finite formula for exactly the same $K$. It also gives each resistance. This is the version proved in Lean. To state it without recursive instructions, subscripts within an arm now run **from tip to root**. Reverse the column data and the order of the rail weights of (1). Write $w_j$ for the rung conductance (zero at odd columns), $p_j$ for the reversed rails, and $(q_j,z_j)$ for the reversed column loads of a pair. Take $m=2a_i$ in this arm.

Define $Q_j=\sum_{k=0}^j q_k$, and obtain $k_j$ as the first coordinate divided by the second in
$$
 \left(\prod_{b=j-1,\ldots,0}
 \begin{pmatrix}2w_{b+1}+p_b & 2w_{b+1}p_b\\1&p_b\end{pmatrix}
 \right)\binom{2w_0}{1}.
$$
Use an empty product equal to the identity. Set
$$
 t_j=\sum_{d=0}^j z_d\prod_{b=d}^{j-1}\frac{p_b}{p_b+k_b},
 \qquad
 C_j=\sum_{b=0}^{j-1}
 \left(\frac{Q_b^2}{2p_b}+\frac{t_b^2}{2(p_b+k_b)}\right).
$$
Use the final values at $j=m$ on each arm, henceforth indexed by arm as $(Q_i,t_i,k_i,C_i)$. Let $I=(Q_1,-Q_3,0)$, $s_i=I_{i-1}+I_i$ and
$$
 \lambda=-\frac{M\sum I_i+\sum (t_i+s_i)/k_i}{3M+2\sum 1/k_i},
 \qquad J_i=I_i+\lambda .
$$

**Theorem 2.** Sum over all ordered vertex pairs, including identical endpoints, and divide by two. Use the following summand for $b=e_x-e_y$.
$$
 R(x,y)=M\sum_i J_i^2+
 \sum_i\left(C_i+\frac{(t_i+J_{i-1}+J_i)^2}{2k_i}\right).
\qquad\text{(7)}
$$

**Proof.** With the last column fixed at mean $x$ and half-difference $v$, the maximum of twice the load pairing minus the arm energy up to that column is
$$
 2Q_j x+2t_j v-2k_j v^2+C_j.
$$
This holds at the tip. Append the next column at $(x,v)$ and optimize the old final column at $(y,e)$. The linking penalty is $2p_j((y-x)^2+(e-v)^2)$. The optimizers are
$$
 y=x+Q_j/(2p_j),\qquad e=(2p_jv+t_j)/(2(p_j+k_j)).
$$
Substitution adds the two summands of $C$ and gives
$$
 k_{j+1}=2w_{j+1}+p_j k_j/(p_j+k_j),\qquad
 t_{j+1}=z_{j+1}+p_j t_j/(p_j+k_j).
$$
These are precisely the product and sum above, with $k_0=2w_0>0$ and every subsequent $k$ positive. Apply the join inequalities of (6). The root load on the half-difference becomes $t_i+J_{i-1}+J_i$, giving (7) after maximization. The displayed $\lambda$ minimizes this strictly convex quadratic in the common shift, again enforcing voltage consistency. This proves the pair formula and its sum. $\square$

[lean/Index.lean](lean/Index.lean) proves the equality with (7) using its scalar recurrences. The dictionary, including the passage from Din's definition to (4), is in [lean/faithfulness.md](lean/faithfulness.md). The compression in (3) has its own paper proof above.

## 4. A separate counterexample to §7 Open Problem 1

[Din, p. 585](https://match.pmf.kg.ac.rs/electronic_versions/Match97/n2/match97n2_561-588.pdf#page=25) asks for the identity
$$
 \mathrm{RKf}_p(A_h)=\min\{\mathrm{RKf}_p(G):G\in\mathcal B_h\}
 \qquad(h\ge3).
$$
This fails already at $h=4$. Use the hexagon offsets
$(2,0),(1,1),(-1,1),(-2,0),(-1,-1),(1,-1)$ in cyclic order, identifying coincident vertices and edges. Multiplying the second coordinate by $\sqrt3$ gives regular hexagons. The following are three center lists and exact results.

| Chain | Centers in order | Matchings | $K$ |
|---|---|---:|---:|
| Linear $A_4$ | $(0,0),(0,2),(0,4),(0,6)$ | 5 | $7547/8$ |
| Zigzag | $(0,0),(0,2),(-3,3),(-3,5)$ | 8 | $39225971/43035$ |
| Two turns in the same direction | $(0,0),(0,2),(-3,3),(-6,2)$ | 8 | $39115379/43035$ |

The adjacent center differences lie in $\{(0,\pm2),(\pm3,\pm1)\}$ and no other pair is adjacent, so in each case the cells form a four-cell chain with no vertex incident to three cells. Both alternatives have strictly smaller index. This comparison does not require identifying the minimizer.

**Exact certificate argument.** Label the distinct vertices $0,\ldots,17$ in increasing lexicographic coordinate order. The [certificates](certificates/chains.json) give all edges with their matching multiplicities and an integer matrix $B$ with positive scale $D$. To enumerate matchings, fix an uncovered vertex, try each still available neighbor, and delete both. The empty set has one completion. These cases are disjoint and exhaustive by the unique partner of the chosen vertex. The certificates use the resulting counts $m_e$.

Ground vertex 17. The integer matrix $U$ on the others has diagonal equal to the matching count $m$ (one incident edge per matching) and off-diagonal entries $-m_e$ or zero. The checks establish $UB=DI$. For any load with sum zero, solving on ungrounded vertices automatically satisfies the last equation because row sums and column sums vanish. Thus $(m/D)B$ gives the grounded inverse for the Pauling network. Summing the pair forms with the grounded row and column padded by zeros gives
$$
 K=\frac mD\left(18\,\mathrm{tr}\,B-\sum_{i,j} B_{ij}\right).
$$
[check.py](check.py) verifies the geometry-derived edge lists, matchings, inverse identities and pair sums independently. [lean/Certificates.lean](lean/Certificates.lean) checks the arithmetic starting with those labeled graphs by kernel reduction, including both strict comparisons via a common denominator and transitivity. No floating point comparison is needed.

## 5. Further consequences

* [general.md](general.md) gives a bounded-size product formula for a general cell tree, including arbitrary kink patterns, using the same perfect-matching convention.
* [maximum.md](maximum.md) proves an eventual extremal theorem. For all sufficiently large $h$ the maximum over $\mathcal B_h$ is attained exactly by the balanced starphene up to isomorphism. The maximum grows as $32h^5/243+O(h^4)$. This is a paper proof with no effective onset claimed.
