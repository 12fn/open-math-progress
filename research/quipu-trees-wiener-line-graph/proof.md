# Trees with the same Wiener index as their second line graph

For a finite simple connected graph $G$, let $W(G)$ be the sum of shortest-path distances over **unordered** vertex pairs. The line graph $L(G)$ has the edges of $G$ as vertices, with distinct edges adjacent when they meet. Write $L^2(G)=L(L(G))$ and
```math
F(T)=W(L^2(T))-W(T).
```
Call a tree admissible if $F(T)=0$. We work with trees of order at least three, so the two graphs being compared are nonempty and connected.

Ghebleh, Kanso and Stevanović, [MATCH 76 (2016), 731–744, §4, p. 741](https://match.pmf.kg.ac.rs/electronic_versions/Match76/n3/match76n3_731-744.pdf#page=11), give the following research direction, quoted from the conclusion.

> it is very likely that there exist admissible quipu-like trees with arbitrarily large vertex degrees, which we leave as a topic for further research.

We use exactly the construction of their §3. A main string is a path. Each internal site carries one or more new paths called cords, disjoint except at their attachments. Both edges at the ends of the main string stay single edges.

**Theorem 1.** For each integer $D\ge10$ there is a fixed main string and fixed attachment sites such that, for every integer $M\ge0$, one can choose all cord lengths greater than $M$ and obtain an admissible quipu-like tree of maximum degree exactly $D$. Just one vertex has degree $D$. All other branch vertices have degree three.

The proof ends in §2. It requires no finite examples. Section 3 gives a further classification for arbitrary subdivisions. Section 4 describes independent checks.

## 1. A distance formula

For a tree $T$ of order $N$, put
```math
q_v=\binom{d_v}{2},\qquad r_v=\binom{d_v-1}{2},\qquad
Q=\sum_v q_v,\qquad R=\sum_v r_v,\qquad
\tau_v=\sum_x d_T(v,x),
```
where $d_v$ is the degree. Binomial coefficients are zero when the lower index exceeds the upper one. In particular $r_v$ is supported on the branch vertices. For weights $f,g$ put
$B(f,g)=\sum_{v,x}f_v g_x d_T(v,x)$ with ordered summation.

We use the following form of the weighted identity in [Tony Newton, Theorem 2.1](https://zenodo.org/records/24402574). In the notation there, $r_v(r_v-1)=6\binom{d_v}{4}$. We give a derivation to specify all conventions.
```math
\boxed{F(T)=\sum_v r_v\tau_v+\tfrac12 B(r,r)+R(R-1)-(N-1)^2.}\qquad\text{(1)}
```

A vertex of $L^2(T)$ is an unordered pair of incident edges, with a unique center $v$. There are $q_v$ such pairs. Two pairs are adjacent precisely when they share a tree edge.

For distinct centers $u,v$, the distance of two such pairs equals $d_T(u,v)$ plus one at each end where the pair omits the first edge toward the other center. Indeed, a step changing centers crosses one tree edge, which must belong to both pairs. Every walk must make at least $d_T(u,v)$ changes of center. At an omitting start it must either spend a step at that center or begin by crossing a wrong edge. In the latter case that edge must later be crossed back. The reverse argument holds at the finish. A same-center step at each end counts separately, and any wrong crossing forces at least two extra changes of center, enough even for two omissions. For attainment, switch pairs locally if necessary to include the path edge, keeping one old edge. Use the two consecutive path edges at each intermediate center and make the analogous adjustment at the finish. This also works for adjacent centers.

Exactly $r_v$ pairs at $v$ omit a specified edge. The total extra distance for distinct centers is therefore $\sum_v r_v(Q-q_v)$. At the same center two pairs have distance equal to the number of edges in the first absent from the second. This is zero, one, or two, the last case using an intermediate pair with one edge from each. Thus for each fixed first pair the sum over second pairs is $2r_v$, and the unordered contribution at $v$ is $q_v r_v$. It follows that
```math
2W(L^2(T))=B(q,q)+2RQ.\qquad\text{(2)}
```

Root $T$ at $y$. The number of children at $v$ is $d_v-1+\mathbf1_{v=y}$. Summing the parents' depths over all nonroot vertices gives
```math
\sum_v(d_v-1)d_T(v,y)=\tau_y-(N-1).
```
Since $q_v=r_v+d_v-1$, we have $Q=R+N-2$ and
$B(q,f)=B(r+\mathbf1,f)-(N-1)\sum_v f_v$. Apply this twice to (2), using symmetry. Subtract $B(\mathbf1,\mathbf1)=2W(T)$ and simplify to obtain (1).

### Varying pendent lengths

Fix a base tree $P$ with $a$ edges, allowing also a single vertex. Attach $m$ new paths of positive integer lengths $l_j$ at specified vertices $v_j$ of $P$, with repetition allowed. All weights $r$ are computed with the **final** degrees. They vanish off $P$ and are independent of the positive lengths. Put
```math
w_j=\sum_{u\in P} r_u d_P(u,v_j),\qquad
c=\sum_{u\in P} r_u\sum_{v\in P}d_P(u,v)
+\sum_{\{u,v\}\subset V(P)} r_ur_v d_P(u,v)+R(R-1),
```
where the second sum uses two-element sets. Each new path contributes $l_jw_j+R l_j(l_j+1)/2$ to the weighted transmission sum, by summing its depths. The other positive terms of (1) do not change. Hence
```math
F=c+\sum_j\left(w_j l_j+R\binom{l_j+1}{2}\right)
-\left(a+\sum_j l_j\right)^2.\qquad\text{(3)}
```

## 2. Prescribing the maximum degree

Set
```math
k=D-2,\qquad m=\binom{k}{2}+1,\qquad t=m-k=\frac{k(k-3)}2+1.
```
Take $P$ to be the path on sites $0,\ldots,t+2$, so $a=t+2$. Attach $k$ cords at site 3 and one at every other internal site. There are $t$ ordinary sites and $m$ cords. In particular $k\ge8$ and $t\ge2$. Only site 3 has degree $k+2$. The two ends have weight zero, the ordinary sites weight one, and site 3 weight $\binom{k+1}{2}$. Consequently
```math
R=t+\binom{k+1}{2}=2m-1.
```
Index the cords starting with $0,1$ at sites $1,2$, followed by the $k$ at site 3. Each unit of weight at site 2 or beyond contributes $+1$ to $w_0-w_1$, and the weight at site 1 contributes $-1$. Thus
```math
w_0-w_1=R-2,\qquad w_2=\cdots=w_9.
```

Start with every length equal to $H$. Replace the first two by $H+x,H-x$. At site 3 replace four disjoint pairs by $H\pm p_i$ for $1\le i\le4$. All changes preserve the total length. Write $F_0$ for the polynomial with $p_i=0$. Expanding (3) gives
```math
\begin{aligned}
2F_0&=2[c-a^2+(R-2)x+Rx^2]+bH-mH^2,\\
b&=2\sum_j w_j +Rm-4am,\\
F&=F_0+R\sum_{i=1}^4p_i^2 .
\end{aligned}\qquad\text{(4)}
```
Here the coefficient of $H^2$ in $2F_0$ is $Rm-2m^2=-m$.

Choose $x=m(c-a^2)$ and let $H$ run through positive multiples of $2R$. The bracket in (4) is $R[-(c-a^2)+x+x^2]$, using $2m=R+1$. Hence $K=-F_0/R$ is an integer. With $D$ and $M$ fixed,
```math
\lim_{H\to\infty}\frac K{H^2}=\frac{m}{2R}\in(0,1).
```
For all sufficiently large such $H$, we have $H>M+|x|$ and $`0\le K<(H-M)^2`$. By Lagrange's four-square theorem take $K=\sum p_i^2$ with integer $p_i$. Every $`|p_i|<H-M`$, so all the paths have lengths greater than $M$. Equation (4) gives $F=0$. This proves Theorem 1 and gives infinitely many orders for each such $D$. The arbitrarily long cords here exclude the two fixed end edges, in accord with the paper.

## 3. Subdivision classes

Suppressing every degree-two vertex of a tree with a branch vertex gives its reduced tree $S$. Its subdivisions replace each edge by a path of positive integer length. They all have the same number $\ell$ of leaves and the same $R$. The next theorem allows the internal edges of $S$ to be subdivided too.

**Theorem 2.** A finite tree $S$ with a branch vertex and no degree-two vertices has an admissible subdivision if and only if
```math
3\le R<2\ell.\qquad\text{(5)}
```
Whenever (5) holds, there are such subdivisions with all leaf-edge lengths simultaneously arbitrarily large.

In particular, every admissible tree of order at least three has infinitely many pairwise nonisomorphic admissible trees homeomorphic to it. This proves the nontrivial-tree assertion of [Knor and Škrekovski, Australas. J. Combin. 58 (2014), Conjecture 1.5, p. 121](https://ajc.maths.uq.edu.au/pdf/58/ajc_v58_p119.pdf#page=3). Indeed paths have $F=-(N-1)^2$ by (1). A single edge also fails if one assigns zero to the empty graph. If one includes the isolated vertex and assigns zero to empty graphs, that vertex is an exceptional equality with no other homeomorphic trees. We exclude it.

### Necessity

For a branch vertex $v$, root the tree there and assign every nonroot vertex to one descendant leaf, allowing a leaf to choose itself. For any one leaf the assigned depths are distinct positive integers, all on its root path. If the class sizes are $s_i$, Cauchy's inequality gives
```math
\tau_v\ge\sum_{i=1}^\ell \binom{s_i+1}{2}
\ge\frac{(N-1)^2}{2\ell}+\frac{N-1}{2}.
```
Thus $R\ge2\ell$ makes (1) strictly positive. This is a short proof of the upper obstruction in [Newton, Theorem 1.2](https://zenodo.org/records/24402574).

If $R=1$ there is just one cubic vertex. For three arm lengths $l_i$ with sum $s$, (3) gives $`F=\sum_i\binom{l_i+1}{2}-s^2<0`$, since $\sum_i l_i^2\le s^2$ and $s>1$. If $R=2$ there are exactly two cubic vertices. Let their distance be $a\ge1$, and let the four other arm lengths sum to $s$. Taking the joining path as base in (3) gives
```math
F=\sum_i l_i^2-s^2+s+2+a(2-s).
```
Indeed the base transmissions sum to $a(a+1)$, the weighted pair term is $a$, and each $w_i=a$. Since $s\ge4$ and $s^2-\sum l_i^2=\sum_i l_i(s-l_i)\ge3s$, the expression is negative. This proves necessity.

### A five-variable lemma

For every integer $K\ge0$ there are five integers $z_i$ with
```math
\sum z_i=0,\qquad \sum z_i^2=2K.\qquad\text{(6)}
```
For zero use all zeros. Otherwise $8K-5\equiv3\pmod8$ is positive. By [Legendre's three-square theorem](https://isa-afp.org/entries/Three_Squares.html) it is $u^2+v^2+w^2$ with $u,v,w$ odd. Choose signs so that $1+u+v+w\equiv0\pmod4$, possible since one sign flip changes the even sum by two modulo four. Take the first four integers to be
```math
\frac14(1+u+v+w,\ 1+u-v-w,\ 1-u+v-w,\ 1-u-v+w).
```
All numerators are congruent modulo four. The entries sum to one and their squared sum is $(1+u^2+v^2+w^2)/4=2K-1$, by expansion. Append $-1$.

### Sufficiency for six or more leaves

Delete the leaves from $S$, leaving a tree on its branch vertices, possibly a singleton. Replace each remaining edge by a path of length $J=R^2$ to form the base $P$. Use (3) with the $\ell$ leaf edges as variable paths. Then $J\mid a$ and $J\mid w_j$, because every attachment is a branch vertex and all distances between branch vertices are multiples of $J$. Also $R\mid c$. To see this, each branch vertex has transmission in $P$ divisible by $R$. Distances to the other branch vertices are multiples of $J$, and distances to the interiors of each expanded edge sum to
$(J-1)d+J(J-1)/2$, where $d$ is the distance to the nearer endpoint, a multiple of $J$. The triangular term is divisible by $R$ since $R(R^2-1)$ is even. The remaining terms in $c$ are visibly divisible by $R$.

Use translated lengths $l_j=h_j-w_j/R$. For all $h_j$ multiples of $R$, the $l_j$ are integer multiples of $R$ and (3) is divisible by $R$. The translation makes the linear coefficient of every $h_j$ in the summation of (3) equal to $R/2$. Hence, with $\sum h_j$ fixed, the change in $F$ is exactly $R/2$ times the change in $\sum h_j^2$.

Take $h_1=\cdots=h_{\ell-1}=H$ and $h_\ell=sH$. Choose a fixed rational $s>1$ such that
```math
0< f(s):=\frac{(\ell-1+s)^2}{R}-\frac{\ell-1+s^2}{2}<\frac14 .
```
Indeed $f(1)>0$ by (5) and $f(s)\to-\infty$ since $R>2$. Continuity and density of the rationals give the choice. Let $H$ run through multiples of $R$ times the denominator of $s$. All lengths are positive for sufficiently large $H$. For the resulting defect $F_0$, the integer $K=-F_0/R$ satisfies $K/H^2\to f(s)$ by the quadratic terms of (3). Eventually $`0<K<H^2/4`$.

Use (6) to add $z_i$ to the first five $h_i$. They start equal, so this preserves the sum and increases the sum of squares by $2K$. The defect rises by $RK$ to zero. Each $`|z_i|\le\sqrt{2K}<H/\sqrt2`$, and the translations are fixed constants. All leaf-edge lengths therefore tend to infinity. This proves sufficiency for $\ell\ge6$.

### The smaller reduced trees

The handshaking identity $\ell-2=\sum_{d_v\ge3}(d_v-2)$ leaves just four possibilities with $\ell\le5$ and (5). For three leaves the only possibility has $R=1$. For four leaves only the 4-star qualifies. For five leaves the partitions of three give a 5-star, a cubic vertex joined to a quartic vertex, or three cubic vertices in a path. The internal edges in this paragraph all have length one.

Use the following initial lengths. A vertical bar separates successive branch vertices on the base path. To each row add $x$ to the very first length and $y$ to every other length. We give the coefficients of the resulting **doubled** defect
```math
2F=A x^2+2Bxy+C y^2+F_1x+G_1y.\qquad\text{(7)}
```

| Seed | Leaf lengths | $R$ | $A$ | $B$ | $C$ | $F_1$ | $G_1$ |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | $21,1,2,3$ | 3 | 1 | −6 | −9 | 21 | −279 |
| 2 | $14,1,2,8,11$ | 6 | 4 | −8 | −8 | 30 | −288 |
| 3 | $13,1\mid 1,1,6$ | 4 | 2 | −8 | −16 | 22 | −268 |
| 4 | $19,1\mid 2\mid 1,1$ | 3 | 1 | −8 | −20 | 19 | −352 |

Here are details for checking the arithmetic. In row order the values of $(a,c)$ in (3) are $(0,6),(0,30),(1,19),(2,18)$ and the site weights $w$ by group are $(0),(0),(3,1),(3,2,3)$. Substituting each row at zero gives $F=0$. For $d=\ell-1$ the quadratic coefficients are $A=R-2,\ B=-2d,\ C=d(R-2d)$. With initial lengths $l_j$ and $s=\sum l_j$, the first linear coefficient is $2w_1+R(2l_1+1)-4(a+s)$ and the second is the sum of this expression over indices $2,\ldots,\ell$ with $1$ replaced by $j$ in the subscripts. Both independent verifiers also recover (7) from values on $`\{0,1,2\}^2`$.

Set $Z=B^2-AC$, $U_0=F_1$, $V_0=BF_1-AG_1$. Define
```math
U=2Ax+2By+U_0,\qquad V=2Zy+V_0.
```
Direct expansion gives $V^2-ZU^2-(V_0^2-ZU_0^2)=-4AZ(2F)$. The following positive integers satisfy $p^2-Zq^2=1$.

| Seed | $Z$ | $U_0$ | $V_0$ | $p$ | $q$ |
|---|---:|---:|---:|---:|---:|
| 1 | 45 | 21 | 153 | 161 | 24 |
| 2 | 96 | 30 | 912 | 49 | 5 |
| 3 | 96 | 22 | 360 | 49 | 5 |
| 4 | 84 | 19 | 200 | 55 | 6 |

Starting at $(U_0,V_0)$, iterate $(U,V)\mapsto(pU+qV,ZqU+pV)$. The norm $V^2-ZU^2$ is preserved and both coordinates increase without bound. The matrix has determinant one, so modulo $2AZ$ it belongs to a finite group. Take positive multiples of its order in that group as iteration counts. Then $U-U_0,V-V_0$ are divisible by $2AZ$. Thus
```math
y=(V-V_0)/(2Z),\qquad x=(U-U_0-2By)/(2A)
```
are integers, since $A\mid y$. Both tend to positive infinity because $A,Z>0$ and $`B<0`$. The norm identity proves equality throughout this sequence, completing Theorem 2.

### A sharp numerical consequence

Among all admissible trees of maximum degree $D\ge10$, the minimum possible number of branch vertices is exactly
```math
\frac{(D-2)(D-5)}2-2 .
```
In fact put $k=D-2$ and write $j_v=d_v-2$ at each branch vertex. The strict upper bound in (5) is equivalent to $\sum_v j_v(j_v-3)/2\le3$. One vertex contributes $k(k-3)/2$ and every other contributes at least $-1$. Equality in the resulting lower bound on the number of vertices is attainable. Take a path of branch vertices, one of degree $D$ and $k(k-3)/2-3$ of degree three, adding leaves to meet those degrees. This satisfies (5), so Theorem 2 applies. The minimum here concerns arbitrary trees, without fixing the main string.

## 4. Numerical checks and scope

The classification proof above uses only the displayed arithmetic for its four small cases. The directory `certificates/` supplies those seeds and three illustrative quipus. The BFS checker builds $T$, $L(T)$ and $L^2(T)$ literally. The cut checker assigns masses 1 and $q_v$ at each tree vertex. Each edge contributes the product of the masses on opposite sides to the corresponding unordered weighted sum, since a tree path crosses exactly the edges separating its endpoints. For the quadratic graph it also adds $\binom{q_v}{2}+3\binom{d_v}{4}$ at each center and $(Q-q_v)r_v$ for omissions toward other centers, as in §1. The same-center term counts an extra unit for each partition of four incident edges into two pairs.

The Lean development proves Theorem 1, including the graph distance and counting steps. Theorem 2 and the sharp minimum are paper results. See [README.md](README.md) for reproduction and [PRIOR.md](PRIOR.md) for the scope of the literature search.
