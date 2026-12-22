# Independent sets on the square–octagon lattice

## Statements

Write $f(m,n)$ for the number of independent vertex sets, including the empty set, in the union of the edge cycles of an $m$ by $n$ rectangle of octagons. Both parameters are positive integers. We use Zhang's later free boundary convention, [§2, Figs. 1–3](https://minerva-access.unimelb.edu.au/server/api/core/bitstreams/cbbf657a-186d-5efe-8c97-9960ded05d57/content#page=3) and [thesis §7.2](https://minerva-access.unimelb.edu.au/server/api/core/bitstreams/68170a28-838a-58ad-8e6b-9fbd6ea8ea5d/content#page=119). The word “hexagons” there conflicts with the pictures. The gluing conditions (i), (ii)(a)–(c), vertex count and pictures specify the same octagon graph used here.

**Theorem 1.** The joint limit exists and satisfies
\[
  1.549560101335769447091537724760
  < \eta := \lim_{m,n\to\infty} f(m,n)^{1/(4mn+2m+2n)}
  < 1.549560101335769447091538174606.
\]
The usual entropy per vertex lies strictly between the natural logs of these two rationals. This tightens the interval for the activity-one hard-core model. No claim of a closed form is made.

**Theorem 2.** All 81 values for $1\le m,n\le 9$ are given in [free.txt](cert/free.txt), row $n$, column $m$. Exactly 18 of the 57 populated entries in each of the two cited archived free tables differ, as itemized in [README.md](README.md).

**Theorem 3.** For every $m,n$, the residue of $f(m,n)$ modulo 8 is 7 for two odd dimensions, 1 for two even dimensions and 3 otherwise. This test alone detects all 18 wrong entries. More generally, if $d\ge1$ and $v_2$ denotes the exponent of 2 dividing a nonzero integer, then
\[
 v_2(f(m,n+d)-f(m,n))=
 \begin{cases}
  1+(m\bmod 2) & d\text{ odd},\\
  2+v_2(d)& d\text{ even}.
 \end{cases}
\]

## 1. Graph and strips

Take grid points $(i,j)$ for $0\le i\le m$, $0\le j\le n$. For every grid edge make two vertices, called ports, one at each end pointing along that edge. Join them. At each grid point also join each vertical port to each horizontal port there. There are no other edges. Equivalently truncate each corner of each grid cell. Every added edge across a corner belongs to the cycle around that cell and the old edge segments are shared where appropriate. This is exactly the indicated union of octagons. In particular a port pointing out of the rectangle does not exist. There are $2m(n+1)+2n(m+1)$ vertices. Rotation gives $f(m,n)=f(n,m)$.

The earlier [arXiv:0810.0866v2, Fig. 4 and §4](https://arxiv.org/pdf/0810.0866#page=14) uses $M,N$ grid **lines** (the first column has $2M-2$ ports and there are $3N-3$ gluing steps). For $M,N\ge2$ this means $m=M-1,n=N-1$, giving $4MN-2M-2N$ vertices as on p. 17. Thus the limit is the same. In either convention replacing the vertex count by four times the product of the two parameters also gives the same limit since the ratio tends to 1.

Fix a grid column. A state chooses neither, the first, or the second port on each of its $m$ vertical edges. There are $3^m$ states. Let $s(q)$ be the bit mask on its $m+1$ grid points recording whether at least one vertical port at the point is occupied. Given consecutive states $q,q'$, the intervening horizontal edge at level $i$ has
\[
 K_{s(q)_i,s(q')_i}\quad\text{choices},\qquad
 K=\begin{pmatrix}3&2\\2&1\end{pmatrix}.
\]
The endpoints cannot both be occupied, and a set bit forbids its corresponding endpoint. Different levels are conditionally independent. Thus Zhang's symmetric three-step matrix is
\[
 T_m(q,q')=\prod_i K_{s(q)_i,s(q')_i},\qquad
 f(m,n)=\mathbf{1}^t T_m^n \mathbf{1}.                     \tag{1}
\]
Indeed these states are exactly Zhang's $Q_m$, and the two intermediate columns of horizontal ports are Zhang's $P_m,P_m$, with disjoint occupied masks. Formula (1) counts once by fixing the vertical states then choosing horizontal edges.

Let $Z_m(w)$ count on a cylinder with $w$ grid columns arranged cyclically and $m$ vertical edges per column, $w\in\{22,24\}$. Closing the sequence of states imposes equality at the seam and includes the horizontal edges across it. There is one fixed origin and no division by rotations. Consequently
\[
 Z_m(w)=\operatorname{tr}(T_m^w)=\mathbf{1}^t B_w^m\mathbf{1}.   \tag{2}
\]
For the second equality take rows, now states on $w$ horizontal edges of a cycle. They are again three choices per edge. Write $s$ for the occupied horizontal port mask on the $w$ grid points. The same formula with $w$ factors of $K$ defines $B_w$ on full states. The $m+1$ rows have $m$ transitions. This is the trace-to-cylinder argument of Zhang, Lemma 2.2, in explicit coordinates.

## 2. Existence and normalization

Write $r_m$ for the largest absolute eigenvalue of $T_m$, strictly positive by symmetry and nonzero entries. Let $D_m=3^m$. For $F=T_m^n$, the spectral theorem gives
\[
 r_m^{2n}\le \sum_{ij}F_{ij}^2
 =\operatorname{tr}(T_m^{2n})\le D_m r_m^{2n}.
\]
Since entries are nonnegative the sum of squares is at most the square of the sum. In the other direction Cauchy–Schwarz gives $(\sum F_{ij})^2\le D_m^2\sum F_{ij}^2$. In particular $r_m^n\le f(m,n)\le D_m^2 r_m^n$. Set $a_m=\log(r_m)/m$. Then
\[
 a_m\le \frac{\log f(m,n)}{mn}\le a_m+\frac{2\log 3}{n}.
\]
Rotation gives $a_m-a_n\le (2\log 3)/m$ and the reverse bound with $m,n$ swapped. Thus $a_m$ is Cauchy. If its limit is $p$, the middle expression tends jointly to $p$. The per-vertex exponent divides this by $4+2/m+2/n$, proving existence and
\[
 \eta=\exp(p/4),\qquad r_m^{1/m}\longrightarrow\eta^4.     \tag{3}
\]

## 3. Two cylindrical widths suffice

We use the symmetric-strip method of Calkin and Wilf as developed for this lattice by Zhang. In place of a free strip ratio we can take a ratio of **even traces**. For every fixed $m$, summing even powers of the real eigenvalues in (2) gives
\[
 r_m^{24}\le Z_m(24)\le r_m^2 Z_m(22).                  \tag{4}
\]
The first inequality keeps a term of maximum modulus. The second bounds each factor of degree two separately. No positivity of individual eigenvalues is required.

Let $a,b,c>0$ be numbers and suppose strictly positive vectors on the two row state spaces satisfy
\[
 B_{22}v\le av,\qquad bu\le B_{24}u\le cu              \tag{5}
\]
componentwise. For any nonnegative matrix $B$ and $Bv\le av$, normalize $v$ to minimum 1. Then $B^m\mathbf{1}\le a^m v$ by induction. For the lower comparison normalize the corresponding vector to maximum 1, so its sum is at least 1 and $B^m\mathbf{1}$ dominates $b^m$ times that vector. Using (2) gives constants $C_1,C_2>0$ independent of $m$ with
\[
 Z_m(22)\le C_1 a^m,\qquad b^m\le Z_m(24)\le C_2 c^m.
\]
Combine with (4), take $m$-th roots and use (3). This proves
\[
 b\le \eta^8 a,\qquad \eta^{96}\le c.                 \tag{6}
\]
These arguments also show that the cylinder gives the same bulk limit if both dimensions diverge. Indeed for general $w\ge3$ the cylinder adds a wrap edge with two new ports at each grid level to the free graph of size $m$ by $w-1$. Every free choice extends by leaving these ports empty and has at most $3^{m+1}$ extensions. The resulting change of log count and vertex count divided by $mw$ vanishes. Closing the other direction too adds $w$ such edges and gives the same conclusion for tori.

## 4. An integer certificate for (5)

For a cyclic row let $g(s)$ be the number of horizontal states giving mask $s$. A zero forces both ports empty. At a one write W, E or WE for the nonempty subset of west and east. Following an occupied east port, the next point cannot use west. In a run of $k$ ones flanked by zeros, there are $k+1$ words of the form $\mathrm{W}^i\mathrm{E}^{k-i}$ with $0\le i\le k$ (only single ports), and $k$ of the form $\mathrm{W}^i(\mathrm{WE})\mathrm{E}^{k-1-i}$ with $0\le i<k$ (one double port). Different runs are independent. Thus $g$ is the product of $2k+1$ over runs. For all ones there are just the two consistent directions, since any E forces all following points to use E alone. In particular every cyclic mask occurs.

Lift a vector $z$ on masks to the full state space by giving every state of mask $s$ the value $z_s$. On these vectors $B_w$ acts by the lift of
\[
 M_w=K^{\otimes w}\operatorname{diag}(g).
\]
This follows by grouping the sum over the next state by its mask. Hence it suffices to check (5) with $M_w$. Both the kernel and $g$ respect cyclic rotations and reflections, so for invariant vectors it suffices to check one representative per orbit.

The integer files [w22-0](cert/w22-0.txt) and [w24-0](cert/w24-0.txt) through [w24-3](cert/w24-3.txt) give such vectors, one positive integer per line. Concatenate chunks in numerical order, restarting at each width. Use increasing integers from 0 through $2^w-1$ as masks, padded to $w$ bits, taking just the least member of each orbit. There are 96,909 coordinates at width 22 and 352,698 at width 24. The verifier scans in this order, assigning all rotations of each new word and its reversal the same weighted coordinate $g(s)z_s$. This visits exactly one representative per orbit since orbits partition the masks.

[check_entropy.py](check_entropy.py) uses Python integers. With $H=\left(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\right)$, $H^3=K$. One pass of `disjoint` pairs masks differing just at one bit and replaces their two entries $(x,y)$ in bit order by $(x+y,x)$. It does this for each bit, so the pass applies $H^{\otimes w}$, since transformations in distinct factors commute. Three passes therefore give $M_w z$. This differs from the producer [search.cpp](search.cpp), which uses fixed-size limbs, direct $K$ transforms, and traces of two-state port recurrences. The producer is dispensable. No assumption that it converged, avoided overflow, or even used a valid iteration enters the proof.

Put $S=10^{20}$ and for each representative $i$ form
\[
 t_i=\left\lfloor S (M_w z)_i / z_i\right\rfloor .
\]
The verifier obtains the following exact integers.

| $w$ | $\min t_i$ | $1+\max t_i$ |
|---:|---:|---:|
|22|5474461953031890405055583220621575566|5474461953031890405055583220621941215|
|24|181973792224554447125250674890650949927|181973792224554447125250674890738092641|

Read $A$ from the upper column at 22 and $B,C$ from the lower and upper columns at 24. Division by $S$ gives $a,b,c$ in (5) directly. The quotient bounds also bracket the spectral radius as printed by the program. For example conjugate the full matrix by the positive diagonal of the lifted vector to get those row-sum bounds. For this positive matrix the eigenvalue of a positive eigenvector lies between the smallest and largest row sums by taking a minimum and maximum coordinate (Perron–Frobenius). The proof of (6) needs only (5).

The five lines of [bounds.txt](cert/bounds.txt) are $A,B,C,L,U$ with $L,U$ the theorem's lower and upper decimals multiplied by $D=10^{30}$. The verifier checks
\[
 A L^8 < B D^8,\qquad C D^{96}< S U^{96}.
\]
With (6) and positivity these prove Theorem 1, strictly. All decimal endpoints are terminating rationals. There is no use of a floating-point logarithm, eigenvalue, or root in verification.

## 5. Two free counts and a kernel computation

For (1) let $g_m(s)$ count the $Q_m$ states with mask $s$ on the $m+1$ points of a **path**. Let $P=K^{\otimes(m+1)}$ and $G=\operatorname{diag}(g_m)$. Grouping all the column states by masks gives
\[
 f(m,n)=g_m^t(PG)^n\mathbf{1}.                          \tag{7}
\]
The initial state has weight $g_m$ and each new one contributes a kernel and a weight. In [table.py](table.py), $m,n$ are interchanged by rotation. The program forms the initial column of weights by looping over the three endpoint choices on each path edge and marking their union. Then it iterates $v\mapsto GPv$ and sums the result, the transpose form of (7).

The Lean recurrence in [Counts.lean](lean/Counts.lean) uses a separate construction of $g_m$. Scan the path from the first bit to the last. At each step $a,b$ are counts with previous forward port absent, present, respectively. Start at $(0,1)$ to force the nonexistent incoming port unused. For zero the new counts are $(a+b,0)$. For one they are $(a,2a+b)$ since the backward-only choice requires a free predecessor, and forward occupation allows two choices after an empty predecessor and one after an occupied one. At the last bit the forward port is missing, so return $a+b$ or $a$ respectively. The recursive tensor multiplication splits a list on its highest bit. By induction on the number of bits, applying it to each half and mixing by $K$ gives $P$. The kernel checks all 81 outputs of (7) with the dimensions interchanged. The equivalence of the program definitions and the graphs is justified here on paper.

**Standalone verification of Theorem 2.** [check_free.py](check_free.py) uses no transfer formula. Scale grid coordinates by four, with ports displaced by one along each grid edge. In each square with top left $(4i,4j)$ add this cycle of offsets in order, closing back to the first vertex,
\[
 (0,1),(0,3),(1,4),(3,4),(4,3),(4,1),(3,0),(1,0).
\]
Merge equal coordinates and duplicate edges. These cycles give the port graph by construction. Process the lexicographically sorted vertices one at a time. The key in the counting dictionary consists of the occupied processed vertices having an unprocessed neighbor. Initially the empty key has count one. Each new vertex can be omitted, or included if none of its neighbors is in the key. These cases are disjoint and exhaustive because every earlier neighbor has remained live. After the decision erase all processed vertices having no future neighbor and sum multiplicities of equal keys. Only the current vertex and its neighbors can newly expire. By induction the counts are precisely the numbers of independent sets in the processed subgraph with each key, so the final empty key gives the desired number. The checker reconstructs each orientation separately, checks all 81 counts and compares them with the 57 printed values. [check_source.py](check_source.py) separately checks the transcription against both source PDFs in memory.

## 6. A divisibility law and a short error test

For the path in (7), delete the all-ones mask, which is impossible. Each of the $m$ edges can cover at most one of the $m+1$ points. Any other mask occurs with **odd** multiplicity. Internal runs have $2k+1$ choices by §4, while a run reaching the first endpoint is forced forward throughout and a run reaching the last endpoint is forced backward. This includes the empty product for all zeros. Deletion has no effect on (7) since the missing weight was zero. Below $g,P,G$ are restricted to the remaining masks.

Put $M=PG$. Since $K\equiv I\pmod 2$, we have $M=I+2R$ over the integers. Moreover $R$ is symmetric modulo 2. For different masks $s,t$, the difference of the two entries of $M$ is $P_{st}(g_t-g_s)$, divisible by 4 since both factors are even. Put $J=R+R^2$, so $M^2=I+4J$ and $J$ is symmetric modulo 2. Write $e=\mathbf{1}$. Modulo 2,
\[
 e^t R^2 e=(Re)^t(Re)=e^t R e
\]
because a bit squares to itself. Thus $e^tJe=0$ modulo 2, and the same argument gives $e^tJ^2e=e^tJe=0$ modulo 2. Since $g\equiv e$ and $M\equiv I$ modulo 2, for $j=1,2$ the integer $g^t M^n J^j e$ is even.

Write $\Delta_d=f(m,n+d)-f(m,n)=g^t M^n(M^d-I)e$. It follows that $\Delta_2$ is divisible by 8 and
\[
 \Delta_4=2\Delta_2+16g^tM^n J^2e\equiv2\Delta_2\pmod{32}.   \tag{8}
\]
In particular the values modulo 16 have period dividing 4 in $n$, hence by rotation also in $m$. The needed base square, verified in §5, is
\[
 (f(m,n)\bmod16)_{m,n=1}^4=
 \begin{pmatrix}15&11&7&3\\11&1&3&9\\7&3&15&11\\3&9&11&1\end{pmatrix}.
\]
This proves the mod-8 rule and the case of odd $d$ by subtraction. It also shows $\Delta_2\equiv8\pmod{16}$ for all $m,n$, and (8) gives $\Delta_4\equiv16\pmod{32}$.

For $k\ge1$, $M^{2^k}-I$ is divisible entrywise by $2^{k+1}$ by induction from $M^2=I+4J$ and squaring. In doubling the step from $2^k$ to $2^{k+1}$ the difference becomes twice the old one plus
\[
 g^tM^n(M^{2^k}-I)^2 e,
\]
a multiple of $2^{2k+2}$. For $k\ge2$, $2k+2\ge k+4$. Hence by induction $\Delta_{2^k}\equiv 2^{k+2}\pmod{2^{k+3}}$ for all $k\ge1$. An odd number of consecutive steps of this size has the same residue. This proves Theorem 3. As a consequence for fixed positive width the least period modulo $2^j$ for $j\ge3$ is $2^{j-2}$. This period statement concerns positive lengths starting at 1.

The mod-8 check requires only the top-left two by two square and the proof that $8\mid\Delta_2$. For example $f(4,5)$ must be 3 modulo 8. The printed value ending in 023 is 7 modulo 8 and the transpose ending in 059 is 3. This distinguishes the two candidates. The full counts establish equality to the selected integer. The checker tests the residues on all printed cells and the valuation formula for every $1\le m\le9$ and $1\le n<n+d\le9$.
