# Maximal distance-independent sets on a square tube

## 1. Statement and conventions

Reinhardt Euler, Paweł Oleksik and Zdzisław Skupień, [*Counting maximal distance-independent sets in grid graphs*](https://doi.org/10.7151/dmgt.1707), Discussiones Mathematicae Graph Theory **33** (2013), 531–557, [p. 556](https://bibliotekanauki.pl/articles/30146434.pdf#page=26), ask (with the mathematics transcribed in TeX)

> It is an open problem to fully describe the sequences $(b^\ell(3,3,n))_{n\ge1}$ for any $\ell>0$.

Their superscript denotes a distance parameter. Write $a_n=b^\ell(3,3,n)$, for integers $\ell,n\ge1$. Use the nine transverse sites $H=\{0,1,2\}^2$ with Manhattan distance $d$, and layers $0,\ldots,n-1$. The graph distance between $(i,s)$ and $(j,t)$ is $d(i,j)+|s-t|$ since each edge changes one coordinate by one and coordinatewise shortest paths stay in the box. We require distinct selected vertices to be farther than $\ell$ apart. Such a selection is inclusion-maximal exactly when every vertex is within $\ell$ of it. Indeed a vertex outside all the closed balls can be added, and any permissible addition lies outside them.

**Theorem.** The ordinary generating function $F_\ell=\sum_{n\ge1}a_n x^n=P/Q$ in lowest terms is specified below. All coefficient lists begin at degree zero, $P_0=0$, $Q_0=1$. The following table gives the degrees, the first index from which the homogeneous recurrence holds without exception, and the size of the verifier's transfer when used.

| $\ell$ | $\deg P$ | $\deg Q$ | first homogeneous index | states |
|---:|---:|---:|---:|---:|
|1|41|41|42|380|
|2|78|77|79|871|
|3|42|41|43|598|
|4|48|48|49|547|
|5|38|32|39|396|
|6|37|37|38|371|
|$\ge7$|$6\ell-9$|$6\ell-9$|$6\ell-8$| see §3 |

* For $1\le\ell\le6$, use the $\ell$th pair in the [coefficient appendix](cert/small.json), also printed at the end. Section 2 gives a uniform construction without the appendix.
* For $\ell\ge7$, set $m=\ell-3$, $S_j=\sum_{h=0}^{j-1}x^h$, $t=x^m S_m$, $u=(S_m,S_{m+1},S_{m+2})^T$, $W=\operatorname{diag}(4,4,1)$. Put

$$
 B=\begin{pmatrix}a&b\\c&d_0\end{pmatrix}
   =\begin{pmatrix}1+x^2&x\\2x&x^2\end{pmatrix},
\qquad
 A=\begin{pmatrix}
 a^2&2ab&b^2\\
 ac&ad_0+bc&bd_0\\
 c^2&2cd_0&d_0^2
 \end{pmatrix}.
$$

Then the answer is
$$
 \boxed{Q=\det(I-tA),\qquad P=xu^TW\operatorname{adj}(I-tA)u.}
$$

For every distance, set $a_j=0$ for $j\le0$ as a series convention. **All initial values and all later terms** follow from
$$
 a_n=P_n-\sum_{i=1}^{\deg Q}Q_i a_{n-i}\qquad(n\ge1),
$$
taking absent polynomial coefficients as zero. In particular the homogeneous order is $\deg Q$, minimal even among homogeneous constant-coefficient recurrences over $\mathbb C$ allowed to begin arbitrarily late. Indeed an eventual recurrence with polynomial $R$ and $R(0)=1$ makes $RF_\ell$ a polynomial. Thus $Q\mid R$ by coprimality, which persists over $\mathbb C$ by Bézout. At the minimum order $R=Q$, and the last nonzero residual occurs at $\deg P$.

The original authors already applied transfer matrices, including automatically generated large matrices in §7. They published the first twelve terms for distances 1–3 in Table 15. N. J. A. Sloane's [A231886](https://oeis.org/A231886), [A231887](https://oeis.org/A231887) and [A231888](https://oeis.org/A231888) include Andrew Howroyd's 2017 extensions through lengths 200, 100 and 100. The present coefficients are certified independently of those data. Two of them, for distances 1 and 3, were guessed earlier from those data by Philipp Nuspl (see the README). Here we prove the reduction, compress it by symmetry and establish minimal orders.

## 2. A recurrence at every distance and the six certificates

Fix $\ell$. A letter is a subset $C\subseteq H$ whose distinct members are farther apart than $\ell$. For $0\le j\le\ell$ write
$$
 B_j(C)=\{u\in H:\exists v\in C,\ d(u,v)+j\le\ell\}.
$$
Keep the last $\ell$ layers of a prefix in newest-first order, storing pairs $(A_j,U_j)$ for $1\le j\le\ell$. The index is distance from the **next** layer. The first set is its selection and the second consists of all sites of that layer still uncovered by the entire prefix. Initially use all empty pairs, so fictional layers carry no demand. Discarded real layers must already be fully covered.

For each letter $C$ put $V=\bigcup_{j=1}^{\ell} B_j(A_j)$. Allow the transition precisely if
$$
 C\cap V=\varnothing,\qquad U_\ell\subseteq B_\ell(C).
$$
Prepend $(C,H\setminus(V\cup B_0(C)))$, retain the old pairs for $j<\ell$ with $U_j$ replaced by $U_j\setminus B_j(C)$, and drop the last pair. Accept when every $U$ is empty.

The first test is exactly separation from the prefix since every older layer is out of range. The updated sets remove exactly the newly covered sites. The dropped layer cannot receive later coverage, which proves the second test necessary and ensures the invariant by induction. Consequently every valid word survives and ends accepted, and conversely every accepted word gives one maximal selection. The layer encoding is unique.

Index the reachable states by breadth-first enumeration, with $T_{ij}$ the number of letters taking $i$ to $j$, $e$ the initial row and $f$ the accepting column of zeros and ones. There are at most $2^{18\ell}$ possible states, hence this is a finite prescription uniform in $\ell$. For $n\ge1$,
$$
 a_n=eT^nf,\qquad F_\ell=e((I-xT)^{-1}-I)f.
$$
Subtracting the identity omits the accepted empty word. This formula alone also permits coefficient computation without any precomputed data.

**Finite proof for distances 1–6.** The verifier `check.py` builds this transfer from scratch. It numbers sites row by row, represents sets by nine-bit integers and builds each ball table by adjoining one bit at a time. Its letter test excludes each selected site in turn and tests whether it is hit by the others. For each state it tries every such letter and keeps one list entry per successful transition. With $s$ states and $h=\max(\deg P,\deg Q)$, it verifies by integer vector iteration that
$$
 [x^j]QF_\ell=P_j\qquad (0\le j\le h+s).
$$
The endpoints $h+s$ are respectively 421, 949, 640, 595, 434, 408. To see sufficiency, for $j=h+1+k$, $k\ge0$, the residual equals
$$
  \left(\sum_i Q_i eT^{h+1-i}\right)T^k f.
$$
All exponents used to form the row are positive. Cayley–Hamilton expresses every power from $s$ onwards as a linear combination of the preceding $s$ powers. The first $s$ zeros therefore force all remaining residuals to vanish.

The same checker verifies coprimality by polynomial division modulo 65537. It tests primality by trial division through 256 and verifies both leading coefficients survive reduction. A common nonconstant factor over the rationals would, by Gauss's lemma, give a common integral primitive factor whose leading coefficient survives, contradicting the computed constant gcd. Data comparisons use the entire printed table and the three b-files, including the conventional zero at index zero in the latter. They are cross-checks only. Discovery used compressed ages and distances followed by a modular Euclidean approximation. Neither compression nor reconstruction is assumed correct in this proof.

## 3. From gaps to three types

First let $H$ be any nonempty finite connected graph of diameter $D$, with its own shortest-path distance $d$. Use $H\mathbin{\square}P_n$, whose distance is again the sum of the factor distances. Assume $\ell\ge\max(1,2D-1)$. At most one center (selected vertex) fits per layer. A maximal selection is nonempty. List its centers by increasing layer.

Write $E_i=\sum_{j=0}^{\ell-\operatorname{ecc}(i)}x^j$ where eccentricity is the largest distance from $i$. For consecutive sites $i,j$ define
$$
 L_{ij}=\ell+1-d(i,j),\qquad
 R_{ij}=2\ell+1-\max_{u\in H}(d(i,u)+d(j,u)),\qquad
 G_{ij}=\sum_{g=L_{ij}}^{R_{ij}}x^g
$$
with empty sums zero. Then
$$
 F_{H,\ell}=x E^T(I-G)^{-1}E.
$$

Indeed separation requires gaps at least $L_{ij}\ge\ell+1-D\ge D$, always positive. Two such gaps sum to at least $2(\ell+1-D)>\ell$, so there is no further separation constraint. At transverse site $u$, a center at layer $p$ and site $i$ covers the integer interval centered at $p$ of radius $\ell-d(i,u)\ge0$. Left endpoints and right endpoints each form a nondecreasing sequence, since the gap is at least $D$ and radii differ by at most $D$. Thus coverage of both ends is equivalent to the two exterior blank lengths lying in the ranges of the corresponding $E_i$. Between consecutive centers the intervals must overlap or be adjacent, because otherwise a missed layer strictly between them is missed by every interval. This gives exactly $g\le R_{ij}$. The conditions also suffice. For a single center both end tests apply. Multiplying the two end weights and all gap weights counts every placement once after a factor $x$ for the first occupied layer. Summing over the number of gaps uses the formal geometric series since $G(0)=0$.

Now take the square section, $D=4$. Classify a site by its number $k$ of coordinates equal to 1. The types $0,1,2$ have sizes $4,4,1$ and eccentricities $4-k$. Reflections and coordinate exchange are transitive on each type, so vectors constant by type stay so under $G$. The end vector is $u$ in these coordinates.

For sites $i,j$ let $\bar j$ reflect both coordinates of $j$ about 1. For $a,b\in\{0,1,2\}$ the convex function $|a-v|+|b-v|$ has maximum on $[0,2]$ at an endpoint, giving $2+|a+b-2|$. Adding the two coordinate maxima gives $4+d(i,\bar j)$. Consequently
$$
 (1-x)G_{ij}= x^{m+4-d(i,j)}-x^{2m+4-d(i,\bar j)}.
$$
Here $m\ge4$ ensures the upper exponent is at least the lower. Since $j\mapsto\bar j$ permutes each target type, summing over it gives $t$ times the type sum of $x^{4-d(i,j)}$. This last monomial factors coordinatewise. In one coordinate, aggregating $x^{2-|a-b|}$ over outside values and the middle gives the two rows of $B$. Multiplying two coordinate contributions and collecting by target type gives exactly $A$. Thus the induced matrix is $tA$. The initial sum over sites supplies $W$, proving the displayed formula for $P,Q$.

For clarity on evaluation, let $\delta=\det B=x^4-x^2$ and $T_0=\operatorname{tr}A$. Expansion gives
$$
 Q=1-tT_0+t^2\delta T_0-t^3\delta^3.
$$
Indeed $A$ acts on symmetric tensors of degree two, with eigenvalues $\lambda^2,\lambda\mu,\mu^2$ if $B$ has eigenvalues $\lambda,\mu$ (triangularize over an algebraic closure). Their product is $\delta^3$ and the sum of pair products is $\delta T_0$. Multiplication by $I-tA$ or Cayley–Hamilton yields
$$
 \operatorname{adj}(I-tA)=(1-tT_0+t^2\delta T_0)I+t(1-tT_0)A+t^2A^2.
$$
As $WA$ is symmetric by the site sum, the $A^2$ term can be evaluated using $(Au)^TW(Au)$.

**The bound 7 is sharp.** For $\ell=6$ the displayed formula has denominator degree 27, while the true minimum order is 37, and the counts first differ at $n=7$ (251 true, 243 from the formula). Opposite corners can then be only 3 layers apart, so both parts of the gap argument fail. At $n=7$ the end and consecutive-gap tests reject 8 valid sets, for example the two centers $(0,0)$ in layer 0 and $(2,2)$ in layer 3. They also accept 4 invalid ones, for example $(0,0),(2,2),(0,0)$ in layers 0, 3, 6, whose outer centers are at distance 6. In addition, the range for two equal corners has upper end two below its lower end, so the closed form contributes a spurious negative term.

## 4. No cancellation anywhere in the tail

This step proves the asserted orders. It is independent of the proof that the formulas enumerate the sets.

Keep $z$ independent of $x$, and define
$$
 v=(1,x,x^2)^T,\qquad w=\mathbf 1-zv,\qquad M=(1-x)I-z(1-z)A,
$$
$$
 C(x,z)=\det M,\qquad H(x,z)=w^TW\operatorname{adj}(M)w.
$$
Here $H(x,z)$ denotes a polynomial. On putting $z=x^m$ we get
$$
 C(x,x^m)=(1-x)^3 Q,\qquad x H(x,x^m)=(1-x)^4 P.
$$
Both polynomials have degrees at most 6 in $z$ and at most 12 in $x$ separately, since entries of $M$ have degrees at most 2 and 4 respectively, and entries of $w$ at most 1 and 2. Both coefficients of $z^6$ equal $\delta^3$. For $C$ this follows from $\det A=\delta^3$. For $H$ the coefficient is $v^TW\operatorname{adj}(A)v$. The last column of $A$ equals $x^2v$ and $v^TW(0,0,1)^T=x^2$, giving the claim by multiplying through by $x^2$. Hence for $m\ge4$ the term at degree $6m+12$ after substitution comes only from $z^6$, with coefficient 1. This proves the claimed degrees $6m+9$ and leading coefficients $-1$ for $Q$ and $1$ for $P$.

Write $S$ for the $12\times12$ matrix formed by the six coefficient rows of $z^jH$ followed by the six of $z^jC$, $j=0,\ldots,5$ in each group, in increasing powers $z^0,\ldots,z^{11}$. The needed finite polynomial identity is
$$
\begin{aligned}
 \det S={}&256 x^{24}(x-1)^{34}(x+1)^{10}(1+2x^2)^4\\
 &\cdot (x^4+8x^3+16x^2+x+2)^2 .
\end{aligned}
$$

**Exact verification.** The [factor certificate](cert/resultant.json) uses constant-first coefficients. Each entry of $S$ has degree at most 12, so degree 144 suffices for the determinant and the right side. The standalone `identity.py` checks equality at each of the 145 integers $x=2,\ldots,146$, proving the identity by interpolation. At each such $x$ it constructs $A$ by summing over actual sites, evaluates $C$ as a determinant and $H$ as
$$
 \det\begin{pmatrix}M&w\\-w^TW&0\end{pmatrix}
$$
by cofactor expansion. Evaluations at $z=0,\ldots,6$ determine their seven coefficients exactly. The checker uses the Newton basis $\prod_{j<i}(z-j)$ with coefficient $\Delta^i f(0)/i!$ (successive differences lower the binomial basis by one). It takes the indicated shifted rows and computes the determinant by fraction-free elimination, including row-swap signs. Specifically after $j$ pivots the trailing entries are minors using the first $j$ pivot rows and columns and one extra row and column. The update multiplies a trailing entry by the pivot, subtracts the product of the cross entries and divides by the previous pivot (initially 1). This gives the next minor by the two-by-two determinant identity for a Schur complement of the preceding nonsingular block. If a whole pivot column below and including the diagonal vanishes the determinant is zero. All divisions are checked exact. This describes a reproducible finite proof without assumptions on polynomial factorization software.

Suppose $P,Q$ have a common complex root $\alpha$. It is nonzero by $Q(0)=1$. It is an algebraic unit since $-Q$ is monic with constant $-1$. In particular its primitive irreducible polynomial is monic with constant $\pm1$ by Gauss's lemma. The two cleared polynomials vanish at $(\alpha,\alpha^m)$, so $S(\alpha)$ kills the column of powers $1,\alpha^m,\ldots,\alpha^{11m}$. Therefore $\alpha$ zeros a displayed factor.

The quadratic is irreducible over $\mathbb Q$ (no real root) and is primitive with leading coefficient 2. The monic quartic has no linear factor, since any integer root divides 2 and substitution at $\pm1,\pm2$ gives no zero. A monic integral quadratic splitting would have constants $e,f$ equal to $1,2$ or $-1,-2$ in some order. For linear coefficients $b,c$ we would need $b+c=8$ and $bc=16-e-f$, hence $(b-c)^2=4(e+f)=\pm12$, impossible. Thus this quartic too is irreducible, with constant 2. This leaves only $\pm1$. At $x=1$, $\delta=0,T_0=9,t=m$ so $Q=1-9m\ne0$. At $x=-1$, $\delta=0,T_0=9$ and $t$ is zero or $-1$, again impossible. This proves coprimality for all $m\ge4$ and finishes the theorem.

## 5. A second uniform recurrence, formalized in Lean

The following suffix formulation avoids any matrix or polynomial computations. It is also a separate paper proof of the recurrence checked by `Tube.formula`. Put $r=\ell-1$. A state is two subsets $F,U$ of $\{0,\ldots,r\}\times H$. Each pair $(k,x)$ describes the ball in the remaining word given by $j+d(x,y)\le k$ for future layer index $j\ge0$ and site $y$. A ball in $F$ forbids centers, and one in $U$ requires at least one center. Require in addition that the remaining centers be separated and that every vertex of the suffix be covered by them or belong to a ball in $F$.

Start with empty sets. For an empty suffix, the count is 1 exactly if $U$ is empty, and zero otherwise. For a nonempty suffix sum the shorter-suffix counts over separated first letters $C$ disjoint from the forbidden balls at index zero. Remove from $U$ all balls hit by $C$. Reject if a remaining demand has radius zero. Drop zero radii from $F$ and decrement all surviving radii in both sets. Add $(r,y)$ to the new $F$ for each $y\in C$. Add $(r,x)$ to the new $U$ for every site $x$ of the first layer covered by neither the old $F$ nor $C$ at distance $\ell$.

Indeed shifting past the first layer reduces each ball radius by one. The new forbidden balls express exactly the separation constraints from $C$ and its coverage of the suffix. The new demands express exactly the missing coverage of the first layer. The expiration test is necessary and sufficient for zero-radius demands. Thus admissible completions are partitioned by $C$ and counted bijectively by the indicated smaller problems. Induction on suffix length proves the count, which at the initial state counts exactly the sets in §1. It gives 1 at empty length under the combinatorial convention. Only positive lengths enter $F_\ell$.

## 6. General consequence for fixed sections

For any nonempty finite connected section $K$, let $s$ be the number of vertex orbits under its automorphisms. Let $q_\ell$ be the minimum eventual homogeneous order for the corresponding count on $K\mathbin{\square}P_n$ at distance $\ell$. Then **there are an integer $0\le a\le 2s$ and a periodic integer sequence $c_\ell$ such that $q_\ell=a\ell+c_\ell$ for all sufficiently large $\ell$**. We give a proof since it explains why elimination is useful beyond the square.

Write $D=\operatorname{diam}K$, $m=\ell+1-D$ and $z=x^m$. In §3, after multiplication by $1-x$, the end weights and gap entries become
$$
 1-zx^{D-\operatorname{ecc}(i)},\qquad
 zx^{D-d(i,j)}-z^2x^{2D-\max_u(d(i,u)+d(j,u))}.
$$
These formulas apply in the same large-distance range as §3 and have no negative exponents. As before the end vector is constant on orbits, and the induced gap matrix is obtained by summing over each target orbit for one source representative. The multiplicities at the start are the orbit sizes. Clearing denominators in the inverse-matrix formula gives a rational function of $x,z$ whose denominator is $1-x$ times the determinant of $(1-x)I$ minus the matrix of cleared gap entries (that is, the determinant is taken after subtraction). Hence the denominator has $z$-degree at most $2s$ and constant term 1. Cancel all bivariate common factors over $\mathbb Q$ and call the reduced pair $U,V$. Normalize $V(0,0)=1$. For large $m$ the degree of $V(x,x^m)$ is $am+b$ where $a=\deg_z V$ and $b$ is the $x$-degree of its leading $z$-coefficient. This follows by comparing finitely many monomials. The numerator is nonzero since the counts are positive.

Coprimality and Gauss's lemma give a Bézout identity over $\mathbb Q(x)[z]$. Clearing scalar denominators gives $J U+L V=R(x)\ne0$ for polynomials $J,L$ in the two variables. Thus the specialized gcd always divides the fixed $R$, and zero cannot be a common root. For a nonzero root $\alpha$ of $R$ that is not a root of unity, at least one of $U(\alpha,z),V(\alpha,z)$ is nonzero as a polynomial, since otherwise the minimal polynomial of $\alpha$ divides both original polynomials. The powers $\alpha^m$ are all distinct, giving only finitely many possible coincidences.

If $\alpha$ has order $h$, fix a residue of $m$ modulo $h$. For any fixed derivative order $j$, the derivative of a specialized monomial $x^{i+km}$ at $\alpha$ equals
$$
 (i+km)(i+km-1)\cdots(i+km-j+1)\,\alpha^{i+km-j}.
$$
On the residue class this is a polynomial in $m$, including the case $j=0$. Each derivative of either specialization therefore vanishes identically on that class or has just finitely many zeros there. Only orders below the multiplicity in $R$ are needed for the gcd. Its multiplicity at each root of unity consequently stabilizes on each residue class. Combining the finitely many periods proves eventual periodicity of the gcd degree. Subtract this from $am+b$ and use the recurrence argument of §1. This proves the claim without any uniform assertion about its onset.

## Coefficient appendix

The following JSON is ordered by increasing distance from 1 to 6. Each array includes its constant term.

```json
[
{"P": [0, 10, 16, 86, -212, -906, -140, 6120, -18968, 4768, 71438, -156134, 164514, 35358, -144646, 134388, 64244, 82236, -203874, 164464, 15076, -178968, -266412, -59614, -126156, -194764, -281436, 83142, 318688, 201324, 263516, 114624, 117394, -155240, -8946, -82780, 15904, -9074, 7948, 352, 836, 64], "Q": [1, -5, -8, -76, -109, 804, 133, -2378, 8215, 2373, -24052, 49200, -37730, -11658, 43158, -42812, -14143, -45605, 20870, -93021, -23379, 2154, 30409, 64363, 117090, 129680, 99466, 4063, -84472, -48337, -106221, -45752, -44378, 52610, -12665, 23219, -4467, 3188, -1022, -18, -80, -16]},
{"P": [0, 11, 24, 13, 21, -275, -756, -1084, 98, 2726, 7408, 6015, 5799, -21982, -33662, 3793, 115177, 87624, -100314, -379526, -344453, -318037, 182287, 429995, 797905, 1230694, 1752499, 2303409, -453118, -2093593, -6385912, 1215707, 3875622, 1289445, 5208201, -22414696, -51641008, -33919544, -4488784, 68081520, 95123127, 114071862, 68190549, -1364927, -88423073, -123531120, -174673534, -81985611, 506988, 33718586, 94001583, 24707180, 141097090, 14388581, 117239764, -91757726, 21861780, -163457064, -24044701, -85695980, 55354767, -3809575, 67730733, 13044166, 37176712, -8640135, 5380422, -10713225, 3636737, -10825066, 5237685, -6151799, 4165649, -3880560, 2864690, -1422526, 612434, -127008, 27952], "Q": [1, -2, -7, -29, -41, -60, 174, 510, 1056, 334, -1015, -4479, -4324, -3034, 15955, 24409, 4632, -71398, -108196, -56729, 168307, 281883, 353385, -31699, -531872, -815369, -199925, 861074, 1520147, 1223470, -726507, -2866336, -3373991, -5693337, 2516460, -124654, 9421460, 12190390, 1031854, 6765605, -12763570, 5275071, -10437897, -14253881, -959654, -20083272, -4274735, -5899850, 21019538, 19105961, 32657970, 3514912, 10598949, -23022422, -11216286, -30844092, 9604556, -8353791, 18286806, 6077611, 7290499, -6484601, -372790, -5637170, 3085455, -6926062, 2227805, -977373, 2654592, -1699621, 1508961, -1049425, 550414, -250130, 89082, -20050, 4036, 48]},
{"P": [0, 7, 26, 29, 37, 131, 190, 198, 376, 497, 377, -436, -880, -396, -2870, -5100, -5631, -9920, -6705, -12798, -5398, 9555, 5869, 18228, 21389, 11628, 8035, -328, -13334, -626, -3871, 2348, 6611, 3708, 1963, -1695, -3194, -2030, -282, 44, 180, -68, -128], "Q": [1, 0, -4, -7, -15, -25, -49, -103, -86, -218, -280, -50, -50, 504, 486, 911, 2748, 2308, 4224, 4240, 3627, 3161, -2059, -3332, -5375, -7175, -5185, -2547, -1193, 1040, -99, -303, -673, -1648, -910, -292, -124, 148, 216, 72, 48, 24]},
{"P": [0, 9, 14, 35, 48, 60, 52, 27, 73, -17, -67, -161, -126, 9, -141, -262, -415, -444, -536, -979, -1152, -1172, -1333, -418, -446, -99, 724, 531, 1217, 1454, 1931, 3094, 3040, 2833, 2650, 2187, 1971, 845, -20, -622, -1224, -1988, -1676, -778, -748, -752, -460, 32, 80], "Q": [1, 0, 0, -6, -5, -17, -18, -19, -22, -9, -33, 27, 13, 48, 1, -45, 56, 120, 111, 69, 232, 422, 433, 312, 434, 32, 149, 209, -327, -261, -222, -399, -711, -816, -843, -1020, -627, -565, -782, -126, 44, 114, 472, 682, 312, 160, 380, 176, 40]},
{"P": [0, 9, 18, 23, 31, 35, 37, 26, 27, 56, 74, 70, 16, -35, -129, -242, -316, -256, -172, -94, 16, 127, 77, -43, -50, 84, 187, 124, 60, 52, -4, 4, -8, 0, 16, 32, 0, -32, -16], "Q": [1, 0, 0, -1, -6, -6, -10, -11, -9, -10, -9, -17, -18, -28, -7, 15, 36, 66, 72, 71, 41, 7, -24, -38, -19, 3, 25, -4, -44, -36, 4, 20, 8]},
{"P": [0, 9, 18, 27, 32, 40, 40, 62, 60, 53, 46, 32, 15, -1, -11, -27, -27, -73, -72, -100, -101, -108, -95, -66, -61, -35, -24, 11, 3, -6, -16, -6, 7, 9, 9, 9, 8, 3], "Q": [1, 0, 0, 0, -1, -6, -6, -9, -10, -11, -16, -14, -16, -11, -9, 1, -3, 4, 5, 9, 12, 15, 24, 17, 19, 8, 12, 1, 3, 2, 0, -1, -3, 5, 3, -1, -5, -3]}
]
```
