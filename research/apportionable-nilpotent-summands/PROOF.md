# Adjoining nilpotent summands to apportionable matrices

**Yes.** If $A$ is apportionable and $N$ is any complex nilpotent matrix, then $A\oplus N$ is apportionable. If $A\ne0$, every apportionment constant of $A$ still works for $A\oplus N$. The assertion about constants needs the exception since the only constant of a zero matrix is zero.

## Question and conventions · citation

Dustin R. Baker, Bryan A. Curtis, Joe Miller and Hope Pungello, [*Matrix Apportionment: General Cases and Apportionment Constants*](https://journals.uwyo.edu/index.php/ela/article/download/10373/7524#page=7), *Electronic Journal of Linear Algebra* **42** (2026), 708–729, [doi:10.13001/ela.2026.10373](https://doi.org/10.13001/ela.2026.10373), p. 714 ([preprint p. 7](https://arxiv.org/pdf/2508.21297#page=7)).

> Question 3.3. Is $A\oplus J_m(0)$ apportionable for every $m\ge 1$ and every apportionable matrix $A$?

By their §§1–1.1, a uniform matrix has entries of one common modulus. A complex square matrix $A$ is apportionable if $B=MAM^{-1}$ is uniform for some invertible complex $M$. The possible common moduli form $K(A)$. No unitarity condition is imposed. We use $J_m(0)$ with ones on its superdiagonal. A chain of length $m$ with nonzero successive coefficients gives this block after rescaling and reversing the chain basis.

Lemma 2.2 of the paper treats zero summands, Lemma 2.3 completes a split pair $VU=I$, which is the linear algebra behind §1, and Theorem 3.2 treats nilpotent matrices. These are results of Baker, Curtis, Miller and Pungello. We include constructions for both special cases to give a self-contained proof. The scalar and zero cases below share a separate construction.

## 1. Splitting coordinates · hand proof

Fix a uniform representative $B=(b_{ij})$ of $A$ of order $n\ge1$ and modulus $\kappa$. Replace each coordinate $j$ by a group of $q_j\ge1$ coordinates. Write $\mathbf1_q$ for a column of $q$ ones. For each group take a row $v^{(j)}$ of unit-modulus numbers with sum 1. A group of length one uses the row $(1)$. Define
$$
 (Uz)_j=\mathbf1_{q_j} z_j,\qquad (Vy)_j=v^{(j)}y_j
$$
where group components of $y$ are columns. All row products are complex linear, without conjugation. Then $VU=I_n$, and
$$
 \mathbb C^{\sum q_j}=\mathrm{im}\, U\oplus\ker V,\qquad
 (UBV)_{ij}=b_{ij}\mathbf1_{q_i}v^{(j)}
$$
in block notation. Indeed $y=UVy+(y-UVy)$, and $Uz\in\ker V$ implies $z=0$. Thus $UBV$ is uniform, acts by $B$ in the basis of columns of $U$, and kills $\ker V$.

Any correction $C$ with $CU=0$ and $VC=0$ leaves these spaces invariant and gives
$$
 UBV+C\ \sim\ B\oplus (C|_{\ker V}).
$$
This is the step that protects the existing blocks at zero. In particular $m=1$ works with no correction, using one group of length two with row $(w,\bar w)$, where $w=e^{\pi i/3}$ and $w+\bar w=1$. This also gives a way to append any number of separate zero blocks.

## 2. An entry calculation · hand proof

Use a group of size $q\ge2$, and let $v$ be a row of phases (complex numbers of modulus one). It need not sum to 1 in this calculation. Assume
$$
 v_i=(-1)^{i-1}\quad(1\le i\le q-2),\qquad
 v_{q-1}=(-1)^{q-2}\ \text{or}\ v_{q-1}=t,
$$
where $|t|=1$. The entry calculation holds for every such $t$. Later we also take $t\ne\pm1$, which is needed only so that the chain links $t-v_i$ in §§3–5 are nonzero. Set $d_i=e_i^\top-e_{i+1}^\top$ for $1\le i<q$. For any zero-one columns $y_2,\ldots,y_{q-1}$ of length $q$, put
$$
 D=\sum_{i=1}^{q-2}(t-v_i)y_{i+1}d_i,\qquad
 H=\mathbf1_qv+D.\qquad\text{(1)}
$$
Then $D\mathbf1_q=0$, and every entry of $H$ has modulus one.

To see this, fix a row. An active term $i$ adds $t-v_i$ in column $i$ and subtracts it in column $i+1$. In column $j$ only terms $j-1,j$ can act. With neither the value stays $v_j$. With only $j$ it becomes $t$. With only $j-1$ it becomes $v_j+v_{j-1}-t$, which is $-t$ for alternating neighbors, or $v_{j-1}$ if $j=q-1$ and $v_j=t$. With both it becomes $v_{j-1}$ by cancellation. Column $q$ never changes. Empty sums, including $q=2$, are allowed.

## 3. Nonzero input and even $m$ · hand proof

Assume $B\ne0$. Then $\kappa>0$ and every $b_{ij}\ne0$. Write $r=m$ and $q=r+1$. Split coordinate 1 into $q$ copies with row $v=(1,-1,\ldots,-1,1)$ alternating throughout. Its sum is 1 since $r$ is even. Keep all other groups single. In this first group set
$$
 x_i=\begin{cases}
 \mathbf1_{\{1,\ldots,i\}}, &i\ \text{even},\\
 \mathbf1_{\{i+1,\ldots,q\}}, &i\ \text{odd},
 \end{cases}
 \qquad 1\le i\le r,
$$
where the indicators are columns supported on the indicated coordinates. The selected interval has even length, so $vx_i=0$. Each column jumps only at its own cut, giving
$$
 d_j x_i=(-1)^i\delta_{ji}.
$$
Thus the $r$ columns are independent and form a basis of $\ker v$, which has dimension $q-1$. Extended by zeros they form a basis of $\ker V$.

Use (1) with $t=w$ and $y_i=x_i$. Add $b_{11}D$ in block $(1,1)$ and zero elsewhere. The resulting block is $b_{11}H$, so the whole matrix is uniform of modulus $\kappa$. The correction kills duplicated vectors and its image lies in $\ker V$ by the properties just proved. On the new space the action is
$$
 x_i\longmapsto b_{11}(-1)^i(w-v_i)x_{i+1}\quad (1\le i<r),
 \qquad x_r\longmapsto0.
$$
All links are nonzero. Section 1 now gives exactly $B\oplus J_m(0)$ up to similarity. This includes $r=2$ and $n=1$.

## 4. Nonzero input, odd $m\ge3$, $n\ge2$ · hand proof

Use §3 with $r=m-1$, and at the same time split coordinate 2 into a pair with row $(w,\bar w)$. In forming $UBV$ use both splits. Retain the correction $b_{11}D$. The kernel of $V$ now has the additional basis vector $h=(\bar w,-w)^\top$ supported on the pair, since $(w,\bar w)h=0$. In all, $\dim\ker V=(q-1)+1=r+1=m$, so $h,x_1,\ldots,x_r$ is a basis of $\ker V$. The first correction kills $h$.

In block $(1,2)$, interchange the two entries of the row $b_{12}(w,\bar w)$ precisely in the rows selected by $x_1$. This preserves every modulus and adds
$$
 b_{12}(\bar w-w)x_1(1,-1).
$$
This block kills constant pairs and has image in $\ker v$. It kills all $x_i$ by support and sends $h$ to $b_{12}(\bar w-w)x_1$, since $(1,-1)h=1$. The coefficient is nonzero. We have one chain $h,x_1,\ldots,x_r$ of length $m$. The two corrections do not interfere: the first lies only in block $(1,1)$, the second only in block $(1,2)$, and every other block is that of $UBV$. So all entries still have modulus $\kappa$. Both corrections satisfy the two conditions of §1. No step uses an inverse of $B$ or any restriction on its spectrum.

## 5. Scalar and zero inputs · hand proof

Here is a single formula for a nonzero scalar with any appended block, and for a lone nilpotent block. For $q\ge2$ and $\epsilon\in\{0,1\}$, take the alternating first $q-2$ entries from §2. Let $s$ be their sum, either 0 or 1. Complete $v$ by the following two entries, using $t=v_{q-1}$ in (1).

| $\epsilon-s$ | $v_{q-1}$ | $v_q$ |
|---|---|---|
| $1$ | $w$ | $\bar w$ |
| $0$ | $w$ | $-w$ |
| $-1$ | $-w$ | $-\bar w$ |

Thus $v\mathbf1_q=\epsilon$. Write $p_i$ for the indicator of the first $i$ coordinates, $1\le i<q$. Use $y_i=p_i$ in (1). The resulting $H$ is uniform of modulus one, and $H\mathbf1_q=\epsilon\mathbf1_q$. Since $d_jp_i=\delta_{ji}$, the $p_i$ together with $\mathbf1_q$ are a basis. Directly,
$$
 Hp_i=(vp_i)\mathbf1_q+(t-v_i)p_{i+1}\quad(i<q-1),\qquad
 Hp_{q-1}=(\epsilon-v_q)\mathbf1_q.
$$
Modulo the constant line $L=\mathbb C\mathbf1_q$ the $p_i$ give one chain of length $q-1$.

**Nonzero scalar $[b]$.** Take $q=m+1$ and $\epsilon=1$. The quotient calculation gives $H^{q-1}\mathbb C^q\subseteq L$, and $H^{q-1}$ fixes $L$ pointwise. It is therefore a projection onto $L$ commuting with $H$. Its kernel is an invariant complement mapping isomorphically onto the quotient. Thus $bH\sim[b]\oplus J_m(0)$, since multiplication by $b\ne0$ just rescales the chain links. Its modulus is $|b|$. For a scalar multiple $bI_n$ with $n>1$ and $b\ne0$, the premise fails since similarity fixes it and its entry moduli differ.

**Zero matrix $A=0_n$.** For $m=1$ use the zero matrix of order $n+1$. For $m\ge2$ take $q=m$ and $\epsilon=0$. Then $H^q=0$, and
$$
 H^{q-1}p_1=(-v_q)\prod_{i=1}^{q-2}(t-v_i)\,\mathbf1_q\ne0.
$$
Indeed any earlier component along $\mathbf1_q$ is killed at the next step. This includes $q=2$ by the empty product convention. Hence $H\sim J_m(0)$. Append $n$ separate zeros by §1 and permute the direct summands. This also covers empty input if order zero is allowed. Multiplying $H$ by any positive constant before appending zeros gives that modulus.

## 6. Consequences · hand proof

**Any nilpotent summand.** By the Jordan canonical form theorem over $\mathbb C$, $N\sim\bigoplus_{i=1}^k J_{m_i}(0)$. Apply the single-block result successively, taking the current uniform output as the next input. At each step similarity on the old summand extends by the identity on the new one. This proves the claim, including $K(A)\subseteq K(A\oplus N)$ for $A\ne0$. In particular the nilpotent part of a matrix may be arbitrary whenever the sum of its nonzero-eigenvalue blocks is apportionable. If there is no such block, §5 starts the construction with any block of size at least two, or the matrix is zero.

**Control of the entries.** Let $\mu_6$ be the sixth roots of unity and $S$ the set of entries of a nonzero uniform representative of $A$. The construction gives a representative of $A\oplus N$ with entries in $S\mu_6=\{s\zeta:s\in S,\ \zeta\in\mu_6\}$. Indeed all the splitting phases used above lie in $\mu_6$, the entry calculation in §2 only produces $v_j,v_{j-1},t,-t$, and §4 just permutes entries in the connecting block. Iteration does not enlarge this set since $\mu_6$ is a group. In particular if $6\mid k$ and the input entries are $k$-th roots of unity, the output entries are too. Also every nonzero nilpotent matrix has a representative with entries in $\mu_6$, by starting with the $\epsilon=0$ construction in §5.

**Two arbitrary apportionable summands.** No. Both copies of $[1]$ are uniform, but their direct sum $I_2$ is fixed by every similarity and fails uniformity. Even distinct positive scalars $a,b$ fail. Suppose a uniform $2\times2$ representative had entries $u,v,z,h$ in row order, all of modulus $c$. Since $u+h=a+b>0$ and $|u|=|h|$, their real parts coincide and $h=\bar u$. Thus $ab=c^2-vz$ and $|c^2-ab|=c^2$, forcing $ab=2c^2$. Yet $a+b\le2c=\sqrt{2ab}<2\sqrt{ab}$, contradicting the arithmetic-geometric mean inequality. This is consistent with the known order-two classification in the source paper.

**Ordinary addition.** If “adding” is read as $A+N$ in the same dimension, take
$$
 A=\begin{pmatrix}1&1\\1&1\end{pmatrix},\qquad
 N=\begin{pmatrix}0&-1\\0&0\end{pmatrix}.
$$
Here $A$ is uniform and $N^2=0$, but $A+N$ has eigenvalues $1,1$. The trace and determinant argument just given applies equally to repeated eigenvalues, independently of diagonalizability.

All universal assertions above are hand proofs. The finite computations described in the [README](README.md) are independent checks outside Lean. No step of the proof uses them.
