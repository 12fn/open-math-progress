# A rational five-state Yang–Baxter gate with no monomial local form

**The minimum local dimension for the obstruction (E.2) in Theorem E.1 of [Pozsgay, arXiv:2609.05121v3](https://arxiv.org/pdf/2609.05121v3) is 4 or 5.** (The question about the minimum is on p. 57. The prose there also discusses phase-dressed Yang–Baxter maps, whose support must braid. We always mean the matrix test (E.2), which allows any support.) Sections 1–3 give an example in every local dimension at least five. They are independent of the lower-bound source. The lower bound in Section 4 is cited: it is Theorem 26 of [Hexagon 2612.03407v1](https://hexagonmath.org/2612.03407v1) (Wentao Zeng). Hexagon is not arXiv: the arXiv paper with the same number is unrelated. Section 5 excludes one class of four-state gates. All computations use exact arithmetic.

## 1. Conventions and the quantifier over bases

Let $V=\mathbb C^D$, let $F$ interchange tensor factors and put $R_{ab}^{cd}=\langle c,d|R|a,b\rangle$. Require
```math
R^*R=I,\quad R^2=I,\quad (R^\Gamma)^*R^\Gamma=I,\quad
R_{12}R_{23}R_{12}=R_{23}R_{12}R_{23},
\qquad R^\Gamma_{(a,c),(b,d)}=R_{ab}^{cd}.
```
These are (2.9), (2.30) and (E.1), with ordinary unitarity included.

In (2.10)–(2.12) the phase-dressed Yang–Baxter-map gate is exactly
```math
R|x,y\rangle=\omega(x,y)|r(x,y)\rangle,\qquad |\omega(x,y)|=1,
```
where $r:X^2\to X^2$ is a bijection with $r_{12}r_{23}r_{12}=r_{23}r_{12}r_{23}$ on $X^3$. The phases in that definition need not make the full gate obey the braid relation. The obstruction sought in Theorem E.1, p. 63, uses the broader matrix test. In the paper's words,

> Here monomial means that every row and every column has exactly one nonzero entry, of unit modulus; arbitrary phases are allowed.

Thus we exclude monomiality of
```math
(V_1^*\otimes V_2^*)R(V_1\otimes V_2)\qquad (V_1,V_2\in U(D))
\qquad\text{(1)}
```
even with **any permutation support**. Distinct bases need not preserve the braid equation. This includes equal bases, reordering and rephasing on each side. A global phase has no effect. The input and output on each site use the same basis as in (E.2). Four unrelated input and output unitaries and nonlocal equivalence of symmetric-group representations are outside (E.2). Whenever a common basis gives monomiality, its support automatically braids by comparing nonzero output positions. Section 5 uses only the matrix test in (E.2).

## 2. Four states and a spectator space

Let $`K=\mathbb F_4=\{0,1,\alpha,\alpha^2\}`$ with $\alpha^2=\alpha+1$. Put $\chi(x)=(-1)^{x+x^2}$, using $x+x^2\in\mathbb F_2$. On $A=\mathbb C[K]$ let
```math
H_{ij}=\tfrac12\chi(ij),\qquad
p(i,j)=(\alpha i+j^2,\ \alpha^2(i^2+j)),\qquad
W=(I\otimes H)P_p(I\otimes H),\qquad\text{(2)}
```
where $P_p|i,j\rangle=|p(i,j)\rangle$. The character table $H$ is a real symmetric involution by character orthogonality. For $D\ge5$ take $V=A\oplus B$ with $\dim B=D-4$. Use the following gate
```math
R|_{A\otimes A}=W,\quad R|_{B\otimes B}=-F,\qquad
R|_{A\otimes B}=F,\quad R|_{B\otimes A}=F .\qquad\text{(3)}
```
**Credits for this construction.** The permutation $p$ is not new. A. S. Donahue, [Zenodo 10.5281/zenodo.25245861](https://doi.org/10.5281/zenodo.25245861) (15 December 2026; first public on 4 December 2026), Theorem 5.2(4), equation (7) at $m=1$, gives this four-state permutation with its involutive, braid and 2-unitary (dual-unitary) properties. Joining sectors by plain flips, as in (3), is the box sum of Lechner, Pennig and Wood, [arXiv:1707.00196](https://arxiv.org/abs/1707.00196), Definition 4.1 to Proposition 4.3. Pozsgay's eight-state gate also uses $-F$ on its second sector. We keep the direct checks below so that the proof is self-contained.

The signs distinguish the sectors. The mixed flips will force the two local bases on $A$ to coincide as sets of lines.

### Verification

Substitution gives $p^2=1$, using $i^4=i$ and $\alpha^3=1$. The first output at fixed $i$ is bijective in $j$, and the second at fixed $j$ is bijective in $i$. Thus $P_p$ and its reshuffling are permutations. Local basis changes preserve reshuffled unitarity since each of the four tensor indices transforms by a unitary, its conjugate or transpose. Hence $W$ is an involution and dual-unitary. Both its unnormalized partial traces are $I$ by the fixed-pair calculation below, applied to $P_p$, and change of basis.

Here is an exact braid check using only field operations. Conjugate both generators on $A^{\otimes3}$ by $I\otimes H\otimes I$. The first becomes $P_p$ on sites 1,2. The second is the permutation for
```math
q(i,j)=(\alpha i+\alpha j^2,\ i^2+\alpha^2 j)
```
on sites 2,3. Indeed $(H\otimes H)P_p(H\otimes H)$ implements the adjoint of $p^{-1}=p$ for the trace pairing, by summing the characters, and $x\mapsto x^2$ is self-adjoint for this pairing. For direct verification compute
```math
p_{12}q_{23}p_{12}(i,j,k)=q_{23}p_{12}q_{23}(i,j,k)
=(\alpha i+\alpha^2 j^2+\alpha^2 k,\ i^2+k^2,\ \alpha i+\alpha j^2+\alpha^2 k).
```
One can check this on the six binary basis vectors alone, since the maps are additive. This alternating calculation matters because a basis change on just one site generally changes the braid relation.

For (3), the four blocks are unitary with the two mixed blocks mutually inverse. After reshuffling they have disjoint row and column sets indexed by ordered sector pairs, and each is unitary. Pure triples braid. For any mixed triple the two ordinary mixed flips move the lone factor past the other factors, with the same final ordering in both words. The two like factors meet exactly once and undergo the same pure gate in the same order. This proves the four identities in all dimensions claimed. The mixed sectors contribute zero to either partial trace, so both traces are $I_A\oplus(-I_B)$.

## 3. Why no pair of bases works

### First force a common basis

This step follows Pozsgay: Lemma E.9 for the partial traces, (E.18)–(E.20) for the splitting of both bases, and the comparison of the two bases there through a flip.

For an involutive dual-unitary monomial matrix both partial traces are diagonal, by Pozsgay's Lemma E.9. Indeed, for support $(i,j)\mapsto(k,l)$, reshuffled unitarity makes $j\mapsto k$ bijective at fixed $i$ and $i\mapsto l$ bijective at fixed $j$. If $l=j$, involutivity and the latter injectivity imply $k=i$. The converse follows symmetrically. For each $i$ a unique $j$ satisfies $k=i$, and likewise on the other side. Thus only fixed pairs contribute, with phases $\pm1$ by involutivity. This argument uses no braid condition.

Under (1) the two traces change by conjugation by $V_1$ and $V_2$ separately. Therefore both local bases must split into bases of $A$ and $B$. For every first-site basis vector $f$ in $A$, choose any second-site basis vector $g$ in $B$. Its existence is where $D\ge5$ enters. The output $g\otimes f$ forces $f$ to be on a second-site basis line in $A$. Consequently the unordered bases of lines on $A$ agree. Rephasing and reordering preserve monomiality. It remains to exclude a **single common** orthonormal basis on $A$ for $W$.

### Detecting an arbitrary common basis by the Pauli expansion

For $v=(x,z)\in K^2$ put $P_v|j\rangle=\chi(zj)|j+x\rangle$. These sixteen matrices are an orthogonal basis of $\mathrm{End}(A)$ by the shift support and character orthogonality. Up to signs, the two conjugation laws for (2) are
```math
W(P_v\otimes I)W^*=\pm P_{a v}\otimes P_{c v},\qquad
W(I\otimes P_v)W^*=\pm P_{b v}\otimes P_{d v},\qquad\text{(4)}
```
where
```math
a(x,z)=\alpha(x,z),\qquad d(x,z)=\alpha^2(x,z),\qquad
b(x,z)=(z^2,\alpha x^2),\qquad c(x,z)=(z^2,\alpha^2 x^2).
```
Indeed $H$ interchanges shift and character labels, and $P_p$ sends shifts by $p$ and characters by $q$. Apply these rules successively to the two inputs. All four label maps are invertible over $\mathbb F_2$.

Let $`\mathcal A`$ be the four-dimensional algebra of matrices diagonal in a proposed common basis. Monomiality implies conjugation by $`W`$ preserves $`\mathcal A\otimes\mathcal A`$. If $`M=\sum_v m_vP_v\in\mathcal A`$, expand $`W(M\otimes I)W^*`$ by (4). For any $`m_v\ne0`$, contraction on the second leg with the coefficient functional of $`P_{cv}`$ isolates a nonzero multiple of $`P_{av}`$, since $`c`$ is injective. Thus $`P_{av}\in\mathcal A`$. The other input gives $`P_{bv}\in\mathcal A`$ since $`d`$ is injective. This works for arbitrary complex bases.

Let $S$ be the union of Pauli supports of elements of $\mathcal A$. Then $|S|\ge4$ by dimension, while $\mathcal A$ contains the $|S|$ independent matrices labelled by $aS$. Hence $|S|=4$, $aS=S=bS$ and $0\in S$ because $I\in\mathcal A$. The three nonzero elements form one orbit under multiplication by $\alpha$. Thus $S$ is a line over $K$.

No such line is invariant under $b$. Indeed
```math
b^2(x,z)=(\alpha^2 x,\alpha z).
```
Its only invariant $K$-lines are the two coordinate axes, which $b$ interchanges. This contradiction proves (3) has no monomial form under (1).

**Sharpness of the basis argument.** On $A$ alone, $(I\otimes H)W(I\otimes H)=P_p$. Thus this four-state block alone answers the homogeneous-basis variant but fails the obstruction in Theorem E.1. The script also verifies that $p$ itself braids on all 64 triples. Extending the same second-site Fourier change by the identity on the fifth state leaves four nonzero entries in each of the eight mixed columns.

### Reproduction

Run `python3 -B five.py` ([source](five.py)). [4R.txt](4R.txt) gives the integer matrix $4R$ in lexicographic order on $0,1,\alpha,\alpha^2,$ extra state, with outputs on rows. The script represents $0,1,\alpha,\alpha^2$ by $0,1,2,3$ and builds the integer matrix $4R$ directly by summing the two Fourier factors in (2). It tests symmetry, the ordinary and reshuffled Gram identities, all 125 braid columns, both partial traces, all 32 conjugations in (4) and the finite line obstruction. The proof that every hypothetical basis leads to one of these lines is mathematical.

## 4. Lower bound and prior work

[Counterexamples to the Galindo–Rowell conjecture, Hexagon 2612.03407v1](https://hexagonmath.org/2612.03407v1) ([PDF](https://hexagonmath.org/pdf/2612.03407v1)), contributed by Wentao Zeng, Theorem 26, pp. 31–34, proves every unitary involutive braid operator in dimensions at most three is monomial in a common site basis. This implies the lower bound even with the stronger restriction $V_1=V_2$. Its four-dimensional examples for a different classification problem have identity pure blocks up to sign in dimensions greater than one. Their reshuffled pure blocks have rank one and fail dual unitarity.

We checked the use of Theorem 26 against its proof. In particular it addresses the actual site basis. Its scalar trace $I$ case in dimension three obtains the two descriptions of the same negative eigenspace from the end contractions in (8.10). The critical rank step in (8.11) is consistent since the two squared singular values of a singular normalized slice have sum and sum of squares both two, forcing both to be one. The determinant factorization (8.13) either identifies the three basis lines intrinsically from the three pairwise plane intersections or has vanishing prefactor. In the latter case the phases factor as $d_i/d_j$ and diagonalizing the resulting single unitary gives a common basis. The lower bound here cites that preprint as a theorem, with no claim of formal verification.

## 5. No four-state Clifford gate is a counterexample

A four-state gate cannot satisfy the obstruction if it normalizes the Pauli operators up to phases in a common two-qubit realization of each four-state site. This includes $W$. Here we use only ordinary unitarity, involutivity and dual unitarity.

Identify one-site Pauli labels modulo phases with $E=\mathbb F_2^4$ with its nondegenerate alternating commutation form $\langle\ ,\ \rangle$. For example the labels above have pairing $\mathrm{Tr}_{K/\mathbb F_2}(xz'+x'z)$. Conjugation gives a linear map on the additive labels (multiplication modulo phases) preserving commutation, hence a symplectic involution
```math
S=\begin{pmatrix}a&b\\ c&d\end{pmatrix}
\quad\text{on }E\oplus E .
```
It is self-adjoint for the direct sum pairing because its inverse is itself, so $a$ is self-adjoint. Also $c$ is injective. Otherwise a nonzero label $v$ would give $R(P_v\otimes I)=(Y\otimes I)R$ for some $Y$. All contractions $X$ of $R$ on the second site would satisfy $XP_v=YX$. Reshuffled invertibility makes these $X$ span every matrix, forcing $P_v$ scalar.

We show $a$ has an invariant two-dimensional isotropic subspace $L$. If $a$ has a binary eigenvector $v$, the symplectic quotient $v^\perp/\langle v\rangle$ inherits a self-adjoint transformation. In symplectic dimension two such a transformation has equal diagonal entries in a symplectic basis, hence has a binary eigenvalue by its characteristic polynomial. Lift the corresponding eigenline to get $L$.

If there is no binary eigenvector, the characteristic polynomial is $(t^2+t+1)^2$. Indeed, with $J$ the Gram matrix of the pairing, $J(tI-a)$ is symmetric with constant diagonal. In its determinant all permutations other than involutions cancel with their inverses in characteristic two. The remaining terms are products of constants and squares. Thus the characteristic polynomial is a square and the only irreducible binary quadratic is $f=t^2+t+1$. Now $f(a)^2=0$. If $f(a)\ne0$ its image has dimension at most two and at least two by absence of eigenvectors. It is isotropic by self-adjointness and square zero. If $f(a)=0$, choose nonzero $v$ with $\langle v,av\rangle=0$. This is one linear equation by self-adjointness in characteristic two. Then $v,av$ span the required plane.

Put $M=cL$. This is a plane by injectivity, isotropic because
```math
\langle cu,cv\rangle=\langle u,v\rangle-\langle au,av\rangle=0\qquad(u,v\in L).
```
From $S^2=I$, $bc=I-a^2$ and $dc=-ca$. Thus $S$ preserves $L\oplus M$. The four commuting Paulis on each plane span a four-dimensional diagonal algebra in a joint eigenbasis, hence the full diagonal algebra on that site. The two bases may differ. Conjugation by $R$ preserves their product diagonal algebra and permutes its rank-one projections, exactly monomiality under (1).

As a cross-check, `python3 -B planes.py` ([source](planes.py)) enumerates all 1,024 self-adjoint binary maps $a$ and all 15 isotropic planes. Each map preserves at least one plane.

This leaves four-state gates outside this Clifford class. We have neither a general exclusion nor an example for them.
