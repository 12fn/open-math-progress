# A nested set of optimal quantum codes on 99 eight-level sites

**Theorem.** For each row below the greatest minimum distance of a length-99 quantum subspace code of dimension $8^k$ with local dimension eight is $d$. A pure binary-additive stabilizer attains it. The codes may be chosen nested, with the smaller codes contained in the larger ones.

| $k$ | $d$ | $r=d-1$ | $t$ | binary check count $m=7r-1+t$ |
|---:|---:|---:|---:|---:|
|92|4|3|1|21|
|90|5|4|0|27|
|87|6|5|2|36|
|85|7|6|1|42|
|83|8|7|0|48|

The first four rows answer the stated question. The last row is a consequence of using one common degree-six evaluation space. Distance refers to individual eight-level sites. No field-linearity beyond binary additivity is assumed or required. There is no entanglement assistance.

## 1. How binary alternating spaces give the required codes

Use a six-dimensional binary symplectic space at each site and the direct sum of the forms on different sites. Every such local space has a basis $X_0,X_1,X_2,Z_0,Z_1,Z_2$ in which only corresponding $X,Z$ pairs have nonzero pairing. Indeed, pick any nonzero vector and a partner pairing to one, split off the resulting nondegenerate plane by taking its orthogonal complement and repeat.

Identify these labels with the ordinary three-qubit Pauli operators modulo scalar phase, grouping those three qubits into one site. The commutation sign is $(-1)$ raised to the pairing. In the finite-field convention take a binary basis of $\mathbb F_8$ for the $X$ coefficients and its trace-dual for the $Z$ coefficients. The trace pairing is nondegenerate since $\mathrm{Tr}_{8/2}(1)=1$ and one can multiply any nonzero element by its inverse. Thus the binary dot products give exactly the trace-symplectic pairing. A site is in the support iff its label is nonzero. This is the setting of [Ezerman et al., Proposition II.1 and (II.10)](https://arxiv.org/pdf/2405.15057#page=3) and [Ketkar et al., Theorem 13](https://arxiv.org/pdf/quant-ph/0508070#page=11).

For clarity, let $C$ be an isotropic binary check space of dimension $m$. Choose Hermitian involution lifts of an ordered basis. They commute and their products form a group of order $2^m$ without nonidentity scalars, by independence modulo phase. The group average $P$ projects onto their common $+1$ space. Only the identity contributes to its trace, giving dimension $8^{99}/2^m=8^k$ in each row. Taking successive prefixes of the same lifted basis gives the nesting.

An operator $E$ is detectable if $PEP$ is a scalar multiple of $P$. A Pauli anticommuting with a generator has zero compression. A label in $C$ acts by a scalar. A Pauli with label in $C^\perp\setminus C$ preserves the code unitarily and has trace zero there, since each summand of $PE$ is a scalar multiple of a nonidentity Pauli. Thus it is undetectable. The Pauli basis spans all operators on each specified support, so the distance is the least site weight in $C^\perp\setminus C$. We prove the lower bound even on $C^\perp\setminus\{0\}$.

## 2. The local spaces and finite data

Use $K=\mathbb F_2[T]/(T^7+T+1)$. Integer $v$ in $[0,127]$ encodes the polynomial whose bit $i$ is the coefficient of $T^i$. In particular, binary addition is XOR. The quotient is a field. One short check is to square $T$ seven times, obtaining in order the integers $4,16,6,20,22,18,2$. Thus the modulus divides $X^{128}-X$, whose irreducible factors over $\mathbb F_2$ have degrees dividing 7, and neither 0 nor 1 is a root of the modulus. Alternatively, the direct verifier checks for an inverse of every nonzero element. Write $\tau$ for the absolute trace on $K$, the sum of the seven successive Frobenius conjugates starting at the input.

Use the following triples $(x,a_x,b_x)$ in order, identical to [orbits.txt](orbits.txt).

```text
0 1 0
2 63 29
3 33 96
8 88 67
9 60 10
10 72 65
11 87 61
12 10 109
13 42 12
14 33 96
15 72 64
24 54 102
25 2 22
26 115 79
27 20 16
```

Keep the first triple once. Replace each remaining triple by its seven simultaneous conjugates in order of powers $1,2,4,8,16,32,64$. Write $D$ for the resulting ordered set of sites. At each site use the binary alternating form on $K$
\[
 B_x(v,w)=\tau\big(a_x(vw^2+v^2w)+b_x(vw^4+v^4w)\big).
\]
Bilinearity follows from additivity of Frobenius. The form can also be written $\tau(L_x(v)w)$, where
\[
 L_x(v)= a_x v^2 + b_x v^4 + (a_x v)^{64} + (b_x v)^{32}.
\]
Indeed, trace is invariant under squaring and $z^{128}=z$. The trace pairing is nondegenerate as in §1 since $\tau(1)=1$.

**Finite certificate.** The following identities hold.

1. There are 99 distinct $x$.
2. For each site, $L_x(v)=0$ exactly for $v=0,1$.
3. The two lists of field sums satisfy
\[
  \sum_{x\in D}a_x x^e=0\quad(0\le e\le18),\qquad
  \sum_{x\in D}b_x x^e=0\quad(0\le e\le30).
  \tag{1}
\]
Here $0^0=1$. These finite statements are verified by [Certificate.lean](lean/Certificate.lean), with arithmetic justified in [Field128.lean](lean/Field128.lean). They also have the following short independent verification algorithm. Multiply by binary polynomial convolution, clearing each term $T^j$ for $j\ge7$ in descending order by adding $T^{j-7}(T^7+T+1)$. Expand the triples as above and check distinctness. At each triple test $B_x(v,T^i)$ for $0\le i<7$ and all 128 inputs $v$. Exactly the first two inputs give seven zero bits. Accumulate the two arrays in (1) by XOR, starting each site's power at one and multiplying it by $x$ after each use. All 50 entries are zero. This is implemented in [check.py](check.py). [binary.py](binary.py) independently uses exponent arithmetic and $L_x$.

Consequently the quotient $W_x=K/\mathbb F_2$ by the additive subspace $\{0,1\}$ carries a nondegenerate alternating form of dimension six. In particular the label $L_x(v)$ determines the class of $v$ faithfully. No quotient ring structure is used.

## 3. Commuting checks, dimension and small supports

For each row of the theorem use the evaluations modulo $\mathbb F_2$ of
\[
 f(X)=\sum_{j=0}^{r-1} c_j X^j + c_r X^r,
 \qquad c_r\in\operatorname{span}_{\mathbb F_2}\{T^i:0\le i<t\}.
\]
All lower coefficients are free in $K$ except that the constant is represented with low bit zero. The empty span is zero. Normalizing the constant does not affect any quotient label. These are prefixes of one binary basis ordered by degree then increasing bit, omitting the constant 1.

For any polynomials $f,g$ of degree at most six, the sums of $a_x f(x)g(x)^2$ and $b_x f(x)g(x)^4$ both vanish by (1), since the largest exponents are 18 and 30. Interchange $f,g$, add and take the trace to obtain commutation. This applies to the entire flag.

A polynomial giving a check supported on at most eight sites must take values in $\{0,1\}$ at 91 or more distinct points. Hence $f^2-f$ has more roots than its degree bound 12, so it is identically zero. Since $K[X]$ is a domain, $f=0$ or $f=1$, and the normalization excludes 1. This proves independence and rules out all nonzero checks of weight at most eight. Counting coefficients gives $6+7(r-1)+t=m=3(99-k)$.

Let $w$ represent a word orthogonal to the checks, and let $S$ be its quotient support. For $0\le j<r$, test all monomials $uX^j$ with $u\in K$. Even for $j=0$ this is legitimate by the harmless constant adjustment. Nondegeneracy of the trace pairing gives
\[
  M_j(w):=\sum_{x\in S}L_x(w_x)x^j=0.
\]
If $1\le |S|\le r$, the first $|S|$ equations form a Vandermonde system with determinant a product of nonzero differences. Every $L_x(w_x)$ vanishes, contrary to the definition of $S$. This proves the pure lower bound $r+1$ on all supports.

## 4. Explicit logical errors

The following rows after the first column are representatives at the first $r+1$ sites, with zeros elsewhere. These are [words.txt](words.txt).

```text
3 90 98 10 26
4 42 58 40 94 8
5 10 92 48 122 42 20
6 70 46 62 116 70 16 2
7 96 54 108 64 90 14 66 2
```

For each row all displayed symbols after $r$ are outside $\{0,1\}$. Substitution gives $M_j=0$ for $j<r$ and $\tau(v M_r)=0$ for all integers $0\le v<2^t$ in the specified field encoding. These are the finite tests in [Flag.lean](lean/Flag.lean). Equivalently one may just sum the local brackets against each of the $m$ monomials, as in check.py. The errors therefore commute with every check, and §3 excludes membership in the stabilizer. This proves exact distance of the witnesses independently of the upper bounds below.

As a cross-check, the two Python verifiers can compute the restricted ranks. The deficits from full column rank on the first $r+1$ sites are $3,3,3,3,6$ in table order. The complementary ranks are $21,27,36,42,48$. In the cases $m=6(r+1)$ it would be insufficient to infer dependence simply by counting columns.

## 5. Upper bounds for arbitrary subspace codes

We give the argument to make optimality independent of the website. This is a specialization of quantum Singleton and the length obstruction for quantum MDS codes, using the weight-enumerator method of [Huber and Grassl, especially Theorem 10](https://arxiv.org/pdf/1907.07733). It permits degeneracy. In what follows $d$ denotes the proposed optimum in our table.

Suppose a subspace of dimension $N=8^k$ detects all operators of weight at most $d$. Put $n=99$, let $P$ be its projector, and let $\rho=P/N$. For any set $S$ write $\rho_S$ for the reduced state and define
\[
 H(S)=8^{|S|}\operatorname{Tr}(\rho_S^2)
 =\sum_{\operatorname{supp} E\subseteq S}|\operatorname{Tr}(\rho E)|^2.
\]
The sum takes one Hermitian Pauli per label on the grouped qubits, including the identity. The equality is Parseval in the orthogonal Pauli basis on $S$, each element having squared Hilbert–Schmidt norm $8^{|S|}$. Let $u_i$ be the average over $i$-sets $T$ of the sum of these squared expectations on **exact** support $T$. Thus $u_i\ge0$ and $u_0=1$. Averaging $H(S)$ over $s$-sets gives
\[
 F(s)=\sum_{i=0}^{99}\binom{s}{i}u_i.
\]
Indeed every $s$-set contains $\binom{s}{i}$ subsets of size $i$, and each such subset occurs equally often.

Purify $\rho$ by $N^{-1/2}\sum_{a=1}^N |a\rangle_R|\psi_a\rangle$ with an orthonormal code basis. For $|S|\le d$, matrix elements of each operator on $S$ between $\psi_b$ and $\psi_a$ are a scalar times $\delta_{ab}$ by detectability. Tracing the basis outer products over $S^c$ therefore gives zero off the diagonal and $\rho_S$ on the diagonal. Hence $\rho_{RS}=I_R/N\otimes\rho_S$. Complementary marginals of a pure state have identical nonzero spectra by the Schmidt decomposition. Thus
\[
 \operatorname{Tr}(\rho_{S^c}^2)=\operatorname{Tr}(\rho_S^2)/N.
\]
Averaging at $|S|=d-j$ for $j=0,1,2$ gives the three necessary identities
\[
  8^{k+2d}F(99-d+j)=8^{99}64^j F(d-j).                 \tag{2}
\]

Set $h=99-d$. In every row $k+2d\ge99$ and $91\le h\le95$. The first identity implies $F(h)\le F(d)$. Yet $h>d$ and $\binom hi>\binom di$ for $1\le i\le h$. Nonnegativity forces $u_i=0$ throughout that range. Hence $F(s)=1$ for $s\le h$ and (2) requires $k+2d=99$. This already excludes the first two cases. In the equality case the remaining two identities give
\[
  64=1+u_{h+1},\qquad
  4096=1+(h+2)u_{h+1}+u_{h+2}.
\]
Since $1+93\cdot63>4096$, these contradict $u_{h+2}\ge0$. The incompatibility of (2) with nonnegative $u$ and $u_0=1$ is also proved in [Upper.lean](lean/Upper.lean). No assumption of purity, additivity or a classical MDS conjecture enters this argument. This finishes the optimality proof.

## 6. How the certificate was found and what is credited

The starting lead was the scout's projected evaluations and check completion. We use the two Frobenius terms of [Bryan Sanchez, §§2–6](https://brsanch.github.io/results/trace-quotient-stabilizers/paper.pdf), including the quotient and radical viewpoint. See also Bierbrauer and Edel on quantum twisted codes and [McGuire](https://arxiv.org/pdf/2612.17724) on alternating forms. The search here imposes equivariance on a union of orbits, so each full orbit contributes a binary trace to each equation (1). At the fixed point the two coefficients are binary. For the selected representatives, first impose (1) and $L_x(1)=0$ as binary linear constraints, then sample the nullspace until all radicals are exact. They stay exact under simultaneous squaring. This enforces commutation for all five spaces at once. Gaussian elimination on the first few blocks gives the logical errors. The search and its random seed have no role in the validity of the certificate. No priority claim is made for the underlying methods.
