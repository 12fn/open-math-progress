# Product decompositions by changing one quadratic term

## Statement and conventions

For a simple graph $G$ on $V=\{0,\ldots,n-1\}$ write
$$
 q_G(x)=\sum_{ij\in E(G)}x_ix_j\quad\text{in } \mathbb F_2,\qquad
 F_G(x)=(-1)^{q_G(x)}\qquad(x\in\mathbb F_2^V).
$$
Each edge occurs once. Applying controlled $Z$ along the edges to $|+\rangle^{\otimes n}$ gives the normalized state with coefficients $2^{-n/2}F_G(x)$, since each gate flips exactly the signs with both endpoint bits set. Write $r_G$ for the least number of terms in an identity
$$
 F_G(x)=\sum_{j=1}^r c_j\prod_{i\in V}v_{ji}(x_i),\qquad
 c_j\in\mathbb C,\quad v_{ji}\in\mathbb C^2 .
$$
Overall nonzero scaling can be absorbed into the coefficients, and each coefficient into any one factor. This is ordinary complex tensor rank, with all qubits separate. Invertible single-qubit maps and vertex permutations take products to products, and their inverses do too. Thus the rank is constant on an entire local Clifford class, including relabelings. The Schmidt measure in the catalogue is $\log_2 r_G$. See [Hein, Eisert and Briegel, Sec. II](https://arxiv.org/pdf/quant-ph/0307130#page=4) and [Schatzki et al., Eq. (1)](https://arxiv.org/pdf/2209.06320#page=1).

**Theorem.** For the following [Danielsen catalogue](https://www.codetables.de/larsed/entanglement/) representatives,
$$
 8\le r_{19}\le12,\qquad 20\le r_{586}\le32,\qquad
 32\le r_{3718}\le64 .
$$
Here are the edge sets. Each pair of digits is an unordered edge in the first representative column.

| Class | $n$ | Edges |
|---|---:|---|
| 19 | 6 | `01 02 03 12 14 25 34 35 45` |
| 586 | 9 | `01 02 06 14 16 23 27 35 37 45 48 58 67 68 78` |
| 3718 | 10 | `01 04 08 15 18 23 26 29 37 39 45 46 47 49 56 57 59 67 68 78 89` |

All five displayed constructions below use only real products. The bounds on the number required apply even with arbitrary complex factors.

## A two-parity identity

For a set $S$, put $s(x)=\sum_{i\in S}x_i\bmod 2$, and define $t$ similarly from $T$. Suppose the two forms are independent. Define $h=q_G+st$, as a function on bits, so $x_i^2=x_i$. Then
$$
 F_G(x)=(-1)^{h(x)} + 2\,{\bf1}_{s(x)=t(x)=1}(-1)^{q_G(x)}.\qquad\text{(1)}
$$
Indeed the first sign is reversed precisely on the indicated set. This extends the single controlled-$Z$ expansion used in [Schatzki et al., Prop. II.2](https://arxiv.org/pdf/2209.06320#page=4). The benefit comes from using a different set of free sites for each summand.

Assume $Q$ has no internal quadratic cross term in $h$ and $P$ is independent in $G$ and disjoint from $S\cup T$. Then (1) gives
$$
 r_G\le 2^{n-|Q|}+2^{n-|P|-2}.\qquad\text{(2)}
$$
Here is an explicit formula. For a phase polynomial $f$ with no cross terms inside $D$, sum over bit strings $y$ vanishing on $D$. The product for $y$ is
$$
 U(f,D,y)(x)=(-1)^{f(y)}
 \prod_{i\notin D}{\bf1}_{x_i=y_i}
 \prod_{i\in D}(-1)^{(f(y+e_i)+f(y))x_i}.
$$
Only the string agreeing with $x$ off $D$ contributes. On that subcube $f$ is affine with precisely the indicated differences as linear coefficients. Consequently the sum of these products is $(-1)^f$. Use $U(h,Q,y)$ in the first summand. Use $2U(q_G,P,y)$ in the second and keep only strings with $s(y)=t(y)=1$. Both parities depend solely on fixed coordinates and remain independent there, so exactly one quarter of the assignments survive. This proves (2) and specifies every factor and sign.

The following table supplies all data needed to check the construction by hand. Strings denote sets of individual vertices. In each row $S,T$ are disjoint, $S\cup T\subseteq Q$, and the edges inside $Q$ in $G$ are exactly all pairs between $S$ and $T$. Thus adding $st$ cancels them. The listed $P$ contains neither an edge nor a vertex of $S\cup T$, by inspection of the edge lists.

| Class | $S$ | $T$ | $P$ | $Q$ | First + second |
|---|---|---|---|---|---:|
| 19 | 0 | 1 | 24 | 015 | 8 + 4 |
| 586 | 0 | 1 | 346 | 0157 | 32 + 16 |
| 3718 | 0 | 1 | 358 | 0179 | 64 + 32 |
| 586 | 26 | 07 | 138 | 02467 | 16 + 16 |
| 3718 | 06 | 48 | 127 | 03468 | 32 + 32 |

For example, on `02467` in 586 the internal edges are `02 06 27 67`. The product $(x_2+x_6)(x_0+x_7)$ cancels all four at once. In 3718 the analogous edges on `03468` are `04 08 46 68`. The first three rows give the requested lengths exactly. The last two improve on them. This establishes the upper bounds independently of the computer verifications.

## Cut bounds

Write $F_G$ as a matrix with row coordinates $A$ and column coordinates $B=V\setminus A$. Each product has matrix rank at most one. Removing row and column signs leaves the matrix $(-1)^{a^\top M b}$ with $M$ the binary cross adjacency matrix. For $a\ne a'$ the two rows are orthogonal if $M^\top(a+a')\ne0$, since pairing column labels differing in a coordinate with a nonzero coefficient cancels the sum. Thus full binary row rank gives $r_G\ge 2^{|A|}$. For the three graphs one can take the first $\lfloor n/2\rfloor$ sites. `check.py` verifies the orthogonality directly on the amplitudes, giving 8, 16 and 32.

## A parity dimension bound

This section strengthens 16 to 20 for class 586. Work over $\mathbb C$. Let $w\ge1$ and let $E,O$ project onto the even and odd computational parities of $w$ qubits, acting trivially on an additional vector space $H$. We allow either parity to be called good and call its projector $E$, with $O$ the other. For any finite family of vectors
$$
 u_j=a_{j1}\otimes\cdots\otimes a_{jw}\otimes h_j,\qquad Ou_j\ne0 ,
$$
one has
$$
 \dim\mathrm{span}\,\{Eu_j\}\ \le\ w\,\dim\mathrm{span}\,\{Ou_j\}.\qquad\text{(3)}
$$

**Proof.** For $w=1$ the bad slices are nonzero multiples of the $h_j$, so their span contains all good slices after identifying both copies of $H$. Suppose $w\ge2$ and put $W=\mathrm{span}\,\{Ou_j\}$, $t=\dim W$. Sort the family into three groups according as the first factor is supported on 0 only, on 1 only, or on both. Let $d_0,d_1$ be the dimensions spanned by the bad projections in the two single-bit groups, respectively. These spaces in $W$ are supported on different first bits, so $d_0+d_1\le t$. By induction on the remaining sites, the single-bit groups together contribute at most $(w-1)(d_0+d_1)$ to the dimension of the good span. The good parity on the remaining sites is chosen according to the fixed bit.

Let $\pi_b$ take the first-bit-$b$ slice. A member of the third group has the form $(\alpha|0\rangle+\beta|1\rangle)\otimes v$ with $\alpha\beta\ne0$. Its good 0-slice is $\alpha/\beta$ times its bad 1-slice, and its good 1-slice is $\beta/\alpha$ times its bad 0-slice, since switching the first bit reverses parity. Its good projection therefore belongs to the direct sum of $\pi_1 W$ in slice 0 and $\pi_0 W$ in slice 1. Their dimensions are at most $t-d_0$ and $t-d_1$ by the kernel bounds on the slice maps. The total is at most
$$
 (w-1)(d_0+d_1)+2t-d_0-d_1
 =2t+(w-2)(d_0+d_1)\le wt .
$$
This proves (3), including the case of an empty group.

## Five conflicting tests for 586

The following words have sites in order from 0 to 8. $X$ flips a bit, $Z$ multiplies by $(-1)^b$ and $Y=iXZ$. Each word $D$ is identity on the four-bit set $A$, has weight four, and has $D F_G=\epsilon F_G$. The flattening with rows $A$ has rank 16.

| $A$ | $\epsilon$ | $D$ |
|---|---:|---|
| 1256 | $-1$ | `IIIYZIIXY` |
| 0167 | $+1$ | `IIIZZXIIZ` |
| 1346 | $-1$ | `IIZIIYIYX` |
| 0168 | $+1$ | `IIZXIZIZI` |
| 1246 | $+1$ | `IIIXIXIXX` |

These finite premises can be checked by the cross adjacency test and direct substitution. More explicitly, put $u_i=1$ at letters $X,Y$ and $z_i=1$ at $Z,Y$, zero elsewhere. The eigenvalue test is $z=\Gamma u$ over $\mathbb F_2$, with $\Gamma$ the adjacency matrix, and $\epsilon=i^{\#Y}(-1)^{q_G(u)}$. This follows by comparing the coefficient sent from $x$ to $x+u$ with $F_G(x+u)$. The independent `check_lower.py` tests every coefficient directly and all row inner products. It also checks that every two words have different nonidentity letters at some common site.

For one test, regard the rows as vectors on the five remaining sites $B$. They lie in the $\epsilon$-eigenspace of $D|_B$, which has dimension 16 since one can diagonalize the four nonidentity factors separately and take half the parity strings, with the fifth site free. The rank check makes the row span this whole eigenspace $K$.

Take any decomposition of length $r$ with no zero products. Its $B$-side products span a space $L$ containing $K$ and of dimension at most $r$. In the just-described local eigenbases let $E$ project onto $K$ and $O$ onto the opposite parity. Then $\dim O L=\dim L-16\le r-16$. Apply (3) with $w=4$ only to the products **outside** $K$, taking the fifth site as $H$. Their projections into $K$ span at most $4(r-16)$ dimensions. Since $EL=K$, at least $16-4(r-16)$ term indices must have their $B$-side product in $K$.

Each such product has to use an eigenvector of the indicated Pauli matrix at every active site. Indeed, a factor supported on both eigenvectors would put both parities in the Cartesian support of the product. Distinct Pauli axes have no common eigenvector, as the matrices anticommute and have nonzero eigenvalues. The common-site conflicts therefore make these five sets of term indices pairwise disjoint. Summing yields
$$
 r\ \ge\ 5\big(16-4(r-16)\big),\qquad 21r\ge400 .
$$
Integrality gives $r\ge20$. The argument places no orthogonality, reality or stabilizer restriction on a competing decomposition. This finishes the theorem.

## Additional catalogue calculation

**Finite result.** For every row of [bounds.csv](certificates/bounds.csv), the complex tensor rank lies inclusively between `cut_lower` and `certified_upper`. The row for 586 has the stronger lower bound above. Each upper endpoint is strictly smaller than the corresponding original catalogue upper endpoint. The 407 rows marked `exact_by_cut=1` have equality of the two bounds. The assertion concerns these named rows and carries no completeness claim about attainable improvements.

Here is the proof by certificates. `instances.txt` uses global class IDs, qubit counts, the original Schmidt-measure field and pairs of edge endpoints sorted for convenience. Each line of [batch.txt](certificates/batch.txt) consists of the class ID, a cut $A$ as a string of vertices, a nonzero Gaussian integer scale $a,b$ meaning $a+ib$, and the list of weighted products $c,d,w$. The last token form means coefficient $c+id$ on the product specified by $w$. Site 0 is leftmost, with the following unnormalized columns.

| Symbol | Column |
|---|---|
| `0` | $(1,0)$ |
| `1` | $(0,1)$ |
| `+` | $(1,1)$ |
| `-` | $(1,-1)$ |
| `i` | $(1,i)$ |
| `j` | $(1,-i)$ |

For each row `verify_batch.py` expands every product starting with its coefficient at the empty string. Appending a symbol extends each entry by the two multiples given in its column, discarding only zeros. By induction on the prefix length, the accumulated vector is exactly the tensor product in lexicographic order. Adding all terms gives the scale times $F_G$, as tested at every bit string by directly counting edges with both endpoints set. Division by the scale proves the upper bound. All arithmetic for this comparison is on integer pairs. For the lower bound the checker visits every nonempty subset of $A$ and requires some vertex outside $A$ with an odd number of neighbors in it. This is precisely the injectivity test for $M^\top$ used above. It checks $2^{|A|}$ against the lower bound, compares the number of products with the old upper bound, verifies the index file, and checks coverage and totals. No numerical tolerances or search exclusions enter the proof.

### How the witnesses were found

The following identities explain the search. The direct verification above works independently of them.

* A change of local bases preserves products. For a local complementation at vertex $v$ (toggle all edges among its neighbors), one may apply $I-iX$ there and $\mathrm{diag}(1,-i)$ on its neighbors. If $m$ neighboring bits are set, the multiplier is $(1-i(-1)^m)(-i)^m=(1-i)(-1)^{\binom m2}$, by the four residues modulo 4. This is exactly the desired graph change up to scale. The same rule takes the new graph back, again up to scale. This allows (1) to be tried on several graphs.
* In a product Pauli eigenbasis, one may subtract twice the terms satisfying two odd parity tests from a tensor, leaving a sign change of those entries. Save the subtracted terms with coefficient two and try a new basis on the remainder. Repeating and then adding the remainder is exact by telescoping. `deeper.cpp` explores such paths. Its hash-based pruning could miss solutions.
* The most useful exact matches came from **two product bases**. Let $F$ be a vector, let $A,B$ be commuting Hermitian Pauli products diagonal in one product basis and let $C,D$ be commuting Hermitian Pauli products diagonal in another. Signs are allowed. Suppose $CF=-AF$, $DF=-BF$, and $CB=-BC$. Then $CDF=-CBF=BCF=-BAF$. Expanding gives
$$
 F=2\left(\frac{(I+A)(I+B)}4+\frac{(I+C)(I+D)}4\right)F .
$$
Each projection keeps just the coefficients with both eigenvalues $+1$ in its own basis. The certificate records the surviving products with their weights. Thus two individually longer expansions can produce a short sum.

For clarity, the search for this last identity can be phrased entirely in binary linear algebra. A Pauli product $i^{|x\wedge z|}X^x Z^z$ applied to $F_G$ gives $(-i)^{|x\wedge z|}(-1)^{q_G(x)} Z^{z+\Gamma x}F_G$ by substitution, where $|x\wedge z|$ counts overlap sites. Call $z+\Gamma x$ its syndrome. In each product basis use the single-site axes as generators. Match two syndromes $s,t$ attainable in both bases. Write $x_s,x_t$ for flip masks in the first basis, $x'_s,x'_t$ in the second and $d_u=x_u+x'_u$. The search tests
$$
 s\cdot d_s=t\cdot d_t=0,\qquad s\cdot d_t=t\cdot d_s=1
 \quad\text{over }\mathbb F_2.
$$
Indeed $x\cdot z=x\cdot(z+\Gamma x)$ because the adjacency form is alternating. Thus the first tests make the phases of corresponding operators equal up to a sign, so the second pair can be signed to give $CF=-AF$ and $DF=-BF$. The commutation exponent between masks $(x,z),(y,u)$ is $x\cdot u+y\cdot z$, obtained from $ZX=-XZ$. For $C,B$ it differs from the one for $A,B$ by $d_s\cdot t=1$, since $\Gamma$ is symmetric. This proves the anticommutation used above. The search need only find successful pairs. It need not classify all possible decompositions.
