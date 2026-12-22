# Projecting the signed breakpoint inventory in fixed-parameter time

**Result.** One algorithm computes the entire table in \(f(k)(n+1)^{10}\) bit operations. A [quantitative version](parameter.md) achieves \(f(k)=2^{O(k^2\log(2k))}\).

For the shortest proof of fixed-parameter tractability read §§1–2, then §6 and §§4–5, using the scalar recurrence throughout. Section 3 gives the system method. The program uses smaller systems, and the quantitative version uses the enlarged systems in [parameter.md](parameter.md). All three arguments use the same projection (3).

## 1. Input and inherited identities

There are \(n\ge 1\) labeled genes with two distinct ends each. Let \(I\) be the matching within genes and \(B\) the fixed adjacency matching with \(c(I,B)=1\), where \(c\) counts alternating cycles retaining common edges twice. Count each adjacency matching \(G\) once, allowing singleton circles. Its chromosome number is \(h=c(I,G)\). A move rematches at most \(k\ge2\) adjacency edges simultaneously. Intermediate chromosome numbers are unrestricted. The output consists of every \(H_k^h(n,d)\), the number at minimum distance \(d\) from \(B\), including zeros for \(1\le h\le n,\ 0\le d<n\).

We use two results of the supplied [base proof](base/proof.md). The inventory is due to [Alexeev, Pologova and Alekseyev](https://arxiv.org/abs/1503.05285), and the distance formula is the multi-break duality of [Alekseyev and Pevzner](https://doi.org/10.1016/j.tcs.2008.01.013). The base proves both in the required conventions, including the following representation in just three auxiliary variables.

* Let \(q=k-1\) and let \(b_r\) count cycles of \(B\cup G\) whose number of black (\(B\)) edges is congruent to \(r\pmod q\). Let \(s(b)\) be the maximum number of disjoint nonempty groups of these occurrences with sum congruent to 1, allowing leftovers. By [base §4](base/proof.md#4-from-residues-to-the-minimum-number-of-moves),
  \[
  d=\left\lceil (n-s(b))/q\right\rceil.\qquad\text{(1)}
  \]
  The proof bounds the gain in \(s\) in a move by \(q\), pooling the affected groups if \(q+1\) meet the new cycles. Sorting each optimal group separately and then the leftovers attains the bound.
* Write \(X=(x,y,w)\), \(R_j=x^j+y^j-2w^j\), and
  \[
  L_r=\sum_{1\le j\le n,\ j\equiv r\bmod q}R_j/(2j).
  \]
  Write \([\ ]_n\) for the degree-\(n\) part in \(X\). By [base (7)](base/proof.md#3-summing-types-without-listing-them), for commuting indeterminates \(p_r\),
  \[
  \sum_G u^{c(I,G)}p^{b(G)}
    =\frac{\lambda_n}{(n-1)!}\left[\exp\Big(\sum_r p_r L_r\Big)\right]_n.\qquad\text{(2)}
  \]
  Here \(\lambda_n(X^e)=W_n(e)\) is the integer polynomial in \(u\) of base (9). That recurrence starts with \(0,0,-u\) on \(x,y,w\). For clarity, with \(\rho=(1,1,-2)\) and unit vectors \(E_i\), it uses
  \[
  \begin{aligned}
  W_m(e)={}&\sum_{i:e_i>0}
   \big((2/\rho_i)e_i(e_i-1)+(\rho_i+u)e_i\big)W_{m-1}(e-E_i)\\
   &+2\sum_{i<j}(\rho_j e_i-\rho_i e_j)
       \sum_{a=0}^{e_i-1} W_{m-1}(e-(a+1)E_i+aE_j).
  \end{aligned}
  \]
  It follows from contracting a matching edge, weighting a closed chromosome by \(u\), and double counting with a single reference circle (base §§1–2). In particular it retains all chromosome counts. The sum of absolute coefficients of the multipliers with repetitions at size \(m\) is at most \(32m^2\), so each polynomial has norm at most \(32^{m-1}(m!)^2\).

Apply the **linear** map \(p^b\mapsto z^{s(b)}\) to (2). The polynomial needed before applying \(\lambda_n/(n-1)!\) is
\[
 \left[\sum_{m=0}^n\frac{P_m(L,z)}{m!}\right]_n,\qquad
 P_m(A,z)=\sum_{|b|=m}\binom{m}{b} z^{s(b)} A^b.\qquad\text{(3)}
\]
Here and below \(|b|\) denotes the coordinate sum and \(A\) consists of independent indeterminates. All \(L_r\) have zero constant term, so the cutoffs are exact. The map need not preserve multiplication. In particular a sum over packing witnesses would generally give a wrong answer.

## 2. Compiling optimal packings

For \(q=1\) use singleton groups. Otherwise an inclusion-minimal good group has size at most \(q-1\). Its partial sums in any order, including the empty sum, are distinct modulo \(q\), since a repetition permits deleting a nonempty zero-sum block and the whole sum is nonzero. Shortening disjoint groups independently proves sufficiency. Enumerate these finitely many group vectors, each worth one point, and also provide every unit vector as a discard, worth zero. More generally the construction below works for any finite such list of nonzero nonnegative columns with scores zero or one and all unit discards.

Let \(V\) be the matrix of columns and \(p\) their row of scores (no mark variables are needed now). A packing with discards is a vector \(a\ge0\) of integer multiplicities. Its inventory is \(Va\), its score \(pa\). Within each fiber prefer the greater score, then the lexicographically smaller vector in a fixed order. Comparisons are invariant under common addition. Each fiber is nonempty and finite, since every column consumes at least one occurrence.

This is the standard toric-ideal approach to integer optimization. In variables \(X_i\) for column multiplicities, the toric ideal of \(V\) consists of relations \(X^a-X^{a'}\) with \(Va=Va'\). Ordering by \((|Va|,-pa,a)\) lexicographically gives a monomial order since all columns have positive size, and it induces the stated preference within each fiber. The finite completion below is Buchberger's algorithm for these binomials, and its normal form selects the fiber optimum as in Conti and Traverso's integer-programming method. Alekseyev and Pevzner already apply Gröbner-basis normal forms to the packing score for one genome pair. [Buchberger, 1965 thesis, §§4.2 and 6, English translation 2006](https://www.sciencedirect.com/science/article/pii/S0747717105001483) · [Conti and Traverso, “Term Orderings” and “The Problem, and Its Translation”](https://page-one.springer.com/pdf/preview/10.1007/3-540-54522-0_102) · [Sturmfels, Theorem 5.5](https://math.berkeley.edu/~bernd/GBCP.pdf) · [Alekseyev and Pevzner, §3.3, Theorem 10](https://doi.org/10.1016/j.tcs.2008.01.013)

**Finite completion.** A rule \(l\to r\) replaces \(l+c\) by \(r+c\) for any nonnegative vector \(c\). Initially equate each group with its vector of unit discards, orienting toward the preferred side. Reductions terminate because they strictly improve in a finite fiber. For each pair of rules take the coordinatewise maximum of their left sides. Reduce it once in each indicated way and then by any fixed strategy to irreducibles. If they differ, add a rule between the two irreducibles, oriented by preference, and restart the pair checks. Stop upon a full pass without an addition.

Since the new left side is irreducible under the old rules, no old left side is coordinatewise \(\le\) the new one. This forces termination. Indeed any infinite sequence in \(\mathbb N^D\) has an infinite coordinatewise nondecreasing subsequence by successively taking one in each coordinate, using an infinitely repeated value or a strictly increasing subsequence. At termination any two one-step choices join, by translating the checked peak by the common excess. Induct on the number of strictly preferred elements in a fiber to see that all reductions from each element end at the same irreducible. For two choices the smaller induction instances on both successors give the terminal value of their common descendant. Undirected initial rules connect every element to the all-discard vector, so each fiber has exactly one irreducible. Its score is optimal.

**Disjoint boxes.** The boxes give a Stanley decomposition of the standard monomials of the toric initial ideal. [O’Shea and Thomas, Definition 3.1](https://sites.math.washington.edu/~thomas/papers/ot.pdf#page=5)

Irreducibles are the complement of the union of the orthants starting at left sides. In each coordinate take singletons below the largest left-side entry (default zero) and the ray from that threshold. Each product box is wholly kept or wholly removed. A recursive split can discard covered boxes earlier. In a kept box the inventory and score have the form
\[
 b=b^0+G l,\qquad s=s^0+\sigma l,\qquad l\in\mathbb N^d,\qquad\text{(4)}
\]
where the free columns constitute \(G\) and \(\sigma\) lists their scores. Distinct parameters, even across boxes, have distinct inventories by uniqueness. In particular \(G\) has independent columns over \(\mathbb Q\), since a nonzero integral kernel vector would identify its positive and negative parts. Summing
\[
 A^{b^0}z^{s^0}\prod_{i=1}^d(1-A^{G_i}z^{\sigma_i})^{-1}
\]
over boxes gives the ordinary rational graph series, with each vector counted once. Here \(G_i\) denotes a column. This supplies a direct alternative to general Presburger elimination.

## 3. A finite recurrence for each box

This section gives a constructive polynomial **system** recurrence. Section 6 also gives a short scalar construction. Either suffices.

Fix (4) and abbreviate \(v(l)=b^0+Gl\), \(s(l)=s^0+\sigma l\). For a polynomial \(p\) in \(l\) define
\[
 U_m[p]=\sum_{l\ge0,\ |v(l)|=m}
   p(l)\binom{m}{v(l)} A^{v(l)}z^{s(l)}.
\]
Negative indices give zero. We need \(U_m[1]\) from every box. If \(d=0\) this is a single term. We show how to supply any requested finite degree of moments in \(l\) for all \(m\). Requests depend only on the box and its ancestors.

### Equations

For any nonzero integer shift \(c\in\mathbb Z^d\) orient its sign so that, writing
\(Gc=a-b\) as disjoint positive and negative parts, \(D=|a|-|b|\ge0\).
If tied take the first nonzero coordinate of \(Gc\) positive. Set
\(e=\sigma c=e_+-e_-\) in positive and negative parts. Use falling factorials
\(v^{\underline a}=\prod_i\prod_{j=0}^{a_i-1}(v_i-j)\).
Let \(U_m^{<c}\) mean restriction to \(l\not\ge c\), i.e. some coordinate \(l_i<c_i\). Then
\[
\begin{aligned}
 z^{e_-}A^b (U_m-U_m^{<c})[p(l)v(l)^{\underline a}]
  ={}&m^{\underline D} z^{e_+}A^a
 (U_{m-D}-U_{m-D}^{<-c})[p(l+c)v(l)^{\underline b}].\qquad\text{(5)}
\end{aligned}
\]
Equation (5) is a contiguity relation for an \(A\)-hypergeometric sum, with the face terms accounting for the restricted summation domains. Takayama, §4.6.1 (N. Takayama's notes on A-hypergeometric functions, 18 December 2016 version, on the author's page at Kobe University)

Indeed replace \(l\) on the left by \(l'+c\), bijecting the two allowed domains. Then \(v(l)-a=v(l')-b\). If this has a negative entry both falling factors give zero. Otherwise cancellation of factorials proves equality termwise, including the shift in score. For \(m<D\) the left vanishes as well.

Each excluded domain is a disjoint finite union of lower-dimensional boxes. Specify the first violating coordinate, fix its value in \([0,c_i)\), and shift earlier coordinates by their required nonnegative lower bounds. Use \(-c\) for the other restriction. Substitute these affine expressions into both the data (4) and the moment polynomial. Thus the restricted terms can all be computed first by induction on dimension, with no loss of the original score. The other equations are
\[
 (m-|b^0|)U_m[p]=\sum_i |G_i| U_m[l_i p].\qquad\text{(6)}
\]

### A full-rank leading system

For every subset \(S\) of inventory coordinates supporting some nonzero vector of the column space of \(G\), find one such vector \(Gc\) by rational linear algebra, clear denominators and orient as above. We may use just the inclusion-minimal such subsets, since every qualifying subset contains one. For this finite list write \(Y=Gl\) as linear forms. Consider
\[
 F_c(l)=Y^a.
\]
They have no common nonzero rational zero. For \(l\ne0\), take \(S\) the support of \(Gl\ne0\). One chosen \(Gc\) has support inside \(S\), so the corresponding product does not vanish.

Here is an elementary finite degree bound. Choose one linear factor from each \(F_c\), with repetitions distinguished. In every such choice the selected forms span the dual space, else their rational common kernel contradicts the preceding paragraph. Let \(J\) be the number of choices. Every product of \(J\) variables lies in the ideal generated by the \(F_c\). Assign one variable to each choice and expand it as a linear combination of that choice's forms. In each resulting product all labeled factors of at least one \(F_c\) have appeared. Otherwise choosing a missing factor from each gives a choice whose assigned variable contributed one of those very factors. Hence for every \(M\ge J\) the multiples \(l^\alpha F_c\) of degree \(M\) span the homogeneous degree-\(M\) space.

Take (5) for \(p=l^\alpha\) with \(|\alpha|=M-|a|\), skipping negative degrees. Move current unrestricted moments to the left. At degree \(M\) their rows are the coefficients in \(l\) of
\[
 l^\alpha\left(z^{e_-}A^b Y^a-
   \mathbf1_{D=0} z^{e_+}A^a Y^b\right).\qquad\text{(7)}
\]
These rows have full column rank at some positive integer \(A=A^*\), \(z=1\). To see it, specialize \(A_i=\epsilon^{w_i}\) with positive integer weights decreasing so rapidly that \(w\cdot(a-b)>0\) for every tied row. Lexicographic orientation and finiteness allow this, choosing from last to first. Divide each row by \(A^b\) and set \(\epsilon=0\). The limiting rows span by the preceding argument. A full minor is thus a nonzero polynomial before specialization at zero, so some positive integer \(\epsilon\) works. A single point works for finitely many systems by avoiding the roots of the product. One may search for a smaller \(M\) by checking ranks directly, as long as it covers the requested degrees. Termination is guaranteed, for example by trying \(M\) and positive integer points in increasing boxes. Equivalently one may first select independent limiting rows by rational elimination, construct all descendants, and then find a common point making these selected minors nonzero.

Use a full square selection from (7) and also (6) for every monomial of degree below \(M\). The unknowns are all monomial moments through \(M\). At the selected point the determinant of the current matrix \(B_m\) is polynomial in \(m\) with leading coefficient up to sign the selected minor. Indeed the only occurrences of \(m\) on the left are on the lower-degree diagonal in (6). In (5) positive \(D\) sends the second term to an earlier index, while for \(D=0\) the scalar is one. Consequently the determinant at the point has finitely many exceptional nonnegative integer indices. These are bounded effectively, e.g. by \(1+\sum_{i<r}|a_i/a_r|\) for the determinant \(\sum_{i=0}^r a_i m^i\), by dominance of the leading term beyond that bound.

At such indices simply enumerate the defining sum, since \(|l|\le m\). This includes all needed initial data and applies also to recursively requested moments. One may instead test the numeric matrix at each index and enumerate only on singularity. The bound ensures that this branch has a cost depending only on the parameter before substitution. There are finitely many descendants, because dimension drops and each node makes finitely many requests. This proves effective construction using only \(k\) and exact arithmetic. The recurrence after compilation uses children at the same or earlier index and the current box only at strictly earlier indices on the right.

## 4. Substitution without a genericity assumption on the genome polynomials

Use two further indeterminates \(T,Z\), substituting
\[
 A=A^*+T L,\qquad z=1+Z.\qquad\text{(8)}
\]
Since each moment is homogeneous of degree \(m\) in \(A\), its coefficient of \(T^m\) is exactly its value at \((L,1+Z)\). Use only degrees at most \(n\) in each of \(T,Z\) and total degree at most \(n\) in \(X\). This is a quotient by a monomial ideal. All the operations on the polynomial recurrence respect the quotient. In particular no differentiation takes place after (8).

At a regular index solve in increasing lexicographic order of the exponents of \((T,Z)\). The constant matrix in these variables is \(B_m(A^*,1)\), independent of \(X\) and invertible. Every other term in the matrix contributes from a strictly earlier pair, because each nonconstant choice in (8) increases one of the two exponents. Thus the same numeric matrix solves each layer coefficientwise in \(X\). At exceptional indices simply substitute into the enumerated polynomial. This recovers the true truncated polynomials by uniqueness, even if direct substitution at \(L\) would have made the matrix singular identically.

Store the coefficient at auxiliary degree \(j\) multiplied by \(S_j=2^j j!\). Multiplication by one term \(R_i/(2i)\) from degree \(j\) then uses the integer
\[
 \frac{S_{j+i}}{2i S_j}=2^{i-1}\binom{j+i}{i}(i-1)!\qquad\text{(9)}
\]
times the three signed shifts. All stored moments after substitution are integral in this representation by their multinomial definitions, since every multiplication by an \(A_r\) uses only (9) and integer constants. Use the adjugate of the numeric matrix and divide by its nonzero determinant. Every resulting division is exact by the uniqueness just proved. In particular previous denominators never have to be accumulated.

Sum the \(T^m\) layers in degree \(n\) over boxes and \(0\le m\le n\) with multipliers \(n!/m!\). Undo the shift by expanding \(Z^j=(z-1)^j\). This gives (3) scaled by \(S_n n!\). Apply the displayed \(W_n\) table to coefficients in \(X\) and divide by
\[
 S_n n!(n-1)!.\qquad\text{(10)}
\]
For each \(u^h z^s\) this is an exact nonnegative integer by (2) and (3). Add to the cell given by (1). There is no assumption \(k\le n\). If desired for \(k\ge n\) put the reference alone at distance zero and all other matchings at distance one, using \(\prod_{i=0}^{n-1}(u+2i)\) for the chromosome marginal. Inserting each new gene either as a separate circle or in an existing adjacency in either direction proves that product. Omit distance one for \(n=1\).

## 5. Uniform bit complexity

**Theorem.** There is a single algorithm using at most \(f(k)(n+1)^{10}\) bit operations to produce the whole table, with \(f\) computable. This includes preprocessing. Its size can make the method of [the base](base/README.md) preferable at moderate sizes.

Write \(N=n+1\). In the estimates \(O_k\) absorbs only computable parameter factors. For example run the terminating compiler, count its steps, and retain the list of systems, dimensions, coefficients, shifts, point coordinates, root bounds and enumerated exceptional data. All ensuing constants can be bounded by finite sums, products and powers of these data and absolute constants. This is a total computation on \(k\) alone. The bounded search for the point can also be replaced by a finite grid beyond the degree of the product of the minors. Reading the binary input is covered.

**Magnitudes.** Use the sum of absolute coefficients. The norm of each \(A_r\) after (8) is at most \(|A_r^*|+2n\), and that of \(1+Z\) is two. There are at most \(N^d\) indices in a box sum, the monomial weights have size at most \(N^M\), multinomials are at most \(q^m\), and \(0\le s(l)\le m\). Thus all stored answers to moment problems have
\(O_k(N\log N)\) bits per coefficient, even after multiplication by \(S_n\). The factors \(N^d,N^M\) here bound magnitudes only. They are never loop counts at unbounded indices. All equation coefficients outside the unknowns are fixed polynomials in \(m,A,z\), with fixed shifts and moment expansions. Applying one term to a true moment costs only a further fixed number of factors of size \(O_k(N^{O_k(1)})\) in unscaled norm, then at most \(S_n\) for scaling. This also bounds the individual partial products and sums when factors are applied successively, using absolute values throughout. For the numeric solve determinants and minors have \(O_k(\log N)\) bits by the permutation expansion. Induction over layers therefore gives the same \(O_k(N\log N)\) bound throughout each solve, including before exact division. The last operations use factorials, binomials, the bound on \(W_n\) in §1 and sums over polynomially many terms, all within the same bit bound. Computing (9) by factorials is safe as well.

**Work.** There are \(O_k(N^3)\) layers indexed by \((m,[T],[Z])\), where brackets here mean exponents. Each has \(O(N^3)\) auxiliary slots per polynomial. Factor a monomial multiplier into individual \(A_r\)'s and \(z\)'s. Store intermediate products along such chains. Each factor has a constant part and one part involving a single earlier layer, by (8). For chains on a current unknown one may first propagate its constant scalar multiplier and the known contribution from earlier layers, then store all chain values after solving the layer. Right-hand chains on children or lagged moments can be formed directly. A factor costs at most \(O(N^4)\) integer operations per layer, by looping through the at most \(n\) shifts in (9). There are \(O_k(1)\) factors and numeric matrix operations per slot apart from these shifts. Exceptional sums have fixed lengths and the same bound. Thus \(O_k(N^7)\) arithmetic operations suffice. Computing the \(W\)'s by direct geometric sums takes \(O(N^5)\) operations. The final sums, binomial shift and chromosome multiplication each fit this bound too. With schoolbook arithmetic and long division the main bit bound is \(O_k(N^9\log^2 N)\), which implies the theorem. Binary output or conversion by repeated division fits this bound.

**Sequential access.** For precision, the bound can be met on a fixed number of multitapes as well. Process indices \(m\) in order and children before parents within each index. Retain the current and a parameter-bounded number of preceding indices, hence \(O_k(N^5)\) slots, including chain products. For each layer even scanning that storage a parameter-bounded number of times to collect and return the required layers costs only \(O_k(N^8)\) slot visits overall. Within a layer use dense cubes in lexicographic order with unused slots zero. Each single-axis shift is addition at a fixed linear index offset with range tests, doable by sequential scans and rewinds on separate source and destination tapes in \(O(N^3)\) slot visits. Matrix operations take parallel streams of a parameter-bounded number of arrays, which may be zipped by repeated scans, using a fixed number of scratch tapes. Use fixed-width signed slots from the magnitude bounds, with counters and copying in linear slot cost. No multiplication or division is needed just to collect the layers. Thus these scans add \(O_k(N^9\log N)\) bit time. The direct \(W\) computation can use one scan of the preceding degree (at most \(O(N^3)\) slots) per scalar summand, again at most \(O(N^8)\) slot visits. Accumulate the degree-\(n\) output from the \(T^m\) layers as they become available. Its \(O(N^3)\) slots and the final \(W_n\) layer allow the same scan bound for the remaining operations. This proves the claim without an indexed-memory assumption.

## 6. A shorter scalar recurrence via rational functions

Here is a second way to pass directly from §2 to §4. It applies whenever the graph series is effectively rational with denominator invertible at zero in its inventory variables, one score per vector and \(0\le s(b)\le |b|\). It avoids all requests for faces and moments. The idea is to take the multinomial transform **before** dividing by the total factorial. We give the elimination argument to make effectiveness and nonvanishing explicit.

Rationality also follows from Woods's theorem on Presburger sets. For fixed \(k\), feasibility uses nonnegative integer multiplicities of the finitely many group and discard columns. The graph of the optimal score asks for a feasible multiplicity vector with that score and excludes any feasible vector with larger score. This is a Presburger formula for the graph, which has one point per inventory. The boxes in §2 supply its rational series directly. [Woods, Theorem 1.5, implication 1 to 3](https://arxiv.org/pdf/1211.0020#page=2)

The dimension count and elimination below use the argument of Lipshitz for diagonals of D-finite series, here applied directly to a rational function and coefficient extraction. [Lipshitz, Lemma 3 and the diagonal theorem](https://www.sciencedirect.com/science/article/pii/0021869388901664) · [Chyzak, §2.2, on Lipshitz's dimension count](https://mathexp.eu/chyzak/Publications/Chyzak-2014-ACT.pdf#page=15)

Let \(K=\mathbb Q(A,z)\), \(V=(V_1,\ldots,V_q)\) be fresh variables (reindex the residues), and \(R(V,z)=\sum_b V^b z^{s(b)}\). Use the rational function
\[
 F=\frac{R(V,z)}{V_1\cdots V_q}\frac{1}{1-t\sum_i A_i/V_i}.
\]
Expand first in \(t\), with each coefficient a power series in \(V\) times a Laurent monomial. All rational identities used below hold in this expansion, since after clearing the monomial factors the denominators used in forming \(F\) and its derivatives have the indicated inverses. The coefficient of \(V^{-\mathbf1}\) is \(P(t)=\sum_{m\ge0} P_m(A,z)t^m\) by the multinomial theorem.

Write \(F=B/C\) using the displayed denominator factors after clearing monomials, over \(K\) in \(t,V\). Set
\[
 D=\deg B+(q+1)\deg C+3,\qquad L=D^{q+1}+1.
\]
Consider all \(L^{q+2}\) functions
\[
 t^{L+j-r}\partial_t^j\partial_V^\beta F,\qquad
 0\le j,r,\beta_i<L.
\]
There are no negative powers in the prefactor. Use common denominator \(C^{1+(q+1)(L-1)}\). Each derivative of \(U/C^s\) gives numerator \(C\partial U-sU\partial C\) with denominator \(C^{s+1}\). Each derivative or multiplication to pad the denominator thus increases the numerator degree by at most \(\deg C\). Consequently every numerator has degree at most
\(\deg B+(q+1)(L-1)\deg C+2L-1 < DL\).
A box with each exponent below \(DL\) has \((DL)^{q+1}<L^{q+2}\) slots. Solve the resulting homogeneous system over \(K\) for a nontrivial relation with coefficients \(c_{\beta r j}\), clearing their denominators to integer polynomials in \(A,z\).

Choose an occurring \(\alpha=\beta\) of least total order with some nonzero coefficient. Extract \(V^{-\mathbf 1-\alpha}\) in the relation. For every other occurring \(\beta\) some \(\beta_i>\alpha_i\), so the pre-derivative exponent there would have been \(\beta_i-1-\alpha_i\) in \([0,\beta_i)\), killed by differentiation. For \(\beta=\alpha\) the multiplier is \((-1)^{|\alpha|}\prod_i\alpha_i!\), a nonzero constant. Divide by this and take the coefficient of \(t^{l+L}\) for each \(l\ge0\). The input exponent is \(l+r\), giving
\[
 \sum_{r=0}^{L-1} p_r(l+r)P_{l+r}=0,\qquad
 p_r(m)=\sum_{j=0}^{L-1} c_{\alpha r j} m^{\underline j}.\qquad\text{(11)}
\]
If \(l+r<j\) the falling factorial is zero as required. For the largest \(r\) with some \(c_{\alpha r j}\ne0\), \(p_r\ne0\) since the falling factorials have distinct degrees. Choose positive integer values \((A^*,z^*)\) making its leading-in-\(m\) coefficient nonzero, for instance on a grid with more points per coordinate than its degree (induct by univariate root counting). Start (11) at \(m=l+r\ge r\) beyond the index roots at that point, using \(1+\sum_{i<d}|a_i/a_d|\) as the root bound for the specialized polynomial \(\sum_{i=0}^d a_i m^i\), by dominance of its leading term. Compute the finitely many initials directly from (3), using §2 or exhaustive search for the scores.

Use §4 with \(z=z^*+Z\) and inverse shift \(Z=z-z^*\). The scalar recurrence has exactly the fixed polynomial multipliers needed there and the same bit analysis, bounding \(P_m\) directly by its multinomial expansion. This proves the theorem again. In particular no assertion about D-finiteness under substitution of logarithmic series is involved. Both methods eliminate with independent parameters before the finite substitutions.

### Formal scope

[Projection.boxProjection](lean/Projection.lean) proves over any field of characteristic zero that the above finite coefficient representation implies a nontrivial recurrence of form (11). Its input array records all coefficients of \(F\) at nonnegative \(t\)-exponents and integer \(V\)-exponents. The hypotheses ask for the vectors in the box and linear coefficient readers, with the derivative coefficient formula. They are realized here by the padded numerators and the linear operations of dividing by the common denominator and reading \(t^{l+L}V^{-\mathbf 1-\alpha}\). The pre-derivative exponents are \(l+r\) and \(\beta-\mathbf 1-\alpha\), so formal monomial differentiation gives precisely the multiplier in `readTerm`. Lean handles the dimension inequality, linear dependence, isolation of the minimum-order terms, nonvanishing and the recurrence for every \(l\). The rational series realization, computation of the relation, integer arithmetic, complexity and genome application are paper arguments.

[IntegerLift](lean/Lift.lean) proves the exact scale identities used for (9) and additive convolution. Its theorem recover checks that each numerator is in the image of multiplication by the determinant and successive divisions recover the true solution, given the additive layer equations, the adjugate identity and division correct on that image. To apply it, take \(V\) to be integer coefficient arrays, group terms by total \(T,Z\) degree and take the operator at \(i\) to be the matrix terms increasing that degree by \(i\). The constant matrix acts separately on each coefficient and its adjugate supplies the stated identity. See [the Lean notes](lean/README.md).

The separate [base formalization](base/lean/README.md) concerns the inherited kernel.

## 7. Implementation and checks

The executable uses the smaller systems from §3. The explicit bound in [parameter.md](parameter.md) uses enlarged systems and a different preprocessing construction. The scalar construction in §6 gives an independent derivation of the recurrence and shares §§1–2 and §§4–5 with the system route.

* For \(q>1\) all residue-one occurrences can be taken singly and zeros can be discarded. Indeed a group containing a one can be shrunk to that singleton and deleting zeros preserves goodness. Thus only residues \(2,\ldots,q-1\) require the box algorithm. For \(q=1\) every occurrence scores. For \(q=3\) only \(2+2\) is minimal on the remaining residues, so the residual score is \(\lfloor b_2/2\rfloor\). For \(q=4\) the minimal groups are \(2+3\) and \(3+3+3\). Using \(i\) mixed pairs gives \(i+\lfloor(b_3-i)/3\rfloor\), nondecreasing up to \(i=\min(b_2,b_3)\). This gives \(\min(b_2,b_3)+\lfloor\max(0,b_3-b_2)/3\rfloor\). These formulas serve as checks.
* [boxes.py](boxes.py) keeps joins already established when rules are added, since all joining paths persist. Its recursive splitting fixes a singleton or raises a lower bound to the largest active threshold on a coordinate, removing redundant tests. In each branch a previously undecided coordinate is settled. [systems.py](systems.py) uses signed maximal minors from \(d-1\) rows of \(G\) to enumerate minimal supports, also adding the positive column shifts. Indeed if the rows off a minimal support had kernel dimension above one, imposing one further nonzero row on that kernel would still leave a nonzero vector, contradicting minimality. They therefore have rank \(d-1\). The cofactor vector of an independent sublist spans their kernel by determinant expansion. Extra shifts used in (5) can only help the limiting rank search.
* [evaluate.py](evaluate.py) tries zero coordinates in the center as well, checking every required top minor. It orders layers by combined \(T,Z\) degree, since each correction strictly raises that degree. The sparse implementation uses exact rational elimination of the numeric matrix, clearing inverse rows to integers and testing divisibility. This has the same fixed-size arithmetic property as the adjugate. Exponents of \(T\) never exceed the total auxiliary degree, so no explicit cap is needed there. It suffices to run through \(\lfloor n/2\rfloor\) residual occurrences as each actual length is at least two. The residual sum is retained through auxiliary degree \(n\), scaled at degree \(i\) by \(n! S_i\).
* [fpt.py](fpt.py) multiplies by the omitted exponential for additive residues, one auxiliary variable at a time. For multiplier \(\rho=1,1,-2\) its degree-\(j\) coefficient scaled by \(S_j\) follows from differentiating the univariate exponential. Starting at one, take the sum over additive lengths \(1\le i\le j\) of the scaled coefficient at \(j-i\) times
  \(\rho\,2^{i-1}(j-1)!/(j-i)!\) and the appropriate score mark. These are the lengths of residue zero or one, with mark \(z\) for a scoring singleton and 1 otherwise. Convolution from degree \(d\) by this scaled degree-\(j\) coefficient uses \(\binom{d+j}j=S_{d+j}/(S_dS_j)\). The three convolutions use at most \(O(N^6)\) operations on \(O(N\log N)\)-bit integers by the bound for base (8), also immediate by induction summing at most \(j\) terms of norm at most \(2^j(j-1)!\). The result uses exactly (10). The chromosome moments are imported from the base. For \(q\ge6,\ n\le q^2\) a finite prefix instead enumerates residual multisets by increasing residue with minimum weight at most \(n\), dropping the first occurrence or trying all submultisets to accompany it. This evaluates (3) directly for those occurrences. Its entire cost is bounded by a computable function of \(k\) alone. The second shortcut is the \(k\ge n\) case in §4. Neither shortcut is used to justify the unbounded-index recurrence.
* [verify.py](verify.py) compares every cell for the tested pairs against the base program, using the same \(W\) table. It also compares to the supplied stored tables and independently generated BFS files. It checks small boxes for uniqueness and coverage, compares regular moments with their defining multinomial sums at small sizes, and reruns selected cases with the all-ones center and with shortcuts disabled. See the [log](certificates/check.log). The [referee's separate counters](audit-opus/AUDIT.md#independent-computation) avoid the shared chromosome moments. The referee also tested packing scores separately, since rounding a score to a distance can hide a score error. These tests do not certify the program for all inputs. The bound in §5 is for the algorithm with the specified storage and arithmetic, independent of dictionary performance or Python resource limits.

## 8. Scope and pitfalls

The theorem is for the distance projection. A table indexed by all residue vectors has no such output guarantee. A full cycle inventory involves partitions, and the base's explicit residue box retains a parameter-dependent exponent. Counting all optimal packings without the canonical choice would distort coefficients. For example at \(q=4\), one 2 and three 3s admit either a mixed pair or a triple scoring one. A recurrence specialized naively can lose its leading coefficient, and a root bound on a symbolic coefficient alone does not ensure survival after specialization. Equations (8)–(9) resolve both problems of division and coefficient growth. No empirical score or recurrence conjecture is required.
