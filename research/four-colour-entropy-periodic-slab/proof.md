# Proper four-colourings of the periodic three-layer slab

## Theorem

Let \(P_m\) be the path on \(m\) vertices. Write \(Z(m,n)\) for the number of proper colourings with four labelled colours of
\(P_m\square P_n\square C_3\), with \(\square\) denoting the Cartesian product. Then
\[
 W=\lim_{m,n\to\infty} Z(m,n)^{1/(3mn)}
 \quad\text{satisfies}\quad
 \boxed{1.7915007 < W < 1.7936482}.
\]
The same limit holds with either or both paths replaced by cycles, including the iterated limit in [Shrock and Xu, (2.1)](https://arxiv.org/pdf/1001.1958#page=2). Thus the dimensionless entropy per original vertex is strictly between the natural logs of the two displayed rationals.

The lower argument uses two weighted strip widths, 9 and 7. The upper argument wraps **fourteen** diagonal rows in the infinite plane. The three layers remain a triangle in both arguments. In particular no even-period inequality is applied to the thickness.

## 1. From the colouring problem to matrices

A site of the planar grid carries a tile \(t=(t_0,t_1,t_2)\) of distinct elements of \(\{0,1,2,3\}\). These are precisely the colourings of its triangle. Two tiles are compatible, \(t\sim u\), when \(t_i\ne u_i\) for all three positions. This accounts exactly for the three edges between adjacent triangles. There are \(4\cdot3\cdot2=24\) tiles. By inclusion-exclusion the degree is
\(24-3\cdot6+3\cdot2-1=11\).

Free counts are positive, for example by alternating two compatible tiles. Cutting a rectangle only deletes constraints, so the log of the count is subadditive separately in both lengths. More explicitly, for fixed \(a,b\), partition a large rectangle into as many aligned \(a\times b\) rectangles as possible and leftover sites. Each full piece has at most \(Z(a,b)\) choices and each leftover site at most 24. The leftover proportion tends to zero. This bounds the limsup of the log per original vertex by each \(\log Z(a,b)/(3ab)\). The infimum of those quantities bounds the liminf, proving existence and the infimum formula. The same argument works for the iterated free limits. Free rectangles of lengths at least two also extend to the infinite grid by reflecting back and forth on both axes, traversing a path in alternating directions without repeating its turning vertex. Hence counting extendible blocks gives the same entropy.

Write \(T_n\) for the symmetric zero-one transfer on tile paths of length \(n\) in sites. Its rows and columns are ordered compatible paths. An entry is one precisely when corresponding tiles are compatible. Then
\(Z(m,n)=\mathbf1^t T_n^{m-1}\mathbf1\). We use the following elementary matrix facts.

* For any finite nonnegative symmetric matrix \(A\) of positive spectral radius \(\rho\), there is a nonnegative unit eigenvector \(p\) at \(\rho\). Indeed, take the entrywise absolute value of a real unit eigenvector at an eigenvalue of modulus \(\rho\). Its Rayleigh quotient is at least \(\rho\), hence equal by the spectral theorem, which also puts it in the top eigenspace.
* For a strictly positive vector \(v\), \(v^t A^k v\) is bounded above by \(\|v\|^2\rho^k\) and below by \(c^2\rho^k\) for some \(c>0\), since \(v\ge cp\) coordinatewise. This proves the exponential rate even for odd powers or reducible matrices. If \(l v\le Av\le u v\), multiplication by \(p^t\) gives \(l\le\rho\le u\). Also \(v^t Av/(v^t v)\le\rho\).
* For any real matrix \(B\), \(BB^t\) has nonnegative eigenvalues, so \(\rho(BB^t)^j\le\operatorname{tr}((BB^t)^j)\) for every positive integer \(j\).

In particular \(\rho(T_n)\ge W^{3n}\) and
\[
 \lim_{n\to\infty}\frac{\log\rho(T_n)}n=3\log W. \tag{1}
\]
Here and below transfers of tile paths have positive radius as cycling the three layers gives a compatible path.

### Boundary conditions and odd lengths

With either free or cyclic paths as transverse states, let \(T\) be the corresponding unweighted transfer. Cycling the layer coordinates of every tile maps a state \(r\) to \(Sr\), and \(r,Sr,S^2r,r\) is a three-step closed walk. For even \(m\), \(\operatorname{tr} T^m\ge \rho(T)^m\) by symmetry. For odd \(m\ge3\), prepend the specified walk at each starting state to get
\(\operatorname{tr}T^m\ge\operatorname{tr}T^{m-3}\ge\rho(T)^{m-3}\). Together with the upper bound \(\dim(T)\rho(T)^m\), this proves the fixed-width rate with a cyclic long direction.

Put \(d(j)=j\) for even \(j\), \(j-3\) for odd \(j\), using lengths at least three for cycles. With just the second direction cyclic, the count is at least \(\rho(T_m)^{d(n)}\ge W^{3m d(n)}\). Letting \(m\) grow shows that the radius of the cyclic transverse transfer of width \(n\) is at least \(W^{3d(n)}\). Closing the first direction too therefore gives at least \(W^{3d(m)d(n)}\) colourings. The free count bounds all these counts above. Taking roots proves both joint and iterated limit claims. This also addresses the parity issue in passing from a trace to a rate.

## 2. Weighted free strips for the lower bound

Append to each tile its unused colour, making it a permutation acting on positions \(0,1,2,3\). Let \(E\) be the 11 permutations moving each of \(0,1,2\). For compatible tiles define \(e=t^{-1}u\in E\) and use the weights
\[
 w(t,u)=
 \begin{cases}
 5 & e(3)=3,\\
 2 & e^2=1,\\
 1 & \text{otherwise}.
 \end{cases}
\]
In the first case \(e\) is a three-cycle on the first three positions. If \(e(3)\ne3\) it is a derangement, either a double transposition or a four-cycle. Thus the rule is invariant under inversion and under conjugation by permutations of the first three positions. The weights are symmetric and invariant under a simultaneous colour permutation. They were chosen by numerical experimentation. No optimality is required.

For \(j\ge2\) let \(A_j\) be \(T_j\) with each allowed entry \(x,y\) multiplied by \(w(x_0,y_0)w(x_{j-1},y_{j-1})\), and write \(\alpha_j=\rho(A_j)\). On a tile path \(r\) with \(n\) sites let
\(f_n(r)=\prod_{i=0}^{n-2} w(r_i,r_{i+1})\), including the empty product. For \(k\ge1\), count a \((2k+1)\times n\) rectangle with weights on the edges along both outer paths of length \(n\). Reading in the two directions gives
\[
 M_k(n)=\|T_n^k f_n\|^2
 = f_n^t T_n^{2k} f_n
 = \mathbf1^t A_{2k+1}^{\,n-1}\mathbf1 .
\]
All entries of \(f_n\) are positive. Since \(\|T_n\|_2=\rho(T_n)\), \(M_4(n)\le\rho(T_n)^2 M_3(n)\).
Taking logs divided by \(n\) and passing to the limit by (1) gives
\[
                    W^6\ge \alpha_9/\alpha_7.                 \tag{2}
\]
Equivalently the log moments are convex in \(k\) by Cauchy–Schwarz applied to \(T_n^k f_n,T_n^{k+2} f_n\). Their forward differences are bounded by their limiting slope \(2\log\rho(T_n)\). This is the route checked in Lean. The use of weights is only in the trial vector for the ordinary unweighted \(T_n\).

The independent integer checks in §4 give
\[
       \alpha_7\le 1641615.23,\qquad \alpha_9>54271688 .
\]
The exact comparison \(1641615.23\,(1.7915007)^6 <54271688\) proves the claimed strict lower endpoint.

### The original bound before rounding

In [Shrock and Xu, (2.13)–(2.14), §VI](https://arxiv.org/pdf/1001.1958), the single-slice rate is 11 by (6.1), also immediate from the tile degree. Their double-slice rate is \(\rho(T_2)\) by the tube interpretation and §1. In particular their lower bound is exactly
\[
 W_\ell=(\rho(T_2)/11)^{1/3}.
\]
It follows directly from the Rayleigh test of \(\mathbf1\) on \(T_n\), since the numerator counts the two-slice strip and the denominator counts the one-slice strip. This is the tube used in [Salas and Shrock, §3.2](https://arxiv.org/pdf/cond-mat/0102190). Checking \(T_2\) independently gives
\(62.50529247\le\rho(T_2)\le62.50529249\).
Thus \(1.7844650<W_\ell<1.7844651\) by cubing. This comparison does not require a rounding convention for Table I.

## 3. A diagonal cylinder for the upper bound

Use planar coordinates \(u=x+y,\ v=x-y\). The image is the integer sublattice \(u\equiv v\pmod 2\) with edges changing each coordinate by \(+1\) or \(-1\), independently. For \(m,n\ge1\), take
\(0\le u<2m,\ 0\le v<2n\).
This tile of the plane contains \(2mn\) triangles. The translates by \((2m,0),(0,2n)\) in these coordinates partition the sublattice. Write \(H(m,n)\) for its free colouring count. Then
\[
                      W^{6mn}\le H(m,n).
\]
Indeed partition an ordinary large square into complete such pieces and remaining triangles, ignoring edges across pieces. For fixed \(m,n\) every remainder site is within the fixed diameter of one piece of the boundary, so the earlier negligible-remainder argument applies.

Rows of fixed \(u\) have \(n\) tiles each, with no internal edges. The transfer from even row \(a\) to odd row \(b\) is the matrix \(B_n\) on all \(24^n\) words with the conditions
\[
 b_i\sim a_i\ (0\le i<n),\qquad b_i\sim a_{i+1}\ (0\le i<n-1).
\]
The reverse parity step is \(B_n^t\). For \(R_n=B_n B_n^t\) the count is
\(\mathbf1^t R_n^{m-1} B_n\mathbf1\), bounded above by \(\|\mathbf1\|\|B_n\mathbf1\|\rho(R_n)^{m-1}\). Fix \(n\), take \(m\)-th roots and let \(m\) tend to infinity. The resulting inequalities are
\[
              W^{42n}\le \rho(R_n)^7\le \operatorname{tr}(R_n^7).       \tag{3}
\]

The trace identifies the ends in \(u\) with period 14. Read this same graph in increasing \(v\). Each even \(v\) has seven tiles at \(u=2i\), followed by seven odd tiles at \(u=2i+1\). The latter each touch the two even ones indexed by \(i,i+1\bmod 7\). Thus define
\[
 D(y,x)=\prod_{i\bmod 7} [y_i\sim x_i][y_i\sim x_{i+1}].
\]
In this convention odd words index the rows, even words the columns. Reading from the even end gives first \(D^t\), then \(D\), alternately. Reading from the **odd** end instead gives the scalar identity
\[
             \operatorname{tr}(R_n^7)=
             \mathbf1^t(DD^t)^{n-1}D\mathbf1.                 \tag{4}
\]
There is no division by rotations, and there are \(2n-1\) transfers. There is no periodic seam in \(v\).

Section 4 checks a positive rotation-invariant vector \(z\) of integers with
\(Dz\le b z,\ b=213050.4\).
We also have \(D^t z\le b z\), because \(D^t(y,x)=D(y',x)\) for \(y'_i=y_{i+1}\) by reindexing the product. Since \(\mathbf1\le z\), monotonicity bounds (4) by \(b^{2n-1}\sum_i z_i\). Combine with (3) and let \(n\) tend to infinity to get
\[
                         W^{21}\le 213050.4 < (1.7936482)^{21}.
\]
The exponent 21 counts the original vertices in seven triangles.

## 4. Finite certificates and verification

The solver programs are dispensable for checking the theorem. This section describes the independently implemented computations in `check_free.cpp` and `check_diag.cpp`. Run `./scope.sh ./verify.sh`. The tests are componentwise or exact sums and do not use numerical eigensolvers. All numeric decimals in the inequalities denote rationals.

### Free-strip files and the trial vector

Order the triples lexicographically. The first tile of a word can always be normalized to \(012\) by a unique colour permutation. In a free row of width \(j\) store the \(j-1\) relative links \(x_i^{-1}x_{i+1}\) as base-11 digits in lexicographic order on \(E\), most significant first. Every digit string is possible. Reading a digit amounts to taking the indicated neighbour of \(012\) and renaming its colours by the current tile, including its unused colour. The first-tile choice gives multiplicity 24, the same for every string.

Each of `cert/F2.0`, `cert/W5.0` and `cert/W7.0` gives one positive integer per orbit. Scan codes in increasing order, and at the first unfilled code assign the next value to its whole orbit under reversal and all permutations of layers. Recompute the links after the actions. This defines \(v_2,v_5,v_7\). The checker expands the arrays and tests **every** normalized input to the componentwise comparisons. No conclusion about a quotient spectrum is needed.

| Transfer \(A\) | File entries | Checks on every component of \(Av/v\) |
|---|---:|---:|
| \(T_2\) | 3 | \([62.50529247,62.50529249]\) |
| \(A_5\) | 1,264 | \([49660.835,49660.837]\) |
| \(A_7\) | 148,086 | \([1641615.19,1641615.23]\) |

Only the width-seven upper comparison and the trial vector below enter (2). The width-five comparison checks an auxiliary vector. On a width-nine word \(x\), with inclusive subscripts, put
\[
 h_0(x)=\left\lfloor\frac{v_7(x_{0:6})v_7(x_{2:8})}{100v_5(x_{2:6})}\right\rfloor,
 \qquad h_{i+1}=\left\lfloor A_9 h_i/54270000\right\rfloor\quad(i=0,1).
\]
Floors act per entry. This recipe specifies a compact certificate even though the final vector has \(11^8\) normalized entries. Truncation has no mathematical error term, since the quotient is evaluated on the resulting integer vector.

The three lines of `cert/moments` are the normalized sums \((h_i^t A_9 h_i/24,\ h_i^t h_i/24)\), in order. The independent checker recomputes each. The last quotient is
\[
 \frac{48907414564311747903654468222}{901158896592291262987}>54271688 .
\]
The common factor of 24 cancels, so the ordinary symmetric matrix Rayleigh bound applies.

### Free-strip contraction

For fixed output \(y\) the input sum runs over \(x\) with \(x_i\sim y_i\). Normalize \(y_0=012\). After summing \(x_0,\ldots,x_{i-1}\), store the \(i-1\) output links up to \(y_{i-1}\), the tile \(x_i\) in the frame where \(y_{i-1}=012\), and the remaining \(j-1-i\) input links. The gap tile takes 24 values. Stored values are sums of the input vector times the first boundary factor over the eliminated tiles. The unused right boundary factor is applied at the end.

* Initialize at \(i=1\) by summing \(x_0\sim012,x_1\), using the link from \(x_0\) to \(x_1\) and the stored input tail. Multiply by \(w(012,x_0)\) for weighted strips.
* In the current frame fix \(a=y_i\sim012\) and \(c=x_{i+1}\) arbitrary. Sum over \(b=x_i\sim a,c\), reading gap \(b\) and next input link \(b^{-1}c\). Store this sum with output digit \(a\) and new gap \(a^{-1}c\), leaving the prefix and tail untouched. The \(11\cdot24\) destination slots are filled once each. This proves the invariant by induction.
* Finally fix the last \(a=y_{j-1}\sim012\) in the current frame. Sum over the stored gap \(b\sim a\), with factor \(w(a,b)\) for weighted strips.

Only the current frame changes. Simultaneous relabelling leaves all link digits, tests and weights unchanged. All choices carry their full multiplicities. The actual update groups independent tails in blocks of at most 16, copying the active slots before overwriting them.

For comparison, `exact9.cpp` partitions the contraction by the fixed product \(g=y_0^{-1}x_8\), using permutation arithmetic. With prefix product \(P\) and tail product \(S\) beyond the active pair, \(t=P^{-1}gS^{-1}\) gives the far tile relative to the current output. For output digit \(a\) and input digit \(d\), the transverse test is \(a^{-1}td^{-1}\in E\). This yields the same three pairs by a separate implementation.

### Diagonal file and contraction

For the diagonal word use the **absolute** lexicographic ranks of tiles 1 through 6 after normalizing tile 0 to \(012\). This is a base-24 number, most significant digit first. There are \(24^6=191102976\) codes. In increasing order, assign the next positive integer at each first unfilled code to the orbit under simultaneous permutations of the three layers and all rotations and reflections of the seven positions, renormalizing after the actions. This defines the vector on the full set of words by global colour invariance. The 2,279,812 integers are split every 300,000 entries over `cert/D7.0` through `cert/D7.7`. In particular \(z\) is rotation-invariant by construction. The search used conjugacy to group initial input tiles. The checker tests all normalized outputs.

Fix \(y_0=012\) and each \(y_6\) in turn. The constraints on \(x_i\) are exactly \(x_i\sim y_{i-1},y_i\) cyclically. Sum out \(x_0\) first over the common neighbours of \(y_6,y_0\), keeping \(x_1\sim y_0\), \(x_6\sim y_6\) and arbitrary \(x_2,\ldots,x_5\). For the lookup only, rotate the input to start at \(x_1\), normalizing it there. Now for \(i=1,\ldots,5\), replace \(x_i\) by \(y_i\). For each \(y_i\sim x_{i+1}\), sum over \(x_i\sim y_{i-1},y_i\). The previously written slots are exactly the valid ones needed, since they enforced \(x_i\sim y_{i-1}\). The last step sums \(x_6\sim y_5\) among the already retained neighbours of \(y_6\). This computes \(Dz\). The checker tests \(10(Dz)(y)\le2130504 z(y)\) for every such \(y\).

### Arithmetic bounds

The checkers cap the F2 and D7 inputs at \(10^{11}\), and the W5 and W7 inputs at \(10^9\). They require \(v_5\ge210000000\) and \(v_7\ge90000000\), so \(1\le h_0\le10^8\). Each subsequent floor is checked in that range before storage. A width-\(j\) product entry or partial sum has at most \(11^j\) terms, each at most \(25\max v\) in the weighted case or \(\max v\) otherwise. The largest bounds needed are
\(25\cdot11^9\cdot10^8\), \(25\cdot11^7\cdot10^9\) and \(11^7\cdot10^{11}\), each below \(2^{64}\). Cross products are taken in unsigned 128-bit arithmetic where needed. Even \(11^8\cdot10^8\cdot25\cdot11^9\cdot10^8<2^{128}\) for the quotient numerator. The denominator times 54271688 is smaller than this upper bound. Array indices fit signed 32-bit arithmetic, with largest free workspace length \(24\cdot11^7\) and diagonal label length \(24^6\). Parallel updates operate on disjoint blocks, followed by barriers, and integer reductions only sum nonnegative terms. The endpoint comparisons in `check_numbers.py` use arbitrary-precision rational arithmetic. This completes the computer-assisted proof.
