# Binary cross Z-complementary seeds with one exceptional lag

## Theorem

Write $M=2n$, $n\ge3$. A **seed** here is a pair of binary words of the form

```math
c=(a,b),\qquad d=(a,-b),\qquad |a|=n-1,\quad |b|=n+1
```

satisfying Definition 3 of [Zhang, Fan and Mesnager, arXiv:2109.04934v2](https://arxiv.org/pdf/2109.04934v2#page=4) at $Z=n-1$. We first impose no restriction on $M$ being a Golay number.

1. For odd $n$ a seed exists exactly when $n=3$.
2. For $6\le M\le166$ even, the exact seed lengths are
   ```math
   6,\ 8,\ 12,\ 16,\ 20,\ 24,\ 28,\ 48,\ 56.
   ```
   Upon deleting Golay numbers the list becomes $6,12,24,28,48,56$. At all six the width $n-1$ is genuinely maximal.
3. Consequently none of $60,66,70,72,76,84,88,92$ admits the specified seed. In fact at each of these lengths there is no binary $(M,n-1)$-CZCP whose summed autocorrelation at $n$ has absolute value two.

Part 1 has a paper proof. Part 2 uses finite computation. There is a Lean proof through 100, including every target, and two separate exhaustive programs for the longer range. The last assertion in part 3 uses the elementary endpoint argument below.

## 1. Reduction to the blocks

For a word $x$ of length $L$ with entries in $`\{1,-1\}`$, put

```math
C_x(k)=\sum_{j=0}^{L-1-k}x_jx_{j+k},\qquad k\ge0,
```

with an empty sum equal to zero. Write $C_{x,y}$ for the version with $y_{j+k}$ in the second position. At negative lags interchange the two words and take the positive lag. Thus both the sum of the autocorrelations and the sum of the two directed cross-correlations are even functions.

In Definition 3 the positive lags are $1,\ldots,n-1$ and $n+1,\ldots,2n-1$ for C1, and just the latter interval for C2. Same-block products in C1 add twice and different-block products cancel. At every lag above $n$ only different-block products occur, and they also cancel in C2. Therefore the necessary and sufficient conditions are

```math
C_a(k)+C_b(k)=0\quad(1\le k<n).\qquad\text{(1)}
```

The summed autocorrelation at $n$ is $2e$, where $e=b_0 b_n$. In particular the pair itself cannot have width $n$.

### Why the form covers every pair with central magnitude two

For any binary pair $c,d$ of width $Z$ let $\sigma_j=c_jd_j$. Negate $d$ if necessary to arrange $\sigma_0=1$. This preserves the zero conditions. For $`0\le r<Z`$, one must have
$\sigma_r=1$ and $\sigma_{M-1-r}=-1$. At $r=0$ use C1 at $M-1$. Inductively use lag $M-1-r$. All interior index pairs already have opposite ratios by induction, so contribute zero to both C1 and C2. For the two endpoint pairs the second contributions equal the first multiplied by $1$ and $-1$, respectively, since
$\sigma_i+\sigma_j=\sigma_i(1+\sigma_i\sigma_j)$ and the right endpoint has ratio $-1$. Both sums vanish, so each endpoint contribution to C1 vanishes. This gives the induction step. In particular $Z$ cannot exceed $M/2$, since otherwise these prescribed regions overlap.

At $Z=n-1$, only $\sigma_{n-1},\sigma_n$ are unknown. At lag $n$ the only possible nonzero C1 terms are from $(0,n)$ and $(n-1,2n-1)$. Each is zero or $\pm2$. Magnitude two occurs exactly when one is nonzero, equivalently when the two middle ratios coincide. If both are negative this is the seed form. If both are positive, reverse both words and negate the second one. These operations preserve the two zero conditions by the lag identities. This proves the claimed equivalence.

At $Z=n$ the same induction forces the equal-block form $(u,v),(u,-v)$ with both blocks of length $n$. C1 says that $u,v$ are complementary at every nonzero lag. Expanding the squares of their sums gives $(\sum u)^2+(\sum v)^2=2n=M$. Each of $6,12,24,48$ is divisible by $3$ but not $9$, and each of $28,56$ is divisible by $7$ but not $49$. Modulo either prime, two squares can sum to zero only if both vanish, as the square residues are $`\{0,1\}`$ and $`\{0,1,2,4\}`$ respectively. The resulting divisibility by the prime squared is impossible. This proves optimality for these six lengths without assuming a classification of Golay pairs.

## 2. Reversal constraints

For $0\le i\le n-2$ put $P_i=a_i a_{n-2-i}$, and for $0\le i\le n$ put $Q_i=b_i b_{n-i}$. Thus $Q_0=e$. Both arrays are symmetric about their own midpoints.

Let $R_k$ be the product of all the individual sign products in the two sums in (1). We have $R_0=1$. For $`1\le k<n`$, exactly half of $2(n-k)$ terms are negative, so $R_k=(-1)^{n-k}$. For a word of length $L$ the products at lags $i$ and $i+1$ multiply to $x_i x_{L-1-i}$, since the other factors occur twice. Hence

```math
P_i Q_i = R_iR_{i+1} =
\begin{cases}(-1)^{n-1}& i=0,\\ -1&1\le i\le n-2.\end{cases}\qquad\text{(2)}
```

At lag $n-1$, the two terms $b_0b_{n-1}$ and $b_1 b_n$ are opposite, giving $Q_1=-e$. Comparing indices $0,n-2$ in (2) yields $Q_2=(-1)^n e$. Comparing $i,n-2-i$ for $1\le i\le n-3$ yields $Q_{i+2}=Q_i$. Thus the following relations are forced.

* For odd $n$, $P_i=e$ throughout, and $Q_i=-e$ for $`1\le i<n`$.
* For even $n=2m$,
  ```math
  Q_i=e(-1)^i,\qquad P_i=-e(-1)^i,\qquad e=(-1)^m.\qquad\text{(3)}
  ```
  The last equality follows from $Q_m=b_m^2=1$.

For even $n$, any word with mirror products $s(-1)^j$, $s=\pm1$, has zero autocorrelation at every odd lag $k$. In the sum, reflection sends a term at $j$ to the one at $L-1-k-j$ and multiplies the product by $s^2(-1)^{j+j+k}=-1$. Therefore (3) together with just the even equations in (1) is necessary and sufficient.

There is also a simple arithmetic filter at even $n$. Expanding squares and using (1) gives
```math
\left(\sum a_j\right)^2+\left(\sum b_j\right)^2=4m+2(-1)^m .
```
Both sums are odd. The computations below need no such filter.

## 3. All odd half-lengths

Let $D$ be the interior of $b$, so $D_i=b_{i+1}$ for $0\le i\le n-2$. Associate polynomials $A(z),D(z),B(z)$ to the words with index equal to exponent. Write $`X^*(z)=z^{L-1}X(z^{-1})`$ for a length $L$ word. For odd $n$ the reversal laws give $`A^*=eA`$ and $`D^*=-eD`$. Put $U=b_0(1+e z^n)$. Then $B=U+zD$ and $`B^*=e(U-zD)`$. The coefficients of $`z^2 A A^*+B B^*`$ at $n\pm k$ are $C_a(k)+C_b(k)$, including the center $2n$ and the two extreme coefficients $e$. By (1),

```math
e[U^2+z^2(A^2-D^2)]=2n z^n+e(1+z^{2n}),
\qquad
(A-D)(A+D)=2e(n-1)z^{n-2}.
```

Each factor must be a nonzero monomial. Indeed the largest and smallest occupied degrees add under multiplication over the integers, so the two nonnegative degree spreads sum to zero. At each of the $n-1$ positions exactly one of $A-D,A+D$ is nonzero. Thus $n-1=2$. Conversely at $n=3$, $a=(+,+)$ and $b=(+,+,-,+)$ have block correlation sums $1-1=0$ at lag one and $0+0=0$ at lag two.

Lean uses the same coefficient identity up to degree $n-3$. Equality of the low coefficients of $A^2,D^2$ implies $a_i a_0=D_iD_0$ successively up to index $n-3$ by removing the already determined interior products. If $n\ge5$, applying this at $1,n-3$ gives $P_1=Q_2$, a contradiction.

The odd argument does not extend directly to even $n$. The reversal laws then give a difference of products with alternating arguments,
$B(z)B(-z)-z^2 A(z)A(-z)=1+2ne z^n+z^{2n}$, and the monomial factorization above no longer follows.

## 4. A finite proof using parity and truth tables

This is the kernel-checked route for even $n$ through $M=100$. Write $n=2m$. We may multiply each parity class of positions in each block by its own sign to set $a_0,a_1,b_0,b_1$ to $+1$. Each block has odd length, so its mirrored indices have equal parity. These multipliers preserve (3) and every even-lag product.

Set $k=n-2i$ for $`1\le i<m`$. There are $2i+1$ terms from $b$ and $2i-1$ from $a$. Reflection pairs equal terms at even lag. The central products are $Q_i$ and $P_{i-1}$, both $e(-1)^i$. Thus dividing the sum by two is equivalent to taking the row

```math
\big(b_j b_{j+k}\big)_{0\le j\le i}
\quad\text{followed by}\quad
\big(a_j a_{j+k}\big)_{0\le j<i-1}.\qquad\text{(4)}
```

The row has $2i$ terms and must have exactly $i$ negatives. Their product is $(-1)^i$. This is a linear condition on sign bits, with $+1$ represented by zero and $-1$ by one.

### What a Lean certificate proves

Index the signs by $b_0,\ldots,b_n,a_0,\ldots,a_{n-2}$ followed by a distinguished constant $-1$. An equation is a bit mask whose indicated signs have product $+1$. The equations consist of the four normalizations, (3), and the product condition of every row (4). A minus right-hand side is moved to the left using the constant. Symmetric duplicate equations are harmless.

A certificate lists selected coordinates and gives a recipe for each sign. It identifies a product of selected coordinates, possibly times the constant, and specifies a list of equations. The verifier checks by XOR that the mask of this product is the singleton mask of the sign XOR the listed equations. A valid assignment must therefore agree with all the recipes. The selected coordinates need not be independent. Their assignments cover every possibility, which is all that is needed for exclusion.

If there are $d$ selected coordinates, a natural number with $2^d$ bits holds a truth table. One bit position corresponds to one choice of all $d$ signs. The first column has a low half of zeros and a high half of ones. Further columns duplicate the smaller tables in both halves. The constant has all bits set. This recursively realizes every assignment. XOR implements multiplication at every bit position.

In each row we count the set bits of the individual term tables **separately at each position**, using three binary digits and discarding overflow beyond those digits. At a given position, adding a new bit $z$ to digits $(l,h,g)$ gives
```math
(l\oplus z,\ h\oplus (l\wedge z),\ g\oplus(h\wedge l\wedge z)).
```
Mark a position if the three digits differ from $i\bmod8$. Every marked position is impossible. The kernel proves that the OR of the marks from all rows has all $2^d$ bits set for each certified absence. We use only necessity of the congruences. There is no assumption that passing them would yield a seed.

| $M$ | 60 | 72 | 76 | 84 | 88 | 92 |
|---|---:|---:|---:|---:|---:|---:|
| Selected coordinates $d$ | 13 | 16 | 17 | 19 | 20 | 21 |

The six files for these lengths and the ten other negative multiples of four through 100 contain the actual recipes. The verifier in [Table.lean](lean/Table.lean) and [Linear.lean](lean/Linear.lean) proves the implication from the finite Boolean tests to nonexistence. The Gaussian eliminator that proposed the recipes is outside the trust boundary. [Spectrum.lean](lean/Spectrum.lean) also checks explicit positive witnesses against (1) and combines the cases. See [the definition map](lean/faithfulness.md).

## 5. Exhaustive enumeration and independent replay

The separate C++ route uses just (1) and the reversal laws of §2. Its normalization fixes **three** signs $a_0=b_0=b_1=+1$. Negate each block independently to fix its initial sign. Multiplying both blocks by $(-1)^j$ if necessary fixes $b_1$, since it multiplies every term at lag $k$ by $(-1)^k$. Thus every possible solution has a representative. The reported counts enumerate normalized assignments, with no quotient by reversal or any other equivalence.

Choose $e$ according to (3) if $n$ is even, and try both signs if $n$ is odd. The first and last entries of each block and $b_1,b_{n-1}$ are now known, including the equation at $k=n-1$. Use $t=n-k$. Start at $t=2$ and advance by two for even $n$ and by one for odd $n$, up to but excluding $t=n$. This schedule tests all remaining necessary lags. The two overlap lengths are $t-1$ for $a$ and $t+1$ for $b$.

At each step the only entries needed are at depths $0,\ldots,t-2$ from either end of $a$ and $0,\ldots,t$ from either end of $b$. A representative sign at depth $j$ determines its opposite by the appropriate mirror product. Take representatives from the left, through the middle inclusive whenever there is a middle. Its product is $+1$ by (3). At a step, branch on every newly needed representative and retain precisely those assignments for which the lag sum vanishes. Each path from a solution survives because the sum is final once both overlaps are assigned. Conversely, at the end all representative signs have been chosen and all necessary lags have passed. For $n=4$ the short middle sign never occurs in a positive even lag, so it is included freely in the sole step. This gives a bijection between leaves and normalized solutions.

### Implementation checks

* [search.cpp](search.cpp) writes the two full sign arrays from the ends inward. Its optional shortcut at even $6\le t=2i\le n/2$ divides (4) by $e$ and substitutes (3). The equation becomes
  ```math
  (-1)^i+\sum_{j=0}^{i-1}(-1)^j b_j b_{t-j}
  -\sum_{j=0}^{i-2}(-1)^j a_j a_{t-2-j}=0 .
  ```
  The constant plus the terms with $j\ge2$ give the known part $r$. With $x=b_{t-1}, y=b_t,u=a_1a_{t-3},v=a_{t-2}$ the remaining sum is $y-x+u-v$. The table contains every sign quadruple with $x-y-u+v=r$. Multiplying by the known sign $a_1$ recovers $a_{t-3}$. The literal build bypasses this table.
* [check.cpp](check.cpp) generates its own tree from packed prefixes. For $2t\le n$ it obtains each far overlap by XOR with the reflection mask and bit reversal. A comparison with the near overlap gives the number of unlike pairs. The total must equal $t$ because there are $2t$ terms. Once $2t>n$, it completes both words by assigning **all** remaining left representatives and reflecting. At this transition both overlap lengths reach every representative in each block. Subsequent comparisons use ordinary shifts of the completed words. The length-eight special case uses completion from the start. A final independent loop on the concatenated words tests both signs of every lag of each survivor. No table or code from the producer is used.
* For the reported lengths the largest full word is 83 bits and fits in the verifier's unsigned 128-bit type. Prefix widths are at most 42. The count of all normalized assignments satisfying the mirror constraints for a fixed $e$ is at most $2^{80}$ before lag filtering at the largest length. The observed level counts fit 64 bits. More importantly, counters never prune a branch or determine the verdict. The lists of leaves are compared explicitly. The following bound also rules out wraparound in the reported counts. For $n=2m$, start with the three fixed signs and the $2m+1$ representatives. Each step with $2\le t=2i\le m$ fixes $b_{2i}$ uniquely once all other new signs have been chosen, since it occurs once with a nonzero coefficient in (4) after reflection. This leaves at most $2^{2m-2-\lfloor m/2\rfloor}\le2^{60}$ possibilities after those steps, and no earlier level has more since the unused free signs can be counted in advance, reserving the still unassigned $b_{2i}$. For the odd cases run in C++, $n\le35$ and there are at most 35 representatives.

The two text certificates store a header per length, one tree line per allowed endpoint sign, a solution count and all normalized solutions in sorted order. On a tree line the sign is followed by the root count 1 and the successive numbers of retained assignments. These are replay certificates. The verifier recomputes the search and demands identical bytes, including end-of-file. It receives the required lengths separately. No completeness conclusion relies on a supplied count, a digest or a claim that some prefix was already exhausted.

## 6. Results

The only positive rows are as follows.

| $M$ | 6 | 8 | 12 | 16 | 20 | 24 | 28 | 48 | 56 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Normalized solutions | 2 | 2 | 4 | 4 | 2 | 2 | 4 | 8 | 4 |

[The spectrum certificate](cert/spectrum.txt) covers 6 and every multiple of four from 8 through 164. Section 3 handles every remaining even length through 166. [The target certificate](cert/targets.txt) includes separate finite replays at 66 and 70 as well. The paper defines Golay numbers as $2^\alpha10^\beta26^\gamma$ with nonnegative integer exponents. Of the displayed lengths, 8, 16 and 20 have this form and every other one is divisible by 3 or 7. This completes the claimed spectrum. The search gives no upper bound on all possible lengths divisible by four.
