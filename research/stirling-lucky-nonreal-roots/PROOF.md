# Nonreal roots of the lucky polynomials: proofs

**Results.** The first failure of real-rootedness is at order 15. As $`n`$ tends to infinity, the number of nonreal zeros, counted with multiplicity, is $`\Theta(n)`$. Strict log-concavity of the positive coefficients holds through 25 by exact computation. Unimodality for every order remains open here. A [separate hand proof](LIMIT.md) gives a normal limit with mean asymptotic to $`(1-\log 2)n`$ and variance asymptotic to $`(3\log 2-2)n`$. Nothing here is checked in Lean and no human expert has reviewed it. **Most of this was public earlier.** The failure at order 15, the limit law and a diverging number of nonreal zeros were published by the project FlareZ123/sniper on 7, 13 and 14 December 2026. The audit of prior work found no earlier claim of linear growth. The [README](README.md) has the links, the checking status and the credits.

## The question and prior results

**Citation.** Laura Colmenarejo, Aleyah Dawkins, Jennifer Elder, Pamela E. Harris, Kimberly J. Harry, Selvi Kara, Dorian Smith and Bridget Eileen Tenner, [*On the Lucky and Displacement Statistics of Stirling Permutations*](https://cs.uwaterloo.ca/journals/JIS/VOL27/Tenner/tenner12.pdf#page=19), JIS 27 (2024), Article 24.6.7, Problem 47, p. 19.

> Determine a formula for $`T_n(q)`$ for all $`n\ge 1`$. Are the polynomials $`T_n(q)`$ unimodal? Are they real-rooted?

In Definitions 1, 2 and 4 on pp. 2–3, a Stirling permutation is a word containing two copies of each label from 1 through $`n`$, with only larger entries between equal letters. In word order each car takes the first free spot at or above its letter on a street of $`2n`$ spots. A car is lucky when it gets its letter. On p. 19 the authors sum $`q^{\mathrm{lucky}(w)}`$ over these words to define $`T_n`$. Theorem 13 and Corollary 20 give $`[q]T_n=(n-1)!`$ and $`[q^n]T_n=C_n=\binom{2n}n/(n+1)`$. Both stand.

**Prior formula.** Zixuan He, [*A ternary-state formula for lucky positions of Stirling parking permutations*](https://doi.org/10.5281/zenodo.24808625), already computes every coefficient and even prescribed lucky sets. The ternary coordinates count occurrences of each label. A move opens an unused label above all open labels or closes the largest open label. Scanning the counts from low to high with one service per spot and carrying forward the excess determines vacancy, hence the move weight. Setting all lucky weights to $`q`$ gives the full polynomial. This already suffices algorithmically to find a counterexample. The record expressly leaves both shape questions aside. The Zenodo copy is no longer available. The proof was written from the public description in the DataCite index, and the [README](README.md) links the paper.

## Pair insertion and the exact certificate

**Hand proof.** The two copies of the current maximum $`s`$ are consecutive. Deleting them gives a unique parent. Thus choose independently a first position $`j\in[1,2s-1]`$ for each new pair. This gives $`(2n-1)!!`$ words.

Call an arrival a spill at order $`s`$ if it parks above $`s`$. The first $`s`$ spots are all occupied since each is requested. Inserting the next pair cannot affect parking in these spots. By induction over old arrivals, every old car keeps its lucky status and the same old cars reach the region above $`s`$. There the old spills and the new cars take consecutive spots in arrival order. This also proves parking succeeds within the enlarged street.

Consequently at step $`s`$ shift old spill indices at least $`j`$ by two, merge in $`j,j+1`$, and remove the minimum. A lucky step, meaning one new lucky car, occurs just when that minimum is $`j`$. Equivalently $`j\le a`$, where $`a`$ is the old first spill index, with $`a=1`$ for the empty word. On a lucky step the new first spill is $`j+1`$. On a failed step the removed minimum is an old spill.

**Exact computation, outside Lean.** [spill.py](spill.py) and its faster C++ implementation [extend.cpp](extend.cpp) retain just the first $`N-s`$ spills after step $`s`$ for a target order $`N`$. Each further step removes one minimum and preserves old relative order, so a discarded entry cannot matter. A bit set at position $`i-1`$ denotes spill index $`i`$. Clearing the lowest set bit removes the minimum. Gaps after a full retained list give identical successors. In C++ adjacent gaps separated by a spill also coalesce if both fail, since insertion into a run of set bits gives the same mask.

For the array bound in C++, every prefix of arrivals has at most half spills. Indeed for a prefix with counts $`c_i`$, its number of spills is

```math
\max_{0\le l\le s}\left(\sum_{i=l+1}^s c_i-(s-l)\right).
```

Scan spots in order. The overflow from each spot equals the positive part of incoming overflow plus local requests minus one, since the spot is used if any such car reaches it. Unrolling gives the formula. Each suffix has at most twice its length in requests, proving the half bound. With $`r=\min(s,N-s)`$ retained ones, pad with zeros to length $`s+r`$. The ballot bound by reflection is $`\binom{s+r}r(s-r+1)/(s+1)`$. Thus the allocated array suffices. The old mask needs at most $`N`$ bits before merging and at most $`N+2`$ during a merge. At $`N=25`$ the largest row total $`49!!`$ uses 106 bits, within the unsigned 128-bit storage. Python packs coefficients in base a power of two strictly above the final total.

**Second calculation, separately written by the same author.** [prefix.py](prefix.py) records the maximum in the display for every prefix length, without storing spill indices. At a cut with $`c`$ new copies to its left, the new excess equals $`\max(0,e+c-1)`$ for the old prefix shortened by $`c`$, with old excess $`e`$. The insertion is lucky exactly when the old excess at the insertion cut is zero. Excess is nondecreasing with prefix length and can drop by at most one per later step along the corresponding cuts. After step $`s`$ one can omit the suffix of values at least $`N-s`$. Even before the last decision all omitted ancestors still force positive excess. This program propagates the value and first two derivatives at $`-32`$, omitting the first certain factor $`q`$.

For $`P=T_{15}/q`$, the two calculations give

```math
\begin{aligned}
P(-32)&=16228937557008120284684256,\\
P'(-32)&=-3267309220950575255941631,\\
P''(-32)&=1071349270463359251247908,\\
(P')^2-PP''\big|_{-32}
&=-6711550866787406409045510900520955433419281596287.
\end{aligned}
```

**Hand deduction.** If all roots were real then off the roots this difference would equal $`P(x)^2\sum_r(x-r)^{-2}\ge0`$, by logarithmic differentiation with multiplicities. This disproves real-rootedness.

**Exact computation and citation of Sturm's theorem.** [roots.py](roots.py) uses [rows.txt](rows.txt), each line giving $`n`$ followed by coefficients of powers 1 through $`n`$. For $`T_n/q`$ it starts with the polynomial and derivative, then uses negative remainders scaled only by positive factors. Every nonconstant case ends in a nonzero constant, so all roots are simple. Sturm's count subtracts the sign changes at positive infinity from those at negative infinity. The removed zero is simple by the linear coefficient. The [complete counts](counts.txt) give

| Orders | Nonreal zeros |
|---|---:|
| 1–14 | 0 |
| 15–23 | 2 |
| 24–25 | 4 |

The same check verifies positivity and $`a_j^2>a_{j-1}a_{j+1}`$ at every internal index of every row, which implies unimodality. [raw.py](raw.py) generates actual words letter by letter and parks them directly through order 7, recovering Table 2. [histories.py](histories.py) checks the backwards luck criterion of [the limit proof](LIMIT.md) and the protected-step height bound below on every insertion history through 7. No monotonicity in the number of nonreal roots is assumed.

## Linearly many nonreal roots

**Hand proof, independent of the finite computation.** Write $`b_{n,k}=[q^{n-k}]T_n`$ for words with $`k`$ failed steps. Consider the polynomial

```math
F_n(t)=C_n^{-1}\sum_{k=0}^{n-1} b_{n,k}(t/n^2)^k,\qquad L_n(t)=\log F_n(t)\quad(t\ge0).
```

It has constant term one and the same number of nonreal roots as $`T_n`$ by reciprocal scaling. We show that $`L_n`$ lies well below a chord from the origin. Each real root contributes a concave summand, and each nonreal root can account for only a bounded average deficit.

### Small positive arguments

Specify just the set of failed steps. Read the lucky and failed steps in order, pushing each lucky index and popping on a failure whenever the stack is nonempty. Call the indices left at the end protected. At most $`k`$ lucky steps are unprotected. The second car of each protected step remains a spill through the end. Indeed after it, in every prefix of the subsequent steps, failures never outnumber lucky steps. While its car remains, each new lucky step places one more spill before that car, and each failure removes at most one such spill. Immediately before any failure the surplus is at least one. This proves protection by induction.

Start $`h_0=1`$. At a protected step set $`h_i=j+1`$, and at every other step set $`h_i=h_{i-1}+1`$. The true first spill after step $`i`$ is at most $`h_i`$. Before the first protected step this follows from the $`i`$ nonspills. At a protected step equality holds. Thereafter until the next protected step the tagged car survives, and the number of nonspills preceding it grows by at most one per step, since old nonspills persist and just one new nonspill is created. This bounds the first spill as claimed.

Thus $`2\le h_i\le h_{i-1}+1`$. All sequences satisfying those constraints correspond to Dyck paths of semilength $`n`$, with $`h_i-1`$ the height just after up step $`i`$. The intervening down steps and final descent are forced. For a fixed sequence with $`H=\max h_i`$ and a fixed set of failures, the protected choices are known. Each unprotected lucky step has at most $`H`$ choices and each failure at most $`2n`$. Taking expectation over a uniform Dyck path gives

```math
b_{n,k}\le C_n\binom nk (2n)^k\,\mathbb E H^k,\qquad
F_n(t)\le\mathbb E(1+2tH/n)^n\le\mathbb E e^{2tH}.
```

Reflecting a bridge after its first visit to height $`d`$ bounds the number of Dyck paths reaching that height by $`\binom{2n}{n+d}`$. Relative to the central binomial coefficient the ratio is $`\prod_{i=1}^d(1-(2i-1)/(n+i))\le e^{-d^2/(2n)}`$. Summing over possible maxima $`d=H-1`$ and completing the square yields

```math
L_n(t)\le 2t+2nt^2+2\log(n+1).
```

### A fixed larger argument

For $`n=2m`$ alternate a lucky step and a failure. In pair $`l`$ the incoming first index is $`a=2l-1`$, using the empty convention. Choose any first gap index $`j\le a`$, then a second index between $`a+2`$ and $`4l-1`$ inclusive. The second insertion fails, removes the new spill at $`j+1`$, and leaves first index $`a+2`$. For a nonempty parent the previous first spill shifted to that index after the lucky insertion. If the second insertion starts there, its first car replaces that spill at the index. If it starts later, that spill stays put. For the first pair this follows directly with second index 3. There are $`(2l-1)^2`$ choices. For odd size append a lucky step in the first gap. Hence with $`m=\lfloor n/2\rfloor`$,

```math
F_n(R)\ge 4^{-n}\left(\frac{(2m)!}{2^m m!}\right)^2(R/n^2)^m.
```

By Stirling's estimate, $`\liminf L_n(R)/n\ge\tfrac12\log R-1-\log4`$. Take $`R=256`$, so this exceeds $`1/3`$.

### Counting roots by averaging the chord deficit

Put $`a=1/(8R)`$. Average $`(t/R)L_n(R)-L_n(t)`$ uniformly over $`0\le t\le a`$. Its liminf after division by $`n`$ is at least

```math
\frac{a}{6R}-\frac{2a^2}{3}=\frac1{96R^2}>0.
```

Factor $`F_n`$ over the complex numbers. Each root $`z`$ contributes $`\log|t-z|`$ minus its value at zero to $`L_n`$. Real roots are negative and give nonpositive deficits by concavity. For $`|z|>2R`$ the distances to all points of the chord lie between $`|z|/2`$ and $`3|z|/2`$, so the deficit is at most $`\log3`$. For $`|z|\le2R`$ the interpolated endpoint logarithms are at most $`\log(3R)`$, while

```math
\frac1a\int_0^a\log|t-z|\,dt
\ge\log a+\int_0^1\log|u-\Re z/a|\,du
\ge\log a-1-\log2.
```

The last integral is minimized at the midpoint, by direct integration. Thus for the number $`M_n`$ of nonreal roots,

```math
\liminf_{n\to\infty}\frac{M_n}{n}
\ge \frac1{96R^2(1+\log(6R/a))}>0.
```

The degree bound completes the proof of linear order. With $`R=256`$ and $`a=1/(8R)`$ the right side is about $`1.0\cdot10^{-8}`$. The proof therefore guarantees only a tiny proportion of nonreal roots, for all sufficiently large $`n`$, and does not explain the counts found for $`n\le25`$. It does not identify a limiting proportion.
