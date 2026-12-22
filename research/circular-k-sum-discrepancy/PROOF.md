# Consecutive sums in circular permutations: proofs

The [README](README.md) explains the question in plain language, says for each family which part was known, and has the checking status. **The rounded conjecture is neither proved nor refuted here in general.** This file contains

* Section 2, a reformulation that lets one choose the deviations first (hand proof);
* Section 3, the folded family, which contains [Stefanović's Hypothesis 38](HYPOTHESIS-38.md) (hand proof);
* Section 4, the lifting lemma (hand proof);
* Section 5, all pairs with inverse step at most 16 and three exact minima (exact computation).

[LOOPS.md](LOOPS.md) has the broadest hand bounds and [AFFINE.md](AFFINE.md) more residue classes. Nothing is checked in Lean and no human expert has reviewed it.

## 1. The question [citation]

Richard Anstee, Ron Ferguson and Jerrold R. Griggs, [Permutations with Low Discrepancy Consecutive k-sums](https://doi.org/10.1006/jcta.2002.3304), JCTA 100 (2002), 302–321. Page references are printed numbers in the [22 August author manuscript](https://people.math.sc.edu/griggs/disc.pdf). [Conjecture 14, p. 16](https://people.math.sc.edu/griggs/disc.pdf#page=18) reads

> Let $`n,k`$ be given with $`\gcd(n,k)=1`$. Then the bound of Theorem 11 is exact in the cases either $`k`$ is even or both $`k`$ and $`n`$ are odd. In the case $`k`$ is odd and $`n`$ is even we believe the bound is off by at most 1.

Following the displayed definitions on pp. 1–2, put $`\mu=(n+1)/2`$. Minimize over circular permutations of $`1,\dots,n`$ the largest absolute deviation of a length-$`k`$ sum from $`k\mu`$. Write the minimum as $`D(n,k)`$. Complementary lengths have opposite deviations, so take $`2\le k<n/2`$ and $`\gcd(n,k)=1`$ throughout. For $`k=1,n-1`$ the answer is $`(n-1)/2`$, and a full circuit has discrepancy zero.

Let $`b`$ be the least positive solution of $`bn\equiv\pm1\pmod k`$, and $`t`$ the least positive solution of $`tk\equiv\pm1\pmod n`$. [Theorem 11, pp. 12–13](https://people.math.sc.edu/griggs/disc.pdf#page=14) gives the lower bound $`k/(2b)`$. Let $`B`$ denote that bound rounded **up** to an integer for odd $`n`$ or a member of $`\mathbb Z+1/2`$ for even $`n`$. These are the lattices identified by the authors on p. 2.

**The conjecture is meant with this rounding.** At $`(19,8)`$ the displayed bound is $`4/3`$, which no sum can attain. The authors read their bound in the same way. On [p. 6](https://people.math.sc.edu/griggs/disc.pdf#page=8) they find $`D(n,3)\le3/2`$ for even $`n`$ and $`D(n,3)\le2`$ for odd $`n`$ and add "Note that Theorem 11 shows that these are tight", although the displayed bound is $`3/2`$ in both cases. The proof of Theorem 11 (p. 13) also rounds $`k/s`$ up. Stefanović (2010) tabulates rounded bounds as well. So the **rounded conjecture** is: $`D=B`$ if $`n`$ is odd, and $`D\le B+1`$ if $`n`$ is even. (If $`k`$ is even and coprime to $`n`$, then $`n`$ is odd.)

## 2. An inverse description [hand]

Write $`M=(n-1)/2`$. We have $`tk=bn+\epsilon`$ with $`\epsilon\in\{-1,1\}`$. Indeed $`b\le k/2`$ and one of $`(bn\pm1)/k`$ is integral and below $`n/2`$ (take the smaller for $`k=2`$). It is therefore $`t`$. Also $`t\ge2b`$, and $`t>2b`$ for $`\epsilon=1`$. Thus

```math
 0\le \frac{k}{2b}-\frac Mt=\frac{b+\epsilon}{2bt}<\frac1{2b}.
```

For the strict inequality we need $`t>b+\epsilon`$, which follows from the preceding bounds. Each candidate lattice point is on the $`1/(2b)`$ grid. Consequently rounding $`M/t`$ gives the same $`B`$.

**Equivalence.** The optimum is the minimum possible $`\max_j|d_j|`$ for a circular word of length $`n`$ whose $`t`$-sums are exactly

```math
 -M,-M+1,\ldots,M
```

in some order. We may require each $`d_j`$ to be on the discrepancy lattice.

Given a permutation, let $`d_j`$ be its centered window sum starting at position $`jk`$ (positions modulo $`n`$). A run of $`t`$ such windows covers $`b`$ full circuits plus one extra entry if $`\epsilon=1`$, or misses one entry if $`\epsilon=-1`$. In the second case the result is the negative of that centered entry. In either case all listed values occur. This also proves the lower bound after rounding.

Conversely put $`x_j=\sum_{a=0}^{t-1}d_{j+a}`$. The sum of the $`x_j`$ is zero, so $`\sum d_j=0`$. Take $`\pi_i=\mu+x_{it}`$. This is a permutation, and the centered $`k`$-window from $`i`$ sums $`kt`$ consecutive terms of $`d`$ from $`it`$. It gives $`d_{it}`$ or $`-d_{it-1}`$ according to the sign. All positions occur. This proves both the equivalence and the lattice condition. The concatenation is closely related to the authors' loop argument for Theorem 11. The reverse construction lets us design the deviations first.

## 3. A family with unbounded inverse step [hand]

Suppose $`n=2m+1`$. Let $`K=2h`$ be the even one of $`k,n-k`$ and $`s`$ the least positive inverse up to sign of $`n`$ modulo $`K`$. Then

```math
 h=qs+r,\quad 0\le r<s,\qquad
 r\in\{0,1\}\quad\Longrightarrow\quad D(n,k)=B=\lceil h/s\rceil.
```

Here $`s`$ is odd, $`s\le h`$ and $`\gcd(s,h)=1`$. As in Section 2, $`tK=sn\pm1`$ since $`K`$ has the same least inverse up to sign modulo $`n`$. Even when $`K>n/2`$, we have $`t\ge s`$ and $`t\ge2`$. Hence $`0\le h/s-m/t\le(s+1)/(2st)<1/s`$, giving the claimed equality of ceilings.

Let $`F`$ be the odds increasing followed by the evens decreasing, indexed from zero. Take $`\pi_i=F(iu\bmod n)`$ where $`u=\pm t`$ is chosen so $`Ku=an-1`$ with $`a=\pm s`$. This is a permutation. From $`2hu\equiv-1\pmod n`$ we get $`hu\equiv m\pmod n`$. For $`0\le x<n`$, the two formulas for $`F`$ are $`2x+1`$ for $`x\le m`$ and $`2(n-x)`$ otherwise. They give

```math
 F(x)+F(x+m)-(n+1)=f(x),\qquad f(x)=\operatorname{sgn}\sin(2\pi x/n)
```

at integers, with cyclic indexing and $`f(0)=0`$. Pair the halves of a $`K`$-window. Its deviation is $`\sum_{j=0}^{h-1} f(x+ju)`$, with every integral starting residue $`x`$ represented.

**Sampling the signs.** First let $`x`$ be real and use step $`an/K`$. The sign changes of term $`j`$ have grid indices $`-ja,h-ja`$ modulo $`K`$ on the grid $`\ell n/K`$. All are distinct since $`a`$ is a unit and the $`j`$ range over residues modulo $`h`$. Changing the step back to $`u`$ moves each change right by $`j/K<1/2`$. The original spacing exceeds one, so no changes pass one another. The open cells have the same list of sums, with averages of neighboring sums on their boundaries.

For the true step the upward changes occur at integers and the downward changes at half-integers. A maximum cell runs from an upward to a downward change and a minimum cell does the reverse. Each has half-integral length strictly greater than $`1/2`$, hence at least $`3/2`$. Each contains an interior integer. Thus even the sampled extrema agree with those on the unperturbed open cells.

In a grid cell the signs come from indices $`\ell+ja\bmod K`$, positive in the first half of the residues. Varying $`\ell`$ runs through all initial phases of the orbit of $`a`$. Negating the step reverses windows up to a shift. The discrepancy therefore equals $`\max_i|W_i|`$, where

```math
 A_i=(-1)^{\lfloor is/h\rfloor},\qquad W_i=\sum_{j=0}^{h-1}A_{i+j}.
```

**Run lengths and the limit of this construction.** Since $`A_{i+h}=-A_i`$, the change in $`W`$ is $`-2A_i`$. Its extrema occur at run starts $`c_\ell=\lceil\ell h/s\rceil`$. Put $`L_\ell=c_{\ell+1}-c_\ell`$. The next $`s`$ runs have total length $`h`$, so

```math
 C_\ell=(-1)^\ell W_{c_\ell}
 =L_\ell-L_{\ell+1}+\cdots+L_{\ell+s-1},
 \qquad C_\ell+C_{\ell+1}=2L_\ell.
```

There are $`r`$ runs of length $`q+1`$ in each period of $`s`$ lengths, the others having length $`q`$. Since $`s`$ is odd the constant contribution is $`q`$. Zero or one extra unit proves the desired bound.

If $`r>1`$ and every $`|C_\ell|\le q+1`$, each long run forces both adjacent $`C`$ values to equal $`q+1`$. Each intervening short run toggles $`q+1`$ and $`q-1`$, so successive long runs must be an odd distance apart. But the long indices are $`\lfloor js/r\rfloor`$ for integer $`j`$, by differencing the ceilings. Their spacings include both $`\lfloor s/r\rfloor`$ and $`\lceil s/r\rceil`$ because their mean is the noninteger $`s/r`$. This is impossible. The criterion is exact for this permutation alone. At $`(23,10)`$ it gives 3, while the optimum 2 is already in Table 3 of Bogdanović, Maksimović, Simić and Milošević.

**Examples.**

* For $`k=8`$ and $`n\equiv\pm3\pmod8`$ we have $`h=4`$, $`s=3`$, $`r=1`$ and $`D=2`$. This is Hypothesis 38 of Stefanović's thesis (2010). [HYPOTHESIS-38.md](HYPOTHESIS-38.md) gives a short separate proof.
* For odd $`s\ge3`$ and $`q\ge1`$ take $`k=2(qs+1)`$, $`n>2k`$, $`n\equiv\pm s^{-1}\pmod k`$. The optimum is $`q+1`$. With $`q=1`$ this gives two residue classes for each multiple of four $`k\ge8`$.
* For odd $`k\ge3`$ take $`n=4k-1`$. Then $`K=3k-1`$, $`3n=4K+1`$, and $`s=3`$. The optimum is $`(k+1)/2`$. This also follows from [LOOPS.md](LOOPS.md), part 3.
* The construction gives 41 for $`(2171,402)`$ and 64 for $`(507,127)`$. Both lie in the ranges for which the authors report computer constructions (p. 16), so these values are not claimed as new.

The odds-up, evens-down list appears in the authors' Theorem 9, p. 10, for noncoprime parameters. Their Corollary 12 already settles $`s=1`$ here, together with Corollary 6 and Theorem 11 when $`n=2k+1`$ and $`K=k+1`$. The underlying tent function is familiar in lattice quadrature (Dick, Kritzer and Pillichshammer, *Lattice Rules*, Definition 7.37). The part we add is that the extrema are preserved, and the count of the long runs.

## 4. A reduction to two ranges per inverse step [hand]

**Lifting lemma.** Given a word in Section 2 with bound $`A`$, one can replace $`n`$ by $`n+4t`$, keeping $`t`$ and using bound $`A+2`$. The associated reduced length is the least positive inverse of $`t`$ up to sign modulo the new size. Equivalently the pair changes to $`(n+4t,k+4b)`$ since $`t(k+4b)-b(n+4t)=\epsilon`$ and $`2b\le t`$.

Choose the block $`P`$ of $`t`$ consecutive terms summing to $`M`$. Replace it, in circular order, by three blocks

```math
 P,\quad P+2\mathbf1,\quad P+e_1,
```

where $`e_1`$ adds one only to the first coordinate. All old windows survive. Those crossing the left boundary use the old prefix, and those crossing the right use a proper suffix unchanged in the third block. The old full block is first. Starting $`j`$ places into the first block, $`1\le j\le t`$, gives $`M+2j`$. Starting $`j`$ places into the middle block, $`1\le j\le t`$, gives $`M+2t-2j+1`$. These exhaust the $`2t`$ new windows, adding each of $`M+1,\ldots,M+2t`$ once.

Now take the surviving block summing to $`-M`$ and repeat with both increments negated. This adds all the required negative values. Even if the original extreme windows overlapped, no term decreases below $`-A-2`$ since the first operation only copied or increased entries. Similarly no term exceeds $`A+2`$. The final window multiset is exactly the centered list at the new size. The rounded lower bound increases by two as well.

Repeated subtraction of $`4t`$ takes any admissible size to exactly one representative

```math
 2t<n_0\le6t,\qquad \gcd(n_0,t)=1.
```

For $`t\ge2`$ each representative has a unique reduced inverse length in the required range. Thus it suffices to solve these base cases for the rounded conjecture. The lemma does not assert that failure of equality propagates.

## 5. All pairs with inverse step at most 16 [exact computation plus Section 4]

[seeds.txt](seeds.txt) has one row $`n,t,2d_0,\ldots,2d_{n-1}`$ per base case for $`2\le t\le16`$. [verify.py](verify.py) checks completeness, all $`t`$-sums, the inverse permutation and every original and complementary window by direct summation. See [verify.out](verify.out). The 220 odd cases attain $`B`$. Of 96 even cases, 93 attain $`B`$ and the other three attain $`B+1`$. This is a uniform verification and not a list of 316 new values: at least 155 of them were known, see [known.py](known.py). Together with the lifting lemma this proves

* $`D=B`$ for every odd size with $`t\le16`$ and every even size with $`t\le16`$ outside the three progressions below.
* $`B\le D\le B+1`$ on $`(n,k)=(n_0+4jt,k_0+4jb)`$ for the three rows below and all $`j\ge0`$. Equality at the **upper** endpoint is proved here for $`j=0`$ only.

| $`n_0`$ | $`k_0`$ | $`t`$ | $`b`$ | $`k/(2b)`$ | $`B`$ | $`D`$ |
|---:|---:|---:|---:|---:|---:|---:|
|30|11|11|4|$`11/8`$|$`3/2`$|$`5/2`$|
|34|13|13|5|$`13/10`$|$`3/2`$|$`5/2`$|
|36|11|13|4|$`11/8`$|$`3/2`$|$`5/2`$|

**All three cases satisfy the rounded conjecture,** and use up the one unit that it allows. They contradict nothing in the paper. (Measured from the unrounded number $`k/(2b)`$ the distance would be a little more than one, but the authors' own proof of Theorem 11 already gives $`\lceil k/b\rceil/2=3/2`$.) That these minima are not a consequence of any one-sided bound is shown in [KNOWN-CASES.md, Section 3](KNOWN-CASES.md#3-one-sided-bounds).

**Exclusion of discrepancy $`3/2`$ or less.** Here is a complete specification of [exclude.cpp](exclude.cpp). Under this hypothesis the doubled word consists of $`-3,-1,1,3`$. Its $`t`$-sums must be the odd integers from $`1-n`$ to $`n-1`$. Rotate to put the maximum at start 0 and, if necessary, reverse and rotate so the minimum starts at $`a\le n/2`$. Moving a window one place changes its sum by at most six, so $`a\ge\lceil(n-1)/3\rceil`$. This allows overlapping extremal windows.

For each such $`a`$ append every possible letter, discarding a prefix only when

1. the total cannot reach zero, or either partially filled designated block cannot reach its prescribed sum, even allowing three per remaining position in the needed direction, or
2. a completed window sum is out of range or repeated.

The rolling sum adds the new letter and subtracts the letter $`t`$ places back when present. Encode sum $`v`$ at bit $`(v+n-1)/2`$. At length $`n`$ test all $`t-1`$ wrapping windows too. No prefix rule loses a solution. There are no survivors at any offset, as recorded in [exclude.out](exclude.out). The upper witnesses in [verify.out](verify.out) therefore prove the table.

**Independent permutation search.** [path.cpp](path.cpp) uses labels $`0,\ldots,n-1`$ and fixes 0 first by rotation. Read the permutation with stride $`k`$ as $`P_i=\pi_{ik}`$, using these shifted labels. Here let $`u=k^{-1}\bmod n`$ be the ordinary positive inverse. For window sums $`S_i`$ starting at $`ik`$ we have

```math
 P_{i+1}-P_i=S_{i+u}-S_i.
```

All $`S_i`$ must fit in an interval of length three. Enumerate unused labels within three of the last one. Along the chain of assigned differences through the proposed step, follow both directions in strides of $`u`$ and reject a range over three. This is the function `possible`. The remaining labels together with the current one must be connected by steps of at most three before returning to 0, so reject a gap larger than three. Each unused label needs at least two available neighbors among that set and 0, and some unused label must be within three of 0. The mask 119 selects offsets $`-3,-2,-1,1,2,3`$ after shifting. At complete permutations test the closing step and directly sum all $`k`$ entries at each start. [path.out](path.out) independently gives zero successes in all three cases.

All searches used ordinary integer arithmetic outside Lean. No result depends on a search timeout or on the heuristics used to find the starting words.
