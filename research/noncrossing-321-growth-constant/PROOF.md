# The simple pole for monotone avoidance in noncrossing doubled words

**What this proves.** Eric Cowan predicted numerically that the generating function below has a dominant simple pole, and gave both constants to about 15 digits. Here is a proof, with rigorous enclosures. Checked by a separate AI referee. Nothing is checked in Lean and no human expert has reviewed it.

**Theorem.** Let $`a_n`$ count words on $`[n]`$ using each letter twice, with neither a subsequence $`abab`$ for distinct letters nor a strictly decreasing subsequence of length three. Count the empty word once. For some $`R>\rho=1/\mu`$,

```math
 F(z)=\sum_{n\ge0}a_n z^n,\qquad
 a_n=c\mu^n+O(R^{-n}),
```

and $`F`$ has a unique dominant singularity, a simple pole at $`\rho`$. The following bounds are strict.

```math
\begin{aligned}
6.45786228759112855013093322101675 &<\mu<6.45786228759112855013093322101676,\\
0.011770383628688851479 &<c<0.011770383628688851501.
\end{aligned}
```

The proof uses hand arguments and the finite integer inequalities in §4. Independently, §6 proves by hand that $`F`$ is irrational. §7 gives finite exclusions concerning algebraicity and differential equations. Neither algebraicity of $`\mu`$ nor D-finiteness of $`F`$ is decided here.

## 1. Source and credit (citations)

These words were introduced, under the name quasi-Stirling permutations, by K. Archer, A. Gregory, B. Pennington and S. Slayden, *Pattern restricted quasi-Stirling permutations*, Australas. J. Combin. 74 (2019), 389–407, [arXiv:1804.07267](https://arxiv.org/abs/1804.07267), who first raised the problem of counting them under a single pattern. We know that paper through Cowan's citation of it and have not used its text. Kassie Archer and Robert P. Laudone restate the question as open. Their paper [*Pattern Avoidance in Non-Crossing and Non-Nesting Permutations*](https://ecajournal.haifa.ac.il/Volume2026/ECA2026_S2A1.pdf#page=7), ECA 6:1 (2026), Article S2R1, gives the definitions on pp. 1–2. In §5 “Open Questions”, printed p. 7, the authors write in an unnumbered paragraph

> In particular, it is still open to enumerate non-nesting and non-crossing permutations that avoid the pattern 321.

The next sentence gives the bounds $`C_n`$ and $`C_n^2`$. Here we study only $`\bar p_n(321)`$, the noncrossing case. Positions need not be adjacent. Reversal preserves noncrossing and exchanges 321 with 123. The authors' Theorem 3.1 concerns the other symmetry class, represented by 231.

Credit for exact enumeration goes to Eric Cowan, [*Noncrossing permutations avoiding 123*](https://doi.org/10.5281/zenodo.22047825), Theorem 5.1 and Propositions 6.1–6.2, and Zixuan He, *An exact quadratic-state enumeration of monotone-avoiding noncrossing doubled words*, December 1, 2026, DOI 10.5281/zenodo.24700496. The Zenodo copy of He's paper has been removed. Only its description at DataCite was available for this proof and no manuscript was read. A copy is listed at World Research State as WRS-P001042. A separate prior-work audit read that copy and found no statement about the growth rate or a pole. Both use maximum insertion. Cowan's §7.2, p. 9, predicts numerically, with a singularity of simple-pole type, and announces further work on the singularities of $`F`$,

```math
a_n\sim c\mu^n,\qquad
\mu=6.45786228759113\ldots,\quad c=0.0117703836286889\ldots .
```

The enclosures here agree with Cowan's digits on rounding. The proof below cuts a word at the mate of its first letter, rather than inserting the maximum. We use a scalar first-return series and certify its values by two vector inequalities. This avoids needing to approximate an infinite eigenvector or its derivative.

## 2. Blocks and heights (hand proof)

Cut just after the mate of the first letter $`x`$, obtaining a block $`xUx`$. Every letter of $`U`$ has both copies there, since one copy outside would cross the pair of $`x`$. Iterate on the suffix. Conversely such blocks concatenate without creating crossings if each interior is noncrossing and alphabets are disjoint.

At a boundary let $`M`$ be the largest used letter (initially zero), and $`h`$ the number of unused positive integers less than $`M`$. We can work with all positive integers available at the start, provided we require the path to end at height zero. Call a prefix safe if it has no 321 and every inversion bottom (the smaller, later member of a decreasing pair) is below every unused letter. Every block prefix of a valid finished word is safe, since all unused labels at most the final maximum must still appear. An unsafe inversion would force a triple. In extending a safe prefix, a triple with two old entries is impossible. A triple with one old entry exists exactly when the added segment contains a descent in the subsequence below $`M`$, since $`M`$ can be used as the first entry. These observations also explain why tracking the actual old labels is unnecessary.

Each new label costs $`z`$. When choosing $`j>0`$ new labels above a threshold with $`s`$ others skipped up to their maximum, the maximum must be selected and the remaining choices number

```math
g(j,s)=\binom{j+s-1}{s},\qquad
g(0,s)=[s=0],\qquad
\sum_{s\ge0}g(j,s)t^s=(1-t)^{-j}.
```

All parameters below are nonnegative integers. We specify the next height $`d`$ and weight including the multiplicity.

**A. Opening below the maximum.** If $`x<M`$, necessarily $`h>0`$ and $`x`$ is the smallest unused label. A smaller unused label occurs later and would complete a triple with $`M,x`$. Anything strictly between $`x`$ and $`M`$ inside would form a triple with $`M`$ and the closing $`x`$. All interior letters thus exceed $`M`$, and must be weakly increasing by the closing $`x`$. This gives adjacent pairs of $`j`$ selected labels above $`M`$, with $`s`$ skips.

```math
 d=h-1+s,\qquad z^{1+j}g(j,s).
```

Conversely the only new inversion bottom is possibly $`x`$, and no triple is formed. The old gaps other than $`x`$ persist.

**B. Opening above the maximum with no higher letter inside.** For $`x>M`$ let $`b\ge h`$ be the number of unused labels below $`x`$ just before opening it. This rank fixes $`x`$. The opening forces the lower letters inside to be weakly increasing. They must be the first $`i`$ unused labels, $`0\le i\le b`$, because omitting a smaller one would complete a triple with $`x`$ and a selected lower letter. Each appears as an adjacent pair. Conversely these choices create no triple and put all new inversion bottoms below the remaining alphabet.

```math
 d=b-i,\qquad z^{1+i}.
```

**C. Opening above the maximum with higher letters inside.** Use the same $`b`$ and choose $`j\ge1`$ labels above $`x`$ with $`s`$ skips. A higher letter followed by the closing $`x`$ makes it impossible for any lower label to remain in the suffix. Thus all $`b`$ lower labels occur inside, including all old gaps. The opening forces their subword to be weakly increasing, and the closing forces the higher subword to be weakly increasing. Write $`w_{bj}`$ for the number of noncrossing shuffles of these two lists of pairs.

```math
 d=s,\qquad z^{1+b+j}w_{bj}g(j,s).
```

Conversely there is no internal decreasing triple because two of its terms would lie in one increasing subword. A triple starting at the opening or ending at the closing would require a decrease among the lowers or among the highs, respectively. Both copies cannot participate in one strict triple. The subword below $`M`$ is weakly increasing, and every new inversion bottom is at most $`x`$, below every unused label. These checks include $`b=0`$.

In a shuffle the first pair of a given type cannot enclose any of its own type, by the prescribed order. It encloses a possibly empty initial segment of complete pairs of the other type by noncrossing, in their prescribed order. The remainder is a free shuffle of the remaining lists. Therefore

```math
 W(x,y)=\sum_{b,j\ge0} w_{bj}x^by^j
 =1+\frac{xW}{1-y}+\frac{yW}{1-x}
 =\frac1{1-x/(1-y)-y/(1-x)}.
```

For real $`0\le x,y<1`$ with positive denominator the geometric expansion converges to this expression.

All three transitions depend only on ranks and $`h`$. The checks of safety apply inductively. At the end of a finite path from zero to zero, all labels through its maximum have been used, hence precisely $`[n]`$ for total cost $`z^n`$. Conversely every word yields exactly one path with its choices of labels and shuffles. In particular at each fixed return size the count is finite despite infinite branching.

Let $`T_{hd}(z)`$ be the sum of the indicated transition weights times $`2^{h-d}`$. This scaling cancels on any path from zero to zero. Write $`P(z)`$ for the series of nonempty paths returning to zero for the first time. Cutting at every visit to zero gives the formal identity

```math
 F(z)=\frac1{1-P(z)}.
```

There are one-block returns of sizes 1 and 2 by B, so $`P`$ has nonnegative coefficients with both of those coefficients positive.

## 3. Transition bounds (hand proof)

Here $`z`$ is positive, at most $`0.155`$. The formulas for A and B hold for $`0<z<1/2`$, and (1) holds whenever $`W(X,y)`$ converges and $`X\ge z`$. Only the numerical choices of $`X`$ use $`z\le0.155`$. Write $`T=A+B+C`$ for the scaled contributions. With $`s=d-h+1`$,

```math
 A_{hd}=2^{h-d}\left(z[s=0]+\frac{z^2}{(1-z)^{s+1}}\right)
 \quad(h>0,\ s\ge0),\qquad
 B_{hd}=2^{h-d}\frac{z^{1+\max(h-d,0)}}{1-z}.
```

Elsewhere $`A_{hd}=0`$. Indeed, sum the negative binomial coefficients for $`j\ge1`$ in A. In B, $`b=d+i`$ so we sum over $`i\ge\max(h-d,0)`$. Summing rows gives

```math
 \sum_d A_{hd}=[h>0]\frac{2z}{1-2z},\qquad
 \sum_d B_{hd}=\frac{2z}{1-2z}-\frac{z(2z)^{h+1}}{(1-z)(1-2z)}.
```

For A use $`\sum_s2^{-s}g(j,s)=2^j`$. For B sum separately over $`d\ge h`$ and $`0\le d<h`$, giving $`z(2+\sum_{k=1}^h(2z)^k)/(1-z)`$.

For $`0\le t\le1`$, set $`y=z/(1-t/2)`$. The C row satisfies

```math
 C_h(t):=\sum_{d\ge0}C_{hd}t^d
 =z2^h\sum_{b\ge h} z^b\sum_{j\ge1} w_{bj}y^j
 \ \le\ z(2z/X)^h W(X,y).\qquad\text{(1)}
```

This sums the gap series and uses $`z^b\le X^b(z/X)^h`$ for $`X\ge z`$ where $`W`$ converges. Use $`X=0.35`$ at $`t=1`$, and $`X=0.41`$ at $`t=4/5`$. In both cases $`2z<X`$ and $`X/(1-y)+y/(1-X)<1`$ even at $`z=0.155`$, by substitution. Thus all row sums are finite and uniformly bounded.

**A comparison principle.** Let $`N\ge2`$, and let $`v`$ be a bounded positive vector on all heights, $`v_0=1`$. Suppose

```math
 (Tv)_h\le v_h\quad(h>0),\qquad (Tv)_0\le U .
```

Then $`P(z)\le U`$. Indeed start with a vector equal to one at zero and zero elsewhere. Repeatedly apply $`T`$ at positive indices, keeping the zero index fixed at one. The positive entries sum the scaled weights of first hits of zero within the allowed number of steps and stay bounded by $`v`$. Applying row zero once and taking the increasing limit proves the bound, with every rearrangement justified by nonnegativity.

Given this upper vector, for a lower bound take a nonnegative vector $`u`$ on $`0,\ldots,N-1`$, $`u_0=1`$, and write $`T_*`$ for the principal section on those indices. If

```math
 (T_*u)_h\ge u_h\quad(0<h<N),\qquad (T_*u)_0\ge L,
```

then $`P(z)\ge L`$. To see this, restrict $`T_*`$ further to positive indices to get $`Q`$. On these indices $`Qv\le v-T_{\cdot0}`$, which is strictly less than $`v`$ in each coordinate by B. Finiteness gives a common factor $`q<1`$ with $`Qv\le qv`$. Thus $`Q^ku`$ on positive indices tends to zero by comparison with a multiple of $`q^kv`$. Iterating $`u\le T_{\cdot0}+Qu`$ proves that the finite first-hit series dominates $`u`$ there. The full first-return sum dominates the finite one.

**Uniform verification beyond the section.** Extend $`v`$ by the constant $`\delta=10^{-19}`$ for $`d\ge N=210`$. Suppose $`e_d=(v_d-\delta)_+\le20(4/5)^d`$ for $`d<N`$. For every $`h\ge N`$,

```math
\begin{aligned}
(Tv)_h\le {}&
\delta\left(\frac{4z}{1-2z}+z(2z/0.35)^N W(0.35,2z)\right)\\
&+\frac{2z}{1-z} e_{N-1}+\frac z{1-z}\sum_{d<N}(2z)^{N-d} e_d\\
&+20z(2z/0.41)^N W(0.41,5z/3). 
\end{aligned}\qquad\text{(2)}
```

The first line bounds the constant part by row sums and (1). A can reach below $`N`$ only from $`N`$ to $`N-1`$, with weight $`2z/(1-z)`$. The B bound uses $`h\ge N>d`$. Finally weight the C columns by $`20(4/5)^d`$ and use (1). Both geometric powers in (1) decrease with $`h`$.

## 4. Four exact return estimates (hand derivation and exact computation)

Let

```math
 a=0.15485000383509474824221983174389360,\qquad
 b=a+2\cdot10^{-35},\qquad \epsilon=10^{-21}.
```

[certificate.py](certificate.py) evaluates bounds $`L_z\le P(z)\le U_z`$ at $`a-\epsilon,a,b,b+\epsilon`$. In [certificate.out](certificate.out) the two integers on each of the first four lines are $`S(L_z-1),S(U_z-1)`$ for $`S=10^{55}`$. In particular,

```math
 S(U_a-1)=-54641506253859959979261,\qquad
 S(L_b-1)=55089160559981720507261.
```

Here are details for reproducing and auditing the finite calculation.

**Entries and full row sums.** The routine `section` runs twice, rounding down or up to multiples of $`1/S`$. It uses §3 directly for A and B. For C it computes coefficients in $`u,t`$ after substituting

```math
 x=2zu,\qquad y=z/(1-t/2),\qquad
 L^*=\frac{xW}{1-y},\qquad U^*=\frac{yW}{1-x}.
```

Use $`L^*=xW+yL^*`$, $`U^*=yW+xU^*`$ and $`W=1+L^*+U^*`$. For any of these arrays let $`f_{id}=[u^it^d]f`$, and $`\widehat f_{id}=\sum_{k<d}2^{k-d} f_{ik}`$. Compute by increasing $`i`$, then increasing $`d`$, with negative indices zero and $`J=[i=d=0]`$. The resulting rules are

```math
\begin{aligned}
 (1-z)L^*_{id}&=2z W_{i-1,d}+z\widehat L^*_{id},\\
 (1-z)U^*_{id}&=z(J+L^*_{id}+\widehat W_{id})+2zU^*_{i-1,d},\\
 W_{id}&=J+L^*_{id}+U^*_{id}.
\end{aligned}
```

Update each hat by adding the current coefficient and halving. For a separate last column evaluate at $`t=1`$ throughout, so omit the hats, take $`J=[i=0]`$ and replace $`z`$ arising from $`y`$ by $`2z`$ (both left factors become $`1-2z`$). Factors from $`x`$ are unchanged. Thus the last column tracks the whole row, including all $`d\ge N`$.

For each $`i`$ remove the term $`(2z)^i`$ coming from $`x^i y^0`$. This affects only column zero and the total. Round the subtrahend in the opposite direction and clip negative lower estimates to zero. Denote the resulting exact row series by $`G_i(t)=[u^i]W(2zu,z/(1-t/2))-(2z)^i`$. Equation (1) gives

```math
 C_h(t)=zG_h(t)+\tfrac12 C_{h+1}(t).
```

Start at $`H=350`$. Use zero below and $`z(2z/0.35)^H W(0.35,2z)`$ above for the value of $`C_H(1)`$ and for each individual coefficient of $`C_H(t)`$, since they are nonnegative. Work backwards to zero. This bounds the full contribution from $`i\ge H`$ even in columns retained individually. Every step except the specified subtraction is monotone in all the approximate inputs, with exact positive denominators. Integer floor division and adding denominator minus one before division implement the directed roundings. No floating point is involved.

**Checking the vectors.** Write $`T^-,T^+`$ for the lower and upper entries of the section, and $`s_h^+`$ for the upper full row sum. For $`h<N`$ an upper bound for the omitted row mass is

```math
 t_h=s_h^+-\sum_{d<N}T^-_{hd}.
```

The routine `solve` produces candidate vectors by elimination. Its accuracy is immaterial. The routine `evaluate` checks directly, in integer units, $`u_0=v_0=1`$, $`u\ge0`$, $`v>0`$ and

```math
 \sum_{d<N}T^-_{hd}u_d\ge
 \begin{cases}u_h&h>0,\\L_z&h=0,\end{cases}
 \qquad
 \sum_{d<N}T^+_{hd}v_d+\delta t_h\le
 \begin{cases}v_h&h>0,\\U_z&h=0.\end{cases}
```

It also checks the envelope for $`e_d`$ and that (2) is strictly below $`\delta`$. The vector entries and $`\delta`$ in the code are scaled by $`S`$, so the products in the finite comparisons use scale $`S^2`$. This establishes both bounds by §3. In particular the first-return series converges at $`b+\epsilon`$ even though the unrestricted return series diverges there.

## 5. Dominant singularity and prefactor (hand proof with §4 inequalities)

The nonnegative power series $`P`$ is analytic for $`|z|<b+\epsilon`$ by convergence at the positive endpoint. It starts at zero, is strictly increasing on the positive interval with $`P'(z)\ge1`$, and satisfies $`P(a)<1<P(b)`$. There is a unique root $`\rho\in(a,b)`$ of $`P(\rho)=1`$. For $`|z|<\rho`$, $`|P(z)|\le P(|z|)<1`$. On $`|z|=\rho`$, equality in the triangle bound would require in particular that the linear and quadratic terms point in the same direction. Their coefficients are positive, forcing $`z=\rho`$. Hence $`F=1/(1-P)`$ has just one singularity on its circle of convergence and it is a simple pole.

By isolation of zeros and compactness there is an $`R`$ strictly between $`\rho`$ and $`b+\epsilon`$ such that the closed disk of radius $`R`$ contains no further zeros of $`1-P`$. Taylor expansion shows that

```math
 F(z)-\frac{c}{1-z/\rho},\qquad c=\frac1{\rho P'(\rho)},
```

is analytic on a neighborhood of this disk. Cauchy's coefficient bound proves the theorem with $`\mu=1/\rho`$.

Convexity of $`P`$ on the real interval follows term by term. Using the left and right secants, including convergence at the right endpoint, gives

```math
 0< m_-=\frac{L_a-U_{a-\epsilon}}{\epsilon}
 \ \le\ P'(\rho)\ \le\
 m_+=\frac{U_{b+\epsilon}-L_b}{\epsilon}.
```

The positivity and the outward decimal bounds on $`1/b,1/a`$ and $`1/(b m_+),1/(a m_-)`$ are checked exactly in the last lines of the certificate. This gives the displayed intervals for both constants.

**Further continuation (hand proof).** In fact $`F`$ is meromorphic on $`|z|<1/6`$. Fix $`0<r<1/6`$. For complex $`z`$ each entry is bounded by its value at $`|z|`$, since its coefficients are nonnegative. At $`X=2r`$ and $`y=2r`$ the denominator of $`W`$ is positive, so choose $`X>2r`$ nearby with the same property. The estimates of §3 at $`r`$ give a bound $`4r/(1-2r)+r(2r/X)^h W(X,2r)`$ for absolute row sums throughout $`|z|\le r`$. Its limit is strictly below one. Beyond a finite initial set the submatrix of transitions staying outside that set therefore has row sums at most $`q<1`$. Take the initial set to contain zero. Each entry of the finite matrix $`K`$ of first returns to this set is analytic inside the disk. Indeed the sum over excursions with $`k`$ consecutive outside-to-outside steps is bounded at $`r`$ by $`B^2 q^k`$ for a uniform row bound $`B`$, and the one-step returns are bounded too. Near zero $`F=[(I-K)^{-1}]_{00}`$ by concatenation and $`K(0)=0`$, giving meromorphic continuation by the determinant formula. The continuations agree on overlaps by uniqueness. This argument does not count the poles near $`1/6`$.


## 6. Parity and irrationality (hand proof)

In fact

```math
 a_{2m}\equiv0\ (m\ge1),\qquad a_{2m+1}\equiv a_m\pmod 2.
```

Reverse the word and replace each label $`x`$ by $`n+1-x`$. This involution preserves both avoidance conditions. It suffices to count fixed words modulo two.

**Even size.** Let $`n=2m`$. In a fixed word no arc can straddle the midpoint. Its reflected arc would also straddle it and, having equal length and a different label, would cross it. Thus the two labels $`m,m+1`$ occupy opposite halves. Interchanging them preserves reverse-complement symmetry and noncrossing.

A newly created decreasing triple would have to use both ranks in the original order $`m,m+1`$, since every other comparison is unchanged. In this order $`m`$ occupies the first half. If there were a preceding entry above $`m+1`$, its reflected partner would lie in the second half below $`m`$. The preceding entry, $`m`$ and that partner would already give a forbidden triple. By reflection there can be no entry below $`m`$ after $`m+1`$ either. The swap therefore pairs off all fixed words.

**Odd size.** For $`n=2m+1`$ put $`p=m+1`$. A fixed word has form $`A\,p\,B\,p\,A^*`$ where star denotes reverse-complement and $`B=B^*`$. Every entry of $`A`$ is below $`p`$, since a larger entry, the median and its reflected partner would give a triple. Thus $`A^*`$ lies above $`p`$. No pair can straddle an endpoint of $`B`$ without crossing the median pair, except a pair enclosing both endpoints, which is impossible because $`A,A^*`$ have disjoint alphabets. Thus each of the three segments uses complete pairs.

Inside $`B`$ the subwords below and above $`p`$ are weakly increasing by the two median entries. They use equally many labels by symmetry. If $`B`$ is nonempty, interchange the two types of positions, filling each type with its original label set in increasing pairs. This is a fixed-point-free involution. The matching stays unchanged because the successive pairs within either type stay together. The type sequence is invariant under reversal with exchange of types, and remains so after the operation. Filling in increasing order restores reverse-complement symmetry since the two label sets are complementary.

For avoidance, the middle block $`pBp`$ remains valid by the shuffle argument in §2. A triple with two terms in $`A`$ and one in the block depends only on its label set. A triple with one term in $`A`$ and two in the block would require a decrease among the lower labels there. The reflected arguments cover $`A^*`$. No decreasing triple can meet both outside segments because every entry on the left is smaller than every entry on the right. This verifies the involution in the whole word. For empty $`B`$, any valid $`A`$ on $`[m]`$ works, since the three alphabets increase from left to right. There are $`a_m`$ such words, proving the recurrence.

With $`a_0=1`$ this gives odd coefficients exactly at $`n=2^k-1`$, $`k\ge0`$. A rational series over the rationals would give an eventual linear recurrence with constant integer coefficients after clearing denominators. Divide out the common factor so some coefficient is odd. Modulo two, solve for the largest shift with odd coefficient. This makes the sequence eventually periodic by finiteness of the possible histories, impossible because the gaps between ones are unbounded and there are infinitely many ones. This proves irrationality over $`\mathbb Q(z)`$. It also rules out rationality over $`\mathbb C(z)`$, since any complex constant-coefficient recurrence on a tail would give a nonzero rational solution to the same linear system by taking a finite basis of its rational rows.

## 7. Testing algebraic and differential equations (hand proof and exact computation)

Eric Cowan proves in Theorem 7.1 that $`F`$ satisfies no algebraic equation of bidegree at most (20,20), (10,40) or (40,10), and that the coefficients satisfy no recurrence valid for all $`n\ge0`$ in four explicit windows, among them constant coefficients of order at most 200. Cowan conjectures (Conjecture 1.1) that $`F`$ is not D-finite. §6 excludes constant-coefficient recurrences of every order, including those valid only from some point on. The conjecture remains open here. It is stronger than irrationality, since every rational function is D-finite.

The following are exclusions for nonzero integer polynomials vanishing at **either** $`\rho`$ **or** $`\mu`$. Degree and height (largest absolute coefficient) are simultaneous upper bounds. Each column is one exclusion.

| Degree | 1 | 2 | 3 | 4 | 5 | 6 | 8 | 10 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Height | 45093288870547297 | 83778218719 | 80618898 | 1734087 | 104066 | 11179 | 940 | 157 | 42 |

It suffices to test $`\rho`$, by reversing coefficients. Put $`r=(a+b)/2`$, $`K=10^{34}`$ and $`n_i`$ the nearest integer to $`Kr^i`$ for $`0\le i\le d`$. Since $`|\rho-r|<10^{-35}`$ and $`i x^{i-1}\le1`$ on $`[0,1/2]`$ for $`i\ge1`$, we have $`|n_i-K\rho^i|\le3/5`$ with zero error for $`i=0`$. If $`\sum c_i\rho^i=0`$ with height at most $`H_0`$, the vector

```math
 (c_0,\ldots,c_d,\sum c_i n_i)
```

has squared norm at most $`(d+1+9d^2/25)H_0^2`$. Consider the lattice of all such graph vectors with unrestricted integer coefficients. Its standard basis has Gram matrix $`I+nn^{\mathsf T}`$, of determinant $`1+\sum n_i^2`$ by its action on $`n`$ and the orthogonal complement.

[relations.py](relations.py) uses basis reduction to find short vectors, then independently verifies that all rows lie in the lattice and that the product of their rational Gram–Schmidt squared lengths equals the given determinant. Thus the rows are a basis, since a sublattice of index $`k`$ multiplies the determinant by $`k^2`$ by change of basis. Every nonzero lattice vector has squared norm at least the smallest of those squared lengths, by projection onto the last orthogonalized row used with nonzero coefficient. The program checks that this minimum strictly exceeds the above upper bound for each [reported height](relations.out). The verification needs no quality guarantee for the reduction algorithm.

For any linear differential equation over $`\mathbb Q(z)`$ satisfied by $`F`$, clear denominators and normalize to integer polynomials. Its highest derivative coefficient must vanish at $`\rho`$, because at the simple pole the highest derivative alone has the largest pole order. Thus the same exclusions apply to that leading polynomial at **any** differential order. In particular transcendence of $`\mu`$ would imply non-D-finiteness. Since $`F`$ has rational coefficients, an equation over $`\mathbb C(z)`$ yields one over $`\mathbb Q(z)`$, by the same basis argument as in §6. The table gives only finite restrictions. Irrationality also leaves open algebraic functions of degree greater than one.

## 8. Independent checks (exact computations outside Lean)

Run `sh check.sh` here. The scripts use only the Python standard library. [brute.py](brute.py) appends any label used fewer than twice and prunes only a strict triple or alternating quadruple ending at the appended label. For a closing $`x`$ a new crossing is exactly a label occurring both before the first $`x`$ and between the copies. This tests the raw definitions and uses no matching grammar. The [counts](brute.out) for $`0\le n\le6`$ are $`1,1,4,19,96,510,2814`$.

[blocks.py](blocks.py) implements §2 on a finite remaining alphabet of size $`n`$. A uses $`j+s\le n-h`$, B and C use $`h\le b<n`$, and C additionally requires $`j+s\le n-b-1`$. The base case with zero labels remaining has height zero. The program compares with the direct counts and with all 16 positive sizes in Cowan's Table 1, p. 8. [symmetry.py](symmetry.py) independently checks the two pairings on the fixed words through size six, including the unpaired words in odd sizes. These tests support the hand proofs. Only the §4 and §7 arithmetic is needed for the corresponding numerical conclusions. Nothing was kernel-checked.

The referee proved both enclosures again with separate programs, a different scaling and different cut-offs. The result, printed in [audit/cert_tight.out](audit/cert_tight.out), is

```math
\begin{aligned}
6.457862287591128550130933221016753293460379&<\mu<6.457862287591128550130933221016753293460463,\\
0.011770383628688851489544&<c<0.011770383628688851489566.
\end{aligned}
```

It rests on the same comparison principle (§3), which the referee checked by hand.


