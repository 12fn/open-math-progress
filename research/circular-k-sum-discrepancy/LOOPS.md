# Sharper bounds from three-step and two-step rises

**Hand proof.** What was known before is listed for each part in the [README](README.md#the-families) and derived in [KNOWN-CASES.md](KNOWN-CASES.md). Use the notation of [PROOF.md](PROOF.md), Sections 1–2. Write

```math
 n=2dt+c,\qquad d\ge1,\qquad 1\le c<2t .
```

Coprimality excludes $`c=0,t`$. The rounded lower bound is $`B=d+1`$ for odd $`n`$ with $`c>1`$, $`B=d`$ for odd $`n`$ with $`c=1`$, and $`B=d+1/2`$ or $`d+3/2`$ for even $`n`$ according as $`c\le t+1`$ or $`c>t+1`$.

1. If $`c<t`$, then $`D=B`$ for odd $`n`$ and $`D\le B+1`$ for even $`n`$. If $`n`$ is odd and $`c=1`$, then $`k=2d`$ is even and $`n=tk+1`$, so $`D=d`$ is Corollary 12 of Anstee, Ferguson and Griggs. The construction below gives only $`d+1`$ there. For odd $`n`$ it is used with $`c>1`$.
2. If $`c>t`$ and $`d\ge2`$, then $`D\le d+2`$ for odd $`n`$ and $`D\le d+3/2`$ for even $`n`$. In particular this proves equality for even $`n`$ when $`c>t+1`$ and $`d\ge2`$.
3. For $`n\equiv\pm1\pmod k`$ the answer is $`B`$ for either parity.

The first two results together give $`D\le B+1`$ outside $`3t<n<4t`$. The new analysis uses the permutation shape in [Anstee, Ferguson and Griggs, Theorem 13, pp. 13–15](https://people.math.sc.edu/griggs/disc.pdf#page=15). The authors rise by threes, then by twos, then descend through unused labels. In parts 1–2 the length of the first run is chosen from the inverse step. Part 3 is particularly close to the authors' construction. Their stated estimates in Theorem 13 are $`k+6`$ in general and $`k/2+9`$ eventually for fixed odd $`k`$. [Higashitani and Kurimoto, Theorem 1.1](https://arxiv.org/abs/1801.00416) already give the sharp one-sided answer for the two residues of part 3. That statement controls the maximum sum. We must also control the minimum in the same permutation. In part 3 the case of even $`k`$, the case $`k=3`$, odd multiples of 3 with even $`n`$, $`n=2k+1`$ and $`n=k^2+1`$ were known or follow quickly from earlier theorems.

## A. An explicit deviation word for parts 1–2

In both parts $`c<dt`$. Use zero-based labels and let $`P`$ list the multiples of three from 0 up to but excluding $`3c`$, then every second integer from $`3c`$ below $`n`$, then the unused integers in decreasing order. Its maximum $`n-1`$ occurs at index $`dt`$. Put $`\Delta_i=P_{i+1}-P_i`$ cyclically. Directly from the list,

```math
\Delta_i=
\begin{cases}
 2+[i<c]-[i=dt-1], & 0\le i<dt,\\
 -2+[i\ge 2dt-c,\ i-(2dt-c)\text{ even}]+[i=n-1],&dt\le i<n .
\end{cases}
```

Brackets are indicators. Indeed the rising list ends at $`n-2`$, and the final $`2c`$ unused values are $`3c-1,3c-2,3c-4,3c-5,\ldots,2,1`$. The return from 1 to 0 accounts for the last indicator.

We construct a circular word $`H`$ with $`H_{i+t}-H_i=\Delta_i`$. For $`0\le r<t`$ define

```math
 E_r=\begin{cases}0&c\text{ odd},\\ -(-1)^r/2&c\text{ even},\end{cases}
 \qquad
 F_r=\#\{s\in[-c,0)\cap\mathbb Z:s\equiv r\bmod t,\ s+c\text{ even}\}.
```

Start with $`H_r=-d+E_r-F_r+[r=t-1]`$ and propagate $`H_{i+t}=H_i+\Delta_i`$ for $`i=0,\ldots,n-1`$ in order, initially without wrapping indices.

**Consistency at the join.** Fix $`0\le r<t`$, put $`l=\lfloor(c+r)/t\rfloor`$ and $`v=c+r-lt`$. The chain ending at $`n+r`$ starts at $`v`$. Among its $`2d+l`$ increments the first $`d`$ contribute baseline $`+2`$ each, the rest baseline $`-2`$ each. There are exactly $`l`$ bonuses from indices below $`c`$, since those indices are $`c+r-jt`$ for $`1\le j\le l`$. The decrement at $`dt-1`$ cancels the initial last-residue indicator. Bonuses in $`[2dt-c,2dt)`$ cancel $`-F_v`$. In $`[2dt,n)`$ the indices in this chain are $`n+r-jt`$ for $`1\le j\le l`$, contributing a bonus when $`r-jt`$ is even. The final exceptional increment contributes $`[r=t-1]`$. Hence

```math
 H_{n+r}=-d+E_v-\#\{1\le j\le l:r-jt\text{ odd}\}+[r=t-1].
```

Now $`F_r`$ counts precisely the $`j`$ in this same range for which $`r-jt+c`$ is even. For odd $`c`$ the two counts agree. For even $`c`$, $`t`$ is odd and the counts are complementary. If $`l`$ is even they agree and $`E_v=E_r`$. If $`l`$ is odd the odd count minus the even count is $`(-1)^r=E_v-E_r`$. In all cases $`H_{n+r}=H_r`$.

**Normalization.** The first $`t`$ entries sum to

```math
 -dt+\sum_r E_r-\lceil c/2\rceil+1=-(n-1)/2,
```

since the sum of the $`E_r`$ is zero for odd $`c`$ and $`-1/2`$ for even $`c`$. The $`t`$-sums have differences $`\Delta_i`$, so they are exactly $`P_i-(n-1)/2`$. Section 2 of PROOF.md converts this word to a permutation, explicitly $`1+P_{it\bmod n}`$.

**Extrema.** The increments are positive before $`dt`$ and negative thereafter. In the cyclic order of stride $`t`$, any minimum therefore lies at some $`r<t`$ and any maximum at $`dt+r`$ with $`r<t`$. Put $`A_r=\#\{i\in[0,c)\cap\mathbb Z:i\equiv r\bmod t\}`$. The two sets of values are

```math
 H_r=-d+E_r-F_r+[r=t-1],\qquad
 H_{dt+r}=d+E_r+A_r-F_r .
```

When $`c<t`$, both counts are at most one. For $`t<c<2t`$ they are at most two, giving the stated odd-size bounds, that is $`d+1`$ for $`c<t`$ and $`d+2`$ for $`c>t`$. For even $`c`$ the progression step $`t`$ is odd, so $`F_r\le1`$ still. If $`A_r=2`$ and $`r`$ is even then $`E_r=-1/2`$. If $`A_r=2`$ and $`r`$ is odd, $`s=r-t`$ contributes to $`F_r`$. In both cases $`E_r+A_r-F_r\le3/2`$. This proves parts 1 and 2.

## B. The residues one away from a multiple

The even $`k`$ case is Corollary 12 of Anstee, Ferguson and Griggs. For $`k=3`$ their Theorems 4 and 11 with parity suffice. For odd $`k=2l+3\ge5`$ write $`n=kt+\delta`$, $`\delta=\pm1`$, so $`b=1`$. When $`\delta=-1`$, part 1 already gives equality for odd size. The following direct count works for both signs and both parities.

Use the same increasing then decreasing list $`P`$, now with $`t`$ replacing $`c`$ in the definition of the list. Put $`N=kt`$ and $`u=(l+1)t`$. The maximum occurs at $`u`$ for the plus sign and at $`u-1`$ for the minus sign. The permutation $`1+P_{it\bmod n}`$ has deviations

```math
 S_i=\sum_{j=0}^{k-1}P_{i+jt}-k(n-1)/2,\qquad
 S_{i+t}-S_i=P_{i-\delta}-P_i,
```

where $`i`$ now ranges over loop indices. Let $`e(r)`$ be half the number of odd members of $`r,t-r`$, counting multiplicities. It is $`1/2`$ for odd $`t`$, and either 0 or 1 for even $`t`$.

For the plus sign, the stride differences are negative for $`1\le i\le u`$ and positive elsewhere. Therefore maxima are among $`S_r`$, $`1\le r\le t`$, and minima among $`S_{u+r}`$ in the same range. Direct summation gives

```math
 S_r=l+2-e(r),\qquad S_{u+r}=S_r-k.
```

Indeed the term at $`r`$ is $`3r`$. Pair indices $`r+jt`$ and $`r+(j+l)t`$ for $`1\le j\le l`$. Their entries are $`(2j+1)t+2r`$ and $`N+1-2((j-1)t+r)`$, adding to $`(k+3)t+1`$. The last two entries are $`1+\lfloor3(2t-r)/2\rfloor`$ and $`1+\lfloor3(t-r)/2\rfloor`$ from the unused nonmultiples of three. The stride differences from $`r`$ to $`u+r`$ sum to $`-3-2l`$.

For the minus sign, stride differences are positive from 0 through $`u-2`$ and negative elsewhere. Minima are among $`S_r`$ for $`0\le r<t`$, maxima among $`S_{u-1},\ldots,S_{u+t-2}`$. Here

```math
 S_r=-l-1-e(r)+[r=t-1].
```

In fact the first term is $`3r`$. The same pairing now adds to $`(k+3)t-3`$ per pair since the descending entries are $`N-3-2((j-1)t+r)`$. This includes the first unused nonmultiple $`3t-1`$ at the boundary. The final entries are $`1+\lfloor3(2t-2-r)/2\rfloor`$ and $`1+\lfloor3(t-2-r)/2\rfloor`$. At $`r=t-1`$ replace the latter formal value $`-1`$ by $`P_0=0`$. The stride differences give $`S_{u+r}=S_r+k`$ for $`0\le r\le t-2`$ and $`S_{u-1}=S_{t-1}+k-2`$.

All extrema have absolute value at most $`l+2`$ for even $`t`$ and $`l+3/2`$ for odd $`t`$. These equal the rounded Theorem 11 bound. This proof in particular subsumes the folded example $`n=4k-1`$.
