# Proofs: throughput in the cafeteria process

*AI-generated, read by one AI referee, no human review. The referee found no error in a proof step. The [front page](README.md) says what is proved in Lean and what only here.*

We use the saturated model of [Weber and Weiss (1994)](https://doi.org/10.1287/opre.42.5.895), §§1.3, 3–6. Stations are numbered in order of travel. Customer $`i`$ has one unit of work at $`s_i`$ and zero elsewhere. Movement takes zero time, there is no waiting space between stations, and a customer who cannot move on occupies the current station. Nobody overtakes. We start empty with an infinite supply at the entrance. The two questions use different rules for the sequence of requests: independent random requests in section 2, one repeated word in section 3.

## 1. A pathwise clock

Write $`D_i(j)`$ for the time customer $`i`$ leaves station $`j`$, starting both indices at one. Put $`D_0(j)=0`$, extend each row constantly beyond station $`M`$, and put $`T_i=D_i(M)`$. For $`k=s_i`$,

```math
D_i(j)=
 \begin{cases}
 D_{i-1}(j+1) & j<k,\\
 \max\{D_{i-1}(j+1),D_{i-1}(k)+1\}&j\ge k .
 \end{cases}\qquad\text{(1)}
```

Indeed, the customer enters station 1 as soon as its predecessor leaves it. At a station the customer must finish the local work and wait until the predecessor frees the next station. Before $`k`$ all work is zero, so induction using the nondecreasing previous row gives the first line. Service starts at $`D_{i-1}(k)`$, also when $`k=1`$. After service the largest downstream release encountered so far suffices. At the exit the preceding customer's departure is already a lower bound. This proves (1), including the constant extension.

The row increments from station 2 onward are zero or one. Indeed, before and after the service position this follows by induction from (1), and at the service position the two bounds are at most one above the service start. The same holds for the time spent at station 1 measured from entrance. Also

```math
T_i-T_{i-1}=\mathbf1\{D_{i-1}(k)=T_{i-1}\}.\qquad\text{(2)}
```

For a nonempty previous row this means its last unit stop is at or before $`k`$, exactly the last-stop rule on p. 902.

**Chain identity.** The shifted coordinates used here, customer number plus station number, were used before for buffet lines by [Zixuan He](https://doi.org/10.5281/zenodo.25215449) (15 December 2026), see [PRIOR_WORK.md](PRIOR_WORK.md). For every word, $`T_n`$ is the length of a longest strictly increasing subsequence of

```math
x_i=i+s_i,\qquad 1\le i\le n .
```

To see this let $`P_i(x)`$ be the maximum length using the first $`i`$ entries with all keys strictly below $`x`$. The empty chain is allowed. If $`x_i\ge x`$, the old value persists. Otherwise the new value is
$`\max\{P_{i-1}(x),1+P_{i-1}(x_i)\}`$, according as the last entry is omitted or used. Thus induction in (1) gives

```math
D_i(j)=P_i(i+j+1).
```

In particular all keys of the prefix count at $`j=M`$. Ties cannot extend a chain.

Equivalently, the differences of this cumulative profile mark the least possible final keys at successive positive lengths. Those keys strictly increase with length by deleting the last element of a witnessing subsequence. Insertion of $`x_i`$ replaces the first such key at least $`x_i`$, or appends if there is none, by the same recurrence. Keys at most $`i`$ can never be replaced by later insertions. Their count is $`P_i(i+1)=P_{i-1}(i+1)=D_{i-1}(1)`$ for $`i\ge1`$, precisely the entrance time. The remaining keys mark the unit stops of customer $`i`$ shifted by $`i`$. This accounts for the expired entries in the particle description on p. 904. The total chain length counts departure time exactly.

In particular $`n/M\le T_n\le n`$, since customers using any one station form a chain. If $`T_n/n\to d`$, throughput is $`1/d`$. Indeed the departure count $`N(t)`$ satisfies $`T_{N(t)}\le t<T_{N(t)+1}`$, and the bounds imply finiteness and divergence of the count. This inversion allows simultaneous departures.

## 2. Independent requests

### The stationary calculation

For three stations take probabilities $`(p,q,r)`$ with sum one. Keep the increments at stations 2 and 3 in order $`00,10,01,11`$. From (1), the successor states for requests 1, 2 and 3, respectively, are

```math
\begin{array}{c|ccc|c}
 &1&2&3&\mathbb E[\Delta T\mid\text{state}]\\\hline
00&00&10&01&1\\
10&00&10&01&q+r\\
01&00&10&11&r\\
11&10&10&11&r
\end{array}
```

where the last column uses (2). This recovers §4's matrix

```math
A=\begin{pmatrix}p&q&r&0\\p&q&r&0\\p&q&0&r\\0&p+q&0&r\end{pmatrix}.
```

For a stationary row $`(a,b,c,d)`$, adding the last two balance equations gives $`c+d=r`$. Hence

```math
d=r^2,\quad c=r(1-r),\quad a=p(1-r^2),\quad b=1-r-a .
```

These entries are nonnegative, since $`b=(1-r)(1-p(1+r))`$ and $`p\le1-r`$. They sum to one and satisfy the first, third and fourth equations, hence also the second. This proves existence and uniqueness even on the boundary.

For completeness, the state after any three requests is independent of the starting state as a function of those requests. After one request the second bit is the indicator of service at 3. After two the event of state 11 is exactly that both requests were 3. At step three, request 1 tests only that event, 2 resets to 10, and 3 tests only the second bit. Thus from step four onward each increment is the same function of four consecutive independent requests. Its law agrees with that from a stationary start. The strong law on each of the four residue classes, which use disjoint blocks within a class, proves almost sure convergence to the stationary mean. Therefore

```math
\Lambda^{-1}=a+(q+r)b+r(c+d)
 =1-pq-pr-qr-p^2r^2.\qquad\text{(3)}
```

This formula is due to Weber and Weiss, §3, Proposition 2, p. 900, who obtained it via the probability of simultaneous departure.

### The midpoint

Let $`P_i=(i,1,14-i)/15`$ for $`i=1,2,3`$. Here are the exact data. In the middle column divide the integer vector by its sum.

| Load | Stationary weights | Throughput |
|---|---|---|
| $`P_1`$ | (56,394,390,2535) | 50625/44381 |
| $`P_2`$ | (6,19,20,80) | 1875/1537 |
| $`P_3`$ | (104,196,220,605) | 625/481 |
| (1,1,1)/3 | (8,10,6,3) | 81/53 |

Explicitly, for integer weights $`(u,v,w)`$ of sum $`h`$ the numerator before reduction is $`h^4`$, the denominator $`h^4-h^2(uv+uw+vw)-u^2w^2`$. All denominators are positive by the clock bound. Direct subtraction gives

```math
\Lambda(P_1)+\Lambda(P_3)-2\Lambda(P_2)
 =\frac{8180000}{32810740157}>0 .
```

Since $`2P_2=P_1+P_3`$, concavity fails in the interior.

### Which line lengths fail?

This occurs for every $`M\ge3`$. Appending stations with zero probabilities preserves every key, so it preserves throughput. To see that the witnesses can also be moved into the interior, consider any i.i.d. law on $`M`$ stations. A run of $`M`$ identical requests at a fixed station of positive probability resets the stop state. Indeed, under the shift and replacement rule of Weber and Weiss (§6, p. 904) a step at $`k`$ shifts stops left, removes the first shifted stop at or above $`k`$ if present and inserts $`k`$. After $`M`$ such steps all original stops have expired or been removed, and new stops shifted below $`k`$ have survived until expiration. This rule follows also from the profile above. Disjoint blocks of length $`M`$ give independent trials for the reset. Between successful block ends the pairs of elapsed time and number of customers are i.i.d. with finite means, by independence of future blocks and the fixed reset state. The first block run is negligible. The strong law for sums at reset epochs and monotonicity between consecutive epochs give a deterministic limit for $`T_n/n`$ (successive epoch indices have ratio tending to one).

Couple two request laws independently across customers with mismatch probability equal to total variation, by matching the common mass first. Changing one key changes the longest length by at most one, by deleting that position. The strong law therefore bounds the difference of limiting times per customer by total variation. Reciprocation is continuous since the times are at least $`1/M`$. Mixing all three padded witnesses with the same sufficiently small positive fraction of the uniform law preserves both the midpoint and the strict violation.

At $`M=1`$ throughput is constant. At $`M=2`$ take $`r=0`$ in (3), using the same padding argument. With $`p=x`$, throughput is $`(1-x+x^2)^{-1}`$, whose second derivative is $`-6x(1-x)/(1-x+x^2)^3`$. Thus these two line lengths are concave.

### The sign along every three-station end-to-end transfer

Fix $`a=p+r=1-q>0`$, vary $`p`$ with $`r=a-p`$, and write $`z=pr`$, $`D=1-a+a^2-z-z^2`$. By (3), $`D=1/\Lambda>0`$. Differentiating using $`(z')^2=a^2-4z`$ and $`z''=-2`$ gives

```math
\frac{D^3}{2}\frac{d^2\Lambda}{dp^2}
 =F_a(z)=(1+2z)^2(a^2-4z)+D(a^2-1-6z).
```

For $`0\le z\le a^2/4`$,

```math
F_a'(z)=(1+2z)(3a^2-3-18z)-6D<0 .
```

At the center $`F_a(a^2/4)<0`$. At the edge it is $`G(a)=a^2-(1-a+a^2)(1-a^2)`$. There is a unique root $`a_*\in(0,1)`$ because $`G(0)=-1,G(1)=1`$ and
$`G'=2a(1-a+a^2)+1+(2a-1)a^2>0`$ on that interval.
For $`a\le a_*`$ curvature is negative throughout the open slice. For $`a>a_*`$, let $`z_*`$ be the unique zero of $`F_a`$ in $`(0,a^2/4)`$. Curvature is positive for $`pr<z_*`$, zero at equality, and negative for $`pr>z_*`$. The two inflection points are $`p=(a\pm\sqrt{a^2-4z_*})/2`$. The degenerate slice $`a=0`$ is a point.

## 3. Repeating a fixed word

Let the period have length $`N\ge1`$. Its phases are residues of indices modulo $`N`$. A whole period need not be a shortest period. For the original question $`N=M`$ and each label occurs exactly once.

**Existence of the rate.** Splitting a chain after $`uN`$ customers shows
$`T_{(u+v)N}\le T_{uN}+T_{vN}`$, since the last block is a copy with keys translated by $`uN`$. Hence $`T_{qN}/q`$ converges to its infimum over positive integers $`q`$. Indeed for fixed $`b\ge1`$, write $`q=hb+r`$ with $`0\le r<b`$, bound the numerator by $`hT_{bN}+bN`$, and take the upper limit and then the infimum over $`b`$. Write $`d`$ for this limit in time units per period. Choosing a single phase every period gives $`d\ge1`$. Between period ends there are at most $`N`$ further increments of size at most one, so $`T_n/n\to d/N`$ and throughput is $`N/d`$. Cyclic rotations preserve this limit. Dropping a fixed prefix costs at most its length in the chain, and shifting customer numbers translates all retained keys equally.

### A bound for a segment that returns to its starting phase

Consider a chain with selected indices $`t_0<t_1<\cdots`$. If some phase repeats, take the earliest repeat and the segment from its previous occurrence to that repeat. Renumber just this segment $`t_0,\ldots,t_\ell`$ and let $`v_i=s_{t_i}`$. Then $`t_\ell-t_0=kN`$ for some positive integer $`k`$, $`v_\ell=v_0`$, and the first $`\ell`$ phases are distinct. In particular $`1\le\ell\le N`$. Strict increase in both coordinates gives

```math
t_{i+1}-t_i\ge 1+(v_i-v_{i+1})_+ .
```

The sum of downward jumps around a closed walk is at least its range $`w=\max_i v_i-\min_i v_i`$, by following the walk from a maximum to a minimum, wrapping if necessary. Thus

```math
kN\ge\ell+w .\qquad\text{(4)}
```

This includes a one-phase loop with $`w=0`$.

**Removal and end effects.** Delete the $`\ell`$ entries from $`t_0`$ through $`t_{\ell-1}`$ and translate the suffix starting at $`t_\ell`$ back by $`kN`$. All suffix keys decrease by the same amount, and the first becomes the old key at $`t_0`$. This is a valid chain on a prefix shorter by $`kN`$. Repeat until at most $`N`$ entries of distinct phases remain. Consequently if every such segment has $`\ell\le kC`$, then

```math
T_n\le C n/N + N .\qquad\text{(5)}
```

Indeed the sum of the removed index spans is at most $`n`$, and the terminal remainder contributes at most $`N`$. No selection at either endpoint of the prefix is required.

### The permutation theorem

When $`N=M`$ and the word is a permutation, the $`\ell`$ distinct phases carry distinct integer labels, so $`w\ge\ell-1`$. By (4),

```math
2\ell\le kM+1.
```

For even $`M`$ the left side is even and the right side odd, giving $`2\ell\le kM`$. For odd $`M`$, use $`kM+1\le k(M+1)`$. In either case (5) gives $`d\le C=\lceil M/2\rceil`$.

Repeat $`1,2,\ldots,M`$ in **temporal order**. Select the first $`C`$ customers of every period. Within periods their keys strictly increase, and the jump in key across periods is $`M+2-2C\ge1`$. Hence $`T_{qM}\ge qC`$, proving equality in the limit, also for $`M=1`$. The minimum throughput is

```math
\boxed{M/\lceil M/2\rceil=
 \begin{cases}2&M\text{ even},\\2M/(M+1)&M\text{ odd}.\end{cases}}
```

For the reverse temporal order all keys in a period are equal. The time per period is then one and the throughput is $`M`$, the maximum. This resolves the directional ambiguity on p. 897. The ascending word and its rate were already given there. The comparison with all competing permutations is the step at issue.

### Extension to any fixed multiplicities

Prescribe nonnegative counts $`n_j`$ of the station labels, with $`N=\sum_{j=1}^M n_j>0`$. Over all orders of that multiset repeated forever, the **largest time per period** is the integer

```math
C=\max_{1\le a\le b\le M}
      \min\left\{\sum_{j=a}^b n_j,\ N-(b-a)\right\}.\qquad\text{(6)}
```

In particular the minimum throughput is $`N/C`$, achieved by the nondecreasing order. Formula (6) assigns at least one by using a singleton of positive count and at most $`N`$.

For the upper bound suppose a removed segment had $`\ell>kC`$. Then $`C<N`$, and (4) implies $`w+1\le k(N-C)`$. Partition the integer interval spanned by the selected labels into at most $`k`$ consecutive intervals of at most $`N-C`$ integers each. One contains at least $`C+1`$ of the first $`\ell`$ labels counted with multiplicity. Their phases are distinct, so the prescribed counts in that interval sum to at least $`C+1`$. Its width is at most $`N-C-1`$, contradicting (6). Thus (5) applies.

For the matching construction choose a maximizing interval. In the sorted period its labels occupy consecutive positions. Select $`C`$ consecutive positions there and repeat this selection. The rise in indices across the seam is $`N-C+1`$, and the drop in labels is at most $`b-a\le N-C`$. All keys strictly increase, proving the lower bound on time. For equal counts $`r`$ the expression reduces to $`\max_{1\le h\le M}\min(rh,rM-h+1)`$. When $`r\ge M-1`$, $`h=M`$ gives $`rM-M+1`$, and all smaller $`h`$ give at most $`r(M-1)\le rM-M+1`$. This is the rate of the longer-cycle example that Weber and Weiss give in §1.3, p. 897. The theorem adds that no other order with those counts is slower. It assumes one fixed repeating word throughout. If the order may change from period to period, slower schedules exist, see [changing orders and loads](changing-orders-and-loads.md).

### A criterion for ties

For a given word with the prescribed counts, equality $`d=C`$ holds exactly when some chain returns to its starting phase with $`\ell=kC`$ edges over $`kN`$ indices, with the first $`\ell`$ phases distinct. Indeed such a segment can be concatenated with translations of itself by $`kN`$, identifying adjacent endpoints. This gives the requisite limiting lower bound. Conversely, if no such segment exists then all removable segments have $`\ell/k<C`$. These ratios have a uniform gap below $`C`$. For $`k>2N`$ they are at most $`1/2`$, and for $`k\le 2N`$ only finitely many pairs of positive integers are possible. Applying the deletion proof with the strictly smaller common bound gives $`d<C`$.

For a permutation, $`\ell\le M`$ therefore limits a witness to one period for odd $`M`$, and at most two for even $`M`$. A one-period witness for odd $`M`$ has $`\ell=(M+1)/2`$, so (4) forces the labels to be consecutive as a set and every gap inequality to be tight. This criterion does not assert uniqueness.

## 4. Verification of the finite data

For loads, the verifier uses the local physical recurrence. At station $`j`$, take the time of entry plus the service indicator and the time the predecessor frees station $`j+1`$, and keep their maximum. For the last station it suffices to use the predecessor's exit. Subtracting the previous departure from station 1 from every time leaves the same increments. This reconstructs all transitions without importing a matrix. For each integer weight vector it checks inflow equals mass times total request weight, the two formulas for mean time, the cleared polynomial, and the midpoint inequality.

For the auxiliary permutation counts, normalize each row of departures by subtracting its last entry. These shapes are determined by $`M-1`$ binary increments. The recurrence commutes with adding a constant, so a repeated shape at period boundaries certifies the exact time per period by the difference of exit times divided by the number of intervening periods. The checker anchors the first station by rotation, proved legitimate above. Each orbit has $`M`$ members because labels are distinct. A second program, `checks/reproduce.py`, uses bit masks and counts all rotations separately. A third, `checks/count_minimizers.c`, follows the departure times in C and extends the counts, see [CONJECTURES.md](CONJECTURES.md).

| $`M`$ | Largest time per period | Permutations attaining it, rotations counted |
|---:|---:|---:|
| 2 | 1 | 2 |
| 3 | 2 | 3 |
| 4 | 2 | 20 |
| 5 | 3 | 40 |
| 6 | 3 | 462 |
| 7 | 4 | 539 |
| 8 | 4 | 13176 |
| 9 | 5 | 7857 |

None of the asymptotic bounds requires enumeration.
