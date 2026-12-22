# Changing orders, and what survives of the concavity conjecture

> **Checking status (22 December 2026): AI-generated, no human review.** Everything on this page was written by the AI referee (Anthropic Claude) of the [main result](README.md), and checked by one more AI session (also Claude), which went through the proofs line by line, wrote its own test programs and prepared this page. It found no error, and neither did a second AI referee, who read the finished page. Nothing here is in Lean. The search for earlier work was short, see [below](#credit-and-search).

**The answers.** If the order of the stations may change from cycle to cycle, the least throughput is $`3M/(2M+1)`$ for odd $`M`$ and $`3/2`$ for even $`M\ge6`$. This is worse than repeating the ascending order. As for the loads, a weaker property than concavity, quasi-concavity, holds for up to three stations and fails from four stations on.

The model and notation are those of [proof.md](proof.md): $`T_n`$ is the departure time of customer $`n`$, and it equals the length of the longest *chain*, a set of customers along which $`i+s_i`$ strictly increases. Here $`i`$ is the customer's number and $`s_i`$ the station that serves them.

## A. The order may change from cycle to cycle

Cut the customers into consecutive blocks of $`M`$. In each block every station is requested exactly once. The order may differ from block to block, and need not follow any period.

**Theorem A.** Over all such schedules the least long-run throughput is $`M/\tau`$, and it is attained. Here $`\tau`$ is the largest long-run time per block:

| $`M`$ | $`\tau`$ | least throughput | repeating the ascending order |
|---|---|---|---|
| 2 | $`3/2`$ | $`4/3`$ | 2 |
| 4 | $`11/4`$ | $`16/11`$ | 2 |
| odd, $`M\ge3`$ | $`(2M+1)/3`$ | $`3M/(2M+1)`$ | $`2M/(M+1)`$ |
| even, $`M\ge6`$ | $`2M/3`$ | $`3/2`$ | 2 |

For every $`M\ge2`$ the third column is strictly below the fourth. If a schedule has no limiting throughput, the bound holds for its lower limit. For $`M=1`$ there is only one schedule, with throughput 1.

### Schedules that attain it

In each case we name a chain. The chain repeats with the schedule, since the key rises by at least one at every step, also from the end of one period to the start of the next.

* **$`M`$ odd**, $`h=(M+1)/2`$, period three blocks. Block 1 is $`1,2,\ldots,M`$. Block 2 has the labels $`M,M-1,\ldots,h`$ in its odd positions. Block 3 has $`h,h-1,\ldots,1`$ in its odd positions. The other positions take the unused labels in any order. The chain is all of block 1 and the odd positions of blocks 2 and 3, which is $`M+2h=2M+1`$ customers.
* **$`M=2m`$ even**, period three blocks. The same, with labels $`M,\ldots,m+1`$ in block 2 and $`m,\ldots,1`$ in block 3. The chain has $`2M`$ customers.
* **$`M=2`$**: `1 2 | 2 1`. The chain takes the first three of every four customers.
* **$`M=4`$**: `1 2 3 4 | 4 1 3 2 | 4 1 2 3 | 3 1 2 4`. The chain takes 1, 2, 3, 4, then 4 and 3, then 1, 2, 3, then 3 and 2. This is eleven customers in four blocks.

When the label falls by $`d`$, the chain skips at least $`d`$ customers, so the key still rises.

### No schedule is slower

Take a chain with $`n`$ customers in the first $`K`$ blocks, and let $`n_b`$ be the number in block $`b`$. The other customers are *skipped*. Between consecutive chosen labels $`v,v'`$ at least $`(v-v')_+`$ customers are skipped. The excess is called *waste*, and so is every skip before the first or after the last chosen customer.

For a block with $`n_b\ge1`$ let $`c_b`$ be the total variation of its chosen labels minus $`n_b-1`$. This is not negative, because the labels in a block are distinct. For an empty block put $`c_b=1`$. Let $`f_b`$ be the number of skips in block $`b`$ that are not between two chosen customers of that block, and let

```math
\kappa_b=c_b+2\cdot(\text{waste between chosen customers of block }b)+f_b .
```

A *seam* is a pair of consecutive chosen customers in different blocks. If it has $`g`$ skips and the label changes by $`\delta`$, then $`|\delta|+2\cdot\text{waste}\ge g`$, with equality exactly when the label falls by $`g`$. Let $`x\ge0`$ be the sum of these differences over all seams, plus the number of skips at the two ends of the chain.

The number of skips is $`KM-n`$, and equals the total fall of the label plus the total waste. The total rise exceeds the total fall by at most $`M-1`$. Adding up,

```math
2(KM-n)\ \ge\ (\text{total variation})+2(\text{total waste})-(M-1)\ =\ n-K+Z-(M-1),\qquad Z=\sum_b\kappa_b+x ,
```

and therefore

```math
3n\ \le\ K(2M+1)-Z+M-1.\qquad\text{(E1)}
```

**Odd $`M`$.** Since $`Z\ge0`$, $`n\le K(2M+1)/3+O(1)`$. This is the claim.

**Even $`M=2m`$: full blocks.** Suppose $`\kappa_b=0`$. Then the first and last customers of the block are chosen, the labels move in one direction by single steps, and there is no waste. A falling run of $`n`$ labels fills $`2n-1`$ positions, which is odd and so cannot be $`M`$. A rising run skips nobody. So the block is $`1,2,\ldots,M`$ and all of it is chosen. Call it *full*. All other blocks have $`\kappa_b\ge1`$.

Two full blocks cannot be adjacent, because the label would fall from $`M`$ to 1 with no skip. Let $`j\ge1`$ blocks lie between two consecutive full ones. They cost at least $`j`$ in $`Z`$. *If they cost exactly $`j`$*, each has $`\kappa=1`$, and at each seam the label falls by exactly the number of skips.

**Blocks with $`\kappa=1`$, for $`M\ge4`$.** There is no waste inside, and one of two cases holds.

* $`f=1`$ and $`c=0`$. The labels move in one direction by single steps over $`M-1`$ positions. Either they fall and $`n=m`$, or they rise and $`n=M-1`$.
* $`f=0`$ and $`c=1`$. One step has size two and the others size one, so the total variation is $`n`$. The total fall is the number of skips, $`M-n`$, and the total rise is $`2n-M`$, which is even. If the rise is zero, the labels fall by $`m`$ in total. The fall cannot be zero, since then the labels would rise by $`M`$. Now let both directions occur. Two steps of size one in opposite directions cannot follow each other, or a label would repeat. So every reversal is at the step of size two. If that step rises, at most one falling step can stand next to it, before it or after it but not both, since otherwise a label would repeat. So the total fall is one and $`n=M-1`$. If that step falls, then in the same way the total rise is one, which is not even.

Call the falling kinds *Down* and the others *Up*. Let the *level* after a block be its last chosen label minus the number of skips after it in the block. At an exact seam the next chosen label is the level minus the skips at the start of the next block. Then a Down block lowers the level by $`m`$ and an Up block raises it by $`M-3`$. The level is $`M`$ after a full block, and must be 1 before the next one.

**$`M\ge6`$.** An Up block chooses $`M-1`$ consecutive integers, starting with the smallest or second smallest. So its first label is at most 3, and at most 2 if $`f=1`$. After a full block the next first label is $`M`$ or $`M-1`$, so the next block is Down, and the level becomes $`m\ge3`$. Now consider what can follow.

* A full block needs level 1.
* A second Down block would lead to level 0. That means either a chosen label 0, or a last label 1 with one skip after it and then a first label of at most 0 in the next block. Both are impossible.
* An Up block needs $`m\le3`$. (With a skip at the start it needs $`m-1\le2`$, with a skip at the end $`m\le2`$.) So $`M=6`$, and the level returns to $`3+3=6=M`$ with no skip at the end.

In the last case we are where we began. So level 1 is never reached, and the cost is at least $`j+1`$. Adding over all stretches, at most one of which is unfinished at the end, gives $`Z\ge K-1`$ and

```math
n\le\frac{2MK+M}{3} .
```

**$`M=4`$.** Here Down lowers the level by 2 and Up raises it by 1. From level 4 to level 1 takes at least three blocks. So $`j=1`$ and $`j=2`$ cost at least $`j+1`$, and $`j\ge3`$ costs at least $`j`$. A full block with the stretch after it costs at least $`3/4`$ per block. With (E1), $`n\le11K/4+O(1)`$.

**$`M=2`$.** Since $`j\ge1`$, the cost is at least $`1/2`$ per block, and $`n\le3K/2+O(1)`$.

The longest chain has length $`T_{KM}`$. Dividing by $`K`$ finishes the proof. ∎

**Checks.** The new program `checks/changing_orders.py` works with departure times only. For $`M\le7`$ (we also ran it for 8 and 9) it finds integer weights which certify that no sequence of orders whatever is slower. It lists all sequences of up to 8, 6 and 4 blocks for $`M=2,3,4`$, and replays the schedules above up to $`M=30`$. The referee's own programs agree for $`M\le8`$, and in a second form for $`M\le16`$.

## B. Quasi-concavity of the throughput

Now each customer draws a station at random, independently, with probabilities $`p_1,\ldots,p_M`$ (the *loads*). Weber and Weiss wanted concavity because then "any local optimum is global" (p. 903). Concavity fails from three stations on. A natural weaker property is *quasi-concavity*: on a segment between two loads, the throughput is never below the smaller of the two end values.

**Theorem B.** The throughput $`\Lambda`$ is quasi-concave in the loads for $`M\le3`$. It is not quasi-concave for any $`M\ge4`$.

**Theorem C.** For $`M=3`$ the only local maximum is the global one. It lies at $`p_1=p_3=(\sqrt3-1)/2`$.

So at three stations the consequence the authors wanted is true, although concavity is false. The location and value of the maximum are Weber and Weiss's (Proposition 3, p. 900). What is added is that there is no other local maximum.

### Proof of C

Write the loads as $`(p,q,r)`$, and let $`a=p+r`$, $`z=pr`$. By [formula (3)](proof.md#the-stationary-calculation), $`1-1/\Lambda=a-a^2+z+z^2`$, which strictly increases with $`z\ge0`$. For fixed $`a>0`$, $`z`$ strictly increases as $`p`$ and $`r`$ move towards each other. So a local maximum has $`p=r`$. (At $`a=0`$ we have $`\Lambda=1`$, the minimum.) On $`p=r`$,

```math
1-\frac1\Lambda=g(a)=a-\frac{3a^2}{4}+\frac{a^4}{16},\qquad g'(a)=\frac{(a-2)(a^2+2a-2)}{4},
```

which is positive for $`0\le a<\sqrt3-1`$ and negative for $`\sqrt3-1<a\le1`$. ∎

### Proof of B for three stations or fewer

For $`M\le2`$ the throughput is concave. Let $`M=3`$, $`t=p-r`$ and $`u=2a-1\in[-1,1]`$. We show that $`\{1-1/\Lambda\ge c\}`$ is convex for every $`c`$. For $`c\le0`$ it is the whole triangle. Let $`c>0`$. Solving the quadratic inequality for $`z=(a^2-t^2)/4`$ shows that the set is the part of the triangle $`|t|\le a\le1`$ where $`t^2\le H`$, with

```math
S=\sqrt{4c+u^2},\qquad H=\frac{(u+1)^2}4+2-2S .
```

$`H\ge0`$ holds exactly when $`g(a)\ge c`$. This is an interval, because $`g`$ rises and then falls. It is enough that $`\sqrt H`$ is concave there, that is $`2HH''\le H'^2`$, where the primes are derivatives in $`a`$. Since $`u'=2`$,

```math
H'=(u+1)-\frac{4u}S,\qquad H''=2-\frac{8(S^2-u^2)}{S^3},
```

and expanding gives

```math
S^3\left(2HH''-H'^2\right)=4(S-u)\,Q,\qquad Q=-2S^3+(10-2u)S^2-(1-u)(9-u)S-u(u^2+2u+9).
```

Here $`S>|u|`$, and $`H\ge0`$ means $`S\le S_1`$ with $`S_1=1+(u+1)^2/8`$. So we need $`Q\le0`$ for $`|u|\le S\le S_1`$.

* At $`S=S_1`$ we have $`H=0`$, so the left side is $`-S^3H'^2\le0`$. Also $`S_1-u=(u-3)^2/8>0`$. So $`Q\le0`$.
* At $`S=u\ge0`$, $`Q=-6u(u^2-3u+3)\le0`$. At $`S=-u\ge0`$, $`Q=-2u^2\le0`$.
* As a function of $`S`$, $`Q`$ is convex for $`S\le(5-u)/3`$. If $`S_1\le(5-u)/3`$, the end values give $`Q\le0`$ in between.
* Otherwise $`3u^2+14u-13>0`$, so $`u>0.79`$. For $`(5-u)/3\le S\le S_1\le3/2`$ the derivative $`\partial Q/\partial S`$ decreases with $`S`$, and at $`S=3/2`$ it is $`15/2+4u-u^2>0`$. So $`Q`$ increases there up to $`Q(S_1)\le0`$. Below $`(5-u)/3`$ convexity applies again.

The set is the intersection of the convex sets $`\{|t|\le a\le1\}`$ and $`\{|t|\le\sqrt H\}`$. ∎

### Proof of B for four stations or more

Take these loads. The middle one is the midpoint of the others.

| load | throughput | decimal |
|---|---|---|
| $`(1,750,1,48)/800`$ | 54464000000000000/51091919681889073 | 1.0660003 |
| $`(13,749,13,25)/800`$ | 429278625792000000/402729720221200337 | 1.0659224 |
| $`(25,748,25,2)/800`$ | 26841448448000000/25179512265902417 | 1.0660035 |

The middle value is the smallest, so quasi-concavity fails for $`M=4`$. For larger $`M`$ add stations with load zero, then mix in a small multiple of equal loads. This keeps the strict inequality and makes all loads positive, by the continuity argument in [proof.md](proof.md#which-line-lengths-fail). ∎

The three values were computed in three ways: by the referee's chain, by a new exact solution of the balance equations for departure times (`checks/quasiconcave.py`), and from Weber and Weiss's formula for four stations (Proposition 4, p. 900). All agree.

**This does not give a second local maximum.** Whether every local maximum is global for $`M\ge4`$ is open, see [CONJECTURES.md](CONJECTURES.md).

## C. Symmetric loads

Weber and Weiss searched only symmetric loads for 8 to 10 stations. Concavity fails there too, at least for three stations. For loads $`(x,1-2x,x)`$ with $`x=1/50,\,1/25,\,3/50`$ the throughputs are 6250000/6007499, 390625/361249 and 6250000/5567419. The sum of the outer two minus twice the middle one is 4028394980468750/12082429450858936169, which is positive.

## Credit and search

The model, formula (3), the four-station formula and the three-station maximum are due to [Weber and Weiss (1994)](https://doi.org/10.1287/opre.42.5.895). Zixuan He used the same shifted coordinates earlier, see [PRIOR_WORK.md](PRIOR_WORK.md).

On 22 December 2026 we made a short search for Theorems A to C, using 12 queries to arXiv, 6 to Crossref and 3 to DataCite. They combined tandem queues, zero buffers, blocking, cyclic flow shops, max-plus systems, longest increasing subsequences and quasi-concavity. We saw no earlier version, judging by titles and a few abstracts. OpenAlex and most Semantic Scholar queries were refused because of rate limits. Work under other names, for example in scheduling or production research, can easily have been missed. **We do not claim that these results are new.**
