# Open questions

None of this is proved. "We expect" marks a guess based on small cases.

## 1. Is every local maximum of the throughput global for four or more stations?

This is what Weber and Weiss wanted concavity for. It is true for three stations ([Theorem C](changing-orders-and-loads.md#b-quasi-concavity-of-the-throughput)). From four stations on, concavity and quasi-concavity both fail, so neither can be used to prove it. We have no example of a second local maximum, and did not search for one systematically.

## 2. Are the best loads symmetric?

Weber and Weiss conjecture this on p. 903. It is true for three and four stations by their Propositions 3 and 5. Nothing here decides it for more.

## 3. How common are the worst orders?

Repeat one order of $`m`$ stations forever. The ascending order gives the least throughput, but many others tie with it. Let $`u_m`$ be the fraction of all $`m!`$ orders that do. Rotations are counted separately.

| m | worst orders | fraction of all orders |
|---:|---:|---:|
| 2 | 2 | 1 |
| 3 | 3 | 1/2 |
| 4 | 20 | 5/6 |
| 5 | 40 | 1/3 |
| 6 | 462 | 77/120 |
| 7 | 539 | 77/720 |
| 8 | 13176 | 183/560 |
| 9 | 7857 | 97/4480 |
| 10 | 354260 | 17713/181440 |
| 11 | 121902 | 1847/604800 |
| 12 | 8879508 | 22423/1209600 |
| 13 | 2065336 | 2837/8553600 |
| 14 | 218697836 | 7810637/3113510400 |

* We expect $`u_{m+2}<u_m`$ for every $`m\ge2`$. The table confirms it for $`m=2`$ to $`12`$.
* We expect $`u_m<\min(u_{m-1},u_{m+1})`$ for every odd $`m\ge3`$. The table confirms it for $`m=3`$ to $`13`$.

The bound $`2\ell\le kM+1`$ in [the proof](proof.md#the-permutation-theorem) suggests why odd and even sizes differ. For odd $`m`$ a tie needs a tight chain within one period. For even $`m`$ there is one unit to spare, and chains over two periods also count. We could not turn this into a proof, because one order can have several such chains.

*Sources of the counts.* Up to 9: `checks/check.py`. Sizes 10 to 14 are due to the AI referee (`audit-opus/programs/count_minimisers.c`). Those up to 13 were confirmed with a separately written program, `checks/count_minimizers.c`. The count for 14 rests on the referee's program alone, and we did not repeat that run.

## 4. The least throughput when both counts and orders may vary

If every cycle uses each station once, the answer is [Theorem A](changing-orders-and-loads.md#a-the-order-may-change-from-cycle-to-cycle). For one fixed repeated word with any counts it is formula (6) in [proof.md](proof.md#extension-to-any-fixed-multiplicities). We do not know the answer when every cycle has the same prescribed counts, not all equal to one, and the order may change.
