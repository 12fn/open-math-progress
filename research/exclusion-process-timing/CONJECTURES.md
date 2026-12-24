# Open questions, and one guess of ours that was false

Nothing on this page is proved here, except the counterexample to C2. Where a part of a conjecture has been proved, the theorem in [proof.md](proof.md) is named. A *gain* is $`J_{\mathrm{per}}/J_{\mathrm{av}}-1`$: how much larger the long-run current is with periodic rates than with constant rates of the same averages. $`L`$ is the number of sites. Bond 0 is the entry, bond $`L`$ the exit, the others are hops.

Two kinds of numerical evidence are used. *Second order* means the largest eigenvalue of the exact quadratic form at small amplitude, maximised over rates and frequency in floating point. *Climb* means hill climbing over schedules with a few phases at large amplitude. The search programs are not published.

## C2, false: "entry and exit together never help"

We guessed that varying only the entry and the exit never helps, since neither of them helps alone. The referee found that this is wrong. Take three sites and two phases of length $`3/50`$:

| | entry | hop 1 to 2 | hop 2 to 3 | exit |
|---|---|---|---|---|
| phase 1 | 1/10 | 10000 | 56 | 5/2 |
| phase 2 | 19/10 | 10000 | 56 | 1 |
| average | 1 | 10000 | 56 | 7/4 |

```math
J_{\mathrm{av}}=\frac{14924579530000}{16480923046703}=0.9055669\ldots,\qquad J_{\mathrm{per}}=0.9056843\ldots
```

The gain is 0.013 %. It is certified ([proof.md](proof.md), Example 4a; `checks/certify_entry_exit.py`). Our first searches missed it because it needs a very fast first hop. A second certified example has a gain of 0.029 %.

## Open

**C1. One varying inner bond never helps, for any $`L`$.** Proved for $`L=2`$ (Theorem 3). For $`L=3`$ at nine sets of constant rates and for $`L=4`$ at equal rates it is proved for any amplitude (Theorem 12, computer-assisted). For $`2\le L\le4`$ and all constant rates it is proved for small variations: they always lose (Theorem 13, computer-assisted). For the entry or the exit alone it is proved for every $`L`$ (Theorem 4). The rest is open. *Evidence:* second order for $`L\le5`$, never positive beyond rounding error, also at 400 random sets of rates for each inner bond of 12 chains or chains of stores; climbs for $`L=3`$ to 6. The largest values seen were about $`10^{-9}`$ in ordinary floating point, and they vanished or became negative with more digits. The proof of Theorem 4 does not carry over: the pathwise statement is false for inner bonds.

* *Why there may be no short proof.* The proofs for fixed rates use a storage function that is a polynomial in the probabilities (Lemma S). In floating-point searches no polynomial of degree 2 was found at equal rates for $`L=3,4`$. Degree 3 fails at some rates, degree 4 at others, and degree 5 at some rates with a slow exit, for example $`(1,1,1,0.05)`$. So no fixed low degree seems to do for all rates.
* *Stronger statements that fail.* Concavity for each fixed set of rings of the other clocks; a bound on a covariance, state by state, for $`L\ge3`$; concavity in the gaps between the rings.
* **C1′.** The polynomial $`N`$ in the proof of Theorem 13 is negative at all positive rates for every $`L`$. This is exact only for $`L\le4`$. The second referee tested 3694 points with $`L=5,6,7`$ and found no exception.

**C3. If all mean rates are equal, there is no gain.** Proved for $`L\le2`$ (Theorem 3) and for $`L=3`$ (Theorem 11, computer-assisted), for any amplitude. For small variations around equal rates it is proved for $`2\le L\le5`$: they lose, unless all bonds vary by the same function, which changes nothing (Theorem 14, computer-assisted). For $`L\ge4`$ and any amplitude it is open. *Evidence:* second order for $`L\le9`$, largest eigenvalue 0 up to rounding error (`checks/equal_rates_check.py`); climbs for $`L=3,4,5`$, about 36000 of them over schedules with pulses, nothing above rounding error. We know no general reason why it should be true.

* **C3′.** For every $`L`$ and every schedule, $`J_{\mathrm{per}}\le\sum_bA_b\,\partial J_{\mathrm{av}}/\partial a_b`$, with the derivatives taken at equal rates. For $`L=3`$ this is Theorem 11.
* *A known schedule with equal averages.* If the even and the odd bonds take turns, one has the sublattice-parallel update, which N. Rajewsky, L. Santen, A. Schadschneider and M. Schreckenberg compared with other update schemes (*J. Stat. Phys.* 92 (1998), 151–194, [doi:10.1023/a:1023047703307](https://doi.org/10.1023/a:1023047703307), [arXiv cond-mat/9710316](https://arxiv.org/abs/cond-mat/9710316)). We read only the abstract. It does not compare with the averaged rates.

**C4. The gain stays far below the bounds of Theorem 5.** The largest gains known to us are in the table, cut off after three digits. The schedules were found by unproved search. Each gain in the table is certified: a program computes it again from the schedule with rigorous bounds. The schedules for three and four sites and for entry and exit only are in `checks/searched_examples.py`. Those with all rates varying for five to seven sites are in `checks/pulses.json`; `checks/pulses_ball.py` computes their gains. That larger gains do not exist is *not* shown.

| sites | all rates may vary | only entry and exit vary | the gain is below (Theorem 5, rounded up) |
|---|---|---|---|
| 3 | 0.113 % | 0.040 % | 33.4 % |
| 4 | 0.230 % | 0.097 % | 200 % |
| 5 | 0.326 % | 0.104 % | 214.3 % |
| 6 | 0.382 % | not searched | 225 % |
| 7 | 0.388 % | not searched | 233.4 % |

The largest gain found grows with $`L`$ in this table, but the searches were short and longer ones may change it. The schedule for five sites in `checks/searched_examples.py` has a gain of only 0.263 %; the better one was found later. Theorem 5 bounds the gain by 300 % for every $`L`$. From below, some schedule gains more than 0.38 % for every $`L\ge6`$ (Proposition 16). So the best gain does not tend to 0. Whether it keeps growing with $`L`$ is not known. Our guess is that it stays below a few per cent for all $`L`$.

**C5. Which pairs of bonds can help at second order?** All of them: for every $`L\ge3`$ and every pair there are suitable constant rates, in general unequal, around which small variations of just these two bonds give a gain (Theorem 10). Still open is for which rates a given pair helps, and how much. *Evidence on the size.* Relative size at $`L=3,4`$, from search: neighbours $`1.1\cdot10^{-4}`$ to $`1.9\cdot10^{-4}`$; distance two $`4\cdot10^{-4}`$ to $`8\cdot10^{-4}`$; distance three (entry and exit at $`L=3`$, bonds 0 and 3 at $`L=4`$) about $`1\cdot10^{-4}`$ to $`2\cdot10^{-4}`$, only when a hop between them is very fast. No program on this page reproduces these ranges.

## Mechanism, a guess

The best patterns open the entry while the bond two steps further on is slow, and then swap. The middle hop is fast, so the first two sites act as a small store that fills in one phase and empties in the other. Entry and exit can play these roles too, if a very fast hop lets sites act as a store. With two sites this is not enough (Theorem 3).
