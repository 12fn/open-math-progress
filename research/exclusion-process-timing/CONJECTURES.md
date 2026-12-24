# Open questions, and one guess of ours that was false

Nothing on this page is proved, except the counterexample to C2. A *gain* is $`J_{\mathrm{per}}/J_{\mathrm{av}}-1`$: how much larger the long-run current is with periodic rates than with constant rates of the same averages. $`L`$ is the number of sites. Bond 0 is the entry, bond $`L`$ the exit, the others are hops.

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

**C1. One varying inner bond never helps, for any $`L`$.** Proved for $`L=2`$ (Theorem 3). For the entry or the exit alone it is proved for every $`L`$ (Theorem 4). *Evidence:* second order for $`L\le5`$, never positive beyond rounding error; climbs for $`L=3`$ to 6. The largest values seen were about $`10^{-9}`$ in ordinary floating point, and they vanished or became negative with more digits. The proof of Theorem 4 does not carry over: the pathwise statement is false for inner bonds.

**C3. If all mean rates are equal, there is no gain.** *Evidence:* second order for $`L\le8`$, largest eigenvalue about $`10^{-16}`$; climbs for $`L=3,4,5`$, nothing above rounding error. We know no reason why it should be true.

**C4. The gain stays far below the bounds of Theorem 5.** The largest gains found by unproved search are in the table. The schedules are written in `checks/searched_examples.py`, which computes each gain again with rigorous bounds. That larger gains do not exist is *not* shown.

| sites | all rates may vary | only entry and exit vary | the gain is below (Theorem 5, rounded up) |
|---|---|---|---|
| 3 | 0.113 % | 0.040 % | 33.4 % |
| 4 | 0.230 % | 0.097 % | 200 % |
| 5 | 0.263 % | 0.104 % | 214.3 % |

The largest gain found grows with $`L`$ in this table, but the searches were short and longer ones may change it. Theorem 5 bounds the gain by 300 % for every $`L`$. Whether the best gain keeps growing with $`L`$ is not known.

**C5. Which pairs of bonds can help at second order?** Relative size at $`L=3,4`$, from search: neighbours $`1.1\cdot10^{-4}`$ to $`1.9\cdot10^{-4}`$; distance two $`4\cdot10^{-4}`$ to $`8\cdot10^{-4}`$; distance three (entry and exit at $`L=3`$, bonds 0 and 3 at $`L=4`$) about $`1\cdot10^{-4}`$ to $`2\cdot10^{-4}`$, only when a hop between them is very fast. No program on this page reproduces these ranges.

## Mechanism, a guess

The best patterns open the entry while the bond two steps further on is slow, and then swap. The middle hop is fast, so the first two sites act as a small store that fills in one phase and empties in the other. Entry and exit can play these roles too, if a very fast hop lets sites act as a store. With two sites this is not enough (Theorem 3).
