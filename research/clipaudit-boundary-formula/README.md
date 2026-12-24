# How large must the lead be before a ballot count by random draws may stop?

> **Checking status (24 December 2026): AI-generated, read by one AI referee, no human review.** An AI agent (Claude) wrote the proofs and the programs. One fresh AI referee (Claude) followed every proof line by line and compared the numbers with separate programs. The referee found one statement that was false as worded (a rule that could stop before the first vote was drawn), one missing boundary point, missing credit and two checking programs that were too lenient. All corrections are applied. The referee has not read the corrected text. A separate AI audit looked for prior work. A second AI referee, of a paper on this work, in a session on our other machine and of the same model family, checked every line of the certificates up to $`n=10^6`$ with separate programs in ordinary rounding and ran the shorter selection of the checks. That referee asked for the credits and the one gap that were added on 24 December, and has not read the corrected text. On 24 December the full run (`verify.sh full`) was repeated on our other machine, with another type of processor: all 41 steps passed, and the new files agree with the published ones up to rounding. This repeats our own programs. It is not an independent check. Nothing here is in Lean.

**A simple formula of Ronald L. Rivest (2017) for the stopping rule ClipAudit is an upper bound for the exact constant, for every number of ballots $`n\ge4`$ and every error probability $`\alpha`$ from 0.005 to 0.5.** This contains every $`\alpha`$ between the smallest and the largest in the paper's table, 0.01 to 0.5. Outside that range the bound can fail: for every even $`n\ge352`$ and every odd $`n\ge335`$ there is an $`\alpha`$ where it does, always below 0.0046. The paper makes no claim there. The proof uses a computer.

**This page is about a probability model. It is not advice on how to audit an election.** It says nothing about any real election.

**Links:** [proof](proof.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [referee report](audit/AUDIT.md) · [programs and logs](checks/)

## In plain words

*Ballot polling* is a way to test a reported result. Ballots are drawn one after another, at random, and never put back. After each draw one looks at the lead of the reported winner in the sample. If the lead is large enough, one stops and accepts the result.

"Large enough" has to grow with the sample. In a fair coin game with $`t`$ tosses, a lead of about $`\sqrt t`$ is ordinary luck. So Rivest proposed to compare the lead with $`\sqrt t`$: stop as soon as

```math
\text{(votes for A)}-\text{(votes for B)}\;>\;b\,\sqrt{\text{votes for A or B drawn so far}} .
```

**The question.** Suppose the reported winner did not really win. The rule can still stop by bad luck and accept. How large must the multiplier $`b`$ be, so that this happens with probability at most $`\alpha`$? The least such number is called $`\beta(n,\alpha)`$. It can be computed for each $`n`$, but there is no simple exact formula.

Rivest computed a table by simulation, for $`n`$ from 100 to 3,000,000 and $`\alpha`$ from 0.01 to 0.5. The paper then gives a formula, number (7) there:

```math
F(n,\alpha)=0.075\,\ln n+0.7\,z+1,
```

where $`z=z_\alpha`$ is the point that a standard normal variable exceeds with probability $`\alpha`$. The paper says that the constant 1 makes this a good fit that is always an upper bound for the wanted values, and adds: "It would be nice to prove a simple formula for β(n, α)."

**The answer.** The formula is an upper bound on the whole range of $`\alpha`$ in that table, for every $`n\ge4`$ and not only for the values of $`n`$ in the table. At much smaller $`\alpha`$ it is not. A second formula, below, is an upper bound for every $`\alpha`$ up to 0.5 when $`n\ge100`$.

| n | $`\alpha`$ | exact multiplier $`\beta`$ | formula (7) | formula G below |
|---|---|---|---|---|
| 100 | 0.05 | 2.2361 | 2.4968 | 2.3590 |
| 1,000 | 0.05 | 2.5458 | 2.6695 | 2.6428 |
| 1,001 | 0.05 | 2.5575 | 2.6696 | 2.6429 |
| 10,000 | 0.1 | 2.4962 | 2.5879 | 2.5912 |
| 10,000 | 0.01 | 3.2864 | 3.3192 | 3.3543 |
| 1,000,000 | 0.5 | 1.8889 | 2.0362 | 2.0881 |
| 1,000,000 | 0.05 | 3.0001 | 3.1876 | 3.1280 |
| 1,000,000 | 0.01 | 3.5278 | 3.6646 | 3.6381 |
| 10,000 | 0.001 | 3.9001 | **3.8539** | 3.9813 |
| 1,000,000 | $`10^{-10}`$ | 7.0290 | **6.4891** | 7.6101 |

The exact multiplier is rounded up to four places, the two formulas to the nearest. The table counts a multiplier as good enough only if the risk is still at most $`\alpha`$ when the audit also stops on a value equal to the boundary. This matters in one row: for $`n=1000000`$ and $`\alpha=0.05`$ by an ordinary floating-point computation, the multiplier 3 itself is good enough for the rule as stated above, which stops only when the lead is larger than the boundary. The table shows one step more, 3.0001. In the last two rows formula (7) is below the exact multiplier. For example, at $`n=3000`$ and $`\alpha=0.001`$ the rule with multiplier (7) accepts a tie with probability 1.147 times $`\alpha`$.

## Exact statements

**Model.** All $`n`$ ballots are valid, and all orders are equally likely. For even $`n`$ the contest is a tie. For odd $`n`$ we follow the paper: A has one vote more than B. $`\beta(n,\alpha)`$ is the least $`b`$ for which the rule with "$`>`$" stops at some time with probability at most $`\alpha`$. This probability is called the *risk*.

**The rule: $`>`$ or $`\ge`$.** The paper's equations have "$`>`$", its abstract has "$`\ge`$". The upper bounds here hold for both. For "$`\ge`$" the rule reads: once at least one vote for A or B has been drawn, stop and accept A when (votes for A minus votes for B) $`\ge b\sqrt{\text{votes for both}}`$. The first condition is needed, because $`0\ge b\sqrt0`$ is true and the rule would accept with no vote drawn. The rule with "$`>`$" does not have this problem. The failures below are failures for both rules.

**Theorems A and B (the risk grows with n).** For even $`n`$ and $`b\ge1`$, the risk does not decrease when $`n`$ grows, and it is at most the risk of a fair coin walk of $`n`$ steps. For odd $`n`$ the same holds when $`b>\sqrt2`$. For odd $`n`$ and smaller $`b`$ it is false. We have not found this stated as a result or proved. The growth with $`n`$ is implicit in Rivest's paper, which advises to "round n up" when $`n`$ is not in its table (sections 3 and 4). That is safe only if the constant does not decrease with $`n`$. For multipliers $`b\ge1`$, Theorem C below proves that rounding up to an even number is safe. Two works that may contain more are unread: a paper by [Mallows (1973)](https://doi.org/10.1137/0124017), known to us only from its abstract, and Siegmund's book *Sequential Analysis* (1985).

**Theorem C (a tie is the worst case).** This is **not new for two candidates**. Rivest states it in section 4.1, and Huang, Rivest, Stark, Teague and Vukcevic (2020, [Lemma 1](https://arxiv.org/abs/2008.08536)) prove it for a whole class of audits, extending a theorem of Vora (2019, [Theorem 2](https://arxiv.org/abs/1902.00999)). The step to several candidates is in Rivest's section 6, with credit to Philip Stark. We add a proof that covers every number of invalid ballots and of ballots for other candidates. It follows from Theorems A and B: if A did not win, the rule with $`b\ge1`$ accepts A with probability at most the risk in the model above, whatever the other ballots are.

**Theorem 1 (formula (7) holds).** $`\beta(n,\alpha)\le F(n,\alpha)`$, and the risk with multiplier $`F(n,\alpha)`$ is at most $`\alpha`$,

* for every even $`n\ge2`$ and every $`\alpha`$ from 0.0044466 to 0.5,
* for every odd $`n\ge5`$ and every $`\alpha`$ from 0.0045963 to 0.5.

Two small cases are exceptions. For $`n=3`$ it is false for $`\alpha`$ between 0.3177… and 1/3. For $`n=1`$ it is true for "$`>`$", but with "$`\ge`$" and $`\alpha=1/2`$ the rule stops surely.

The two lower ends are nearly the best possible: (7) fails at $`n=10772`$, $`\alpha=0.00444621`$ and at $`n=11973`$, $`\alpha=0.00459591`$.

**Theorem 2 (every large n has an exception).** For $`n\ge4`$, formula (7) holds for *all* $`\alpha`$ in $`(0,0.5]`$ exactly when $`n`$ is even and at most 350, or odd and at most 333. For all other $`n\ge4`$ it fails at some $`\alpha<0.0046`$. These $`\alpha`$ can be extremely small.

**Theorem 3 (every α has only finitely many).** For each fixed $`\alpha`$, (7) fails for only finitely many $`n`$. The last one grows like $`\exp((4+o(1))\,z_\alpha)`$ as $`\alpha\to0`$.

| $`\alpha`$ | even n: first and last failure | odd n: first and last failure |
|---|---|---|
| 0.002 | 2,352 and 77,488 | 2,119 and 80,743 |
| 0.001 | 1,400 and 210,576 | 1,277 and 210,575 |

It does not fail for every $`n`$ between the first and the last: at $`\alpha=0.002`$ it fails for $`n=2352`$ and $`2354`$ and holds for $`n=2356`$ (exact counts, `gap2356.py`, not part of `verify.sh`). We did not look for gaps elsewhere.

**Theorem 5 (another formula).** Let

```math
G(n,\alpha)=0.25+0.7\ln\ln n+0.55\,z+0.05\,z^2 .
```

Then $`\beta(n,\alpha)\le G(n,\alpha)`$ for all $`n\ge100`$ and all $`\alpha`$ in $`(0,0.5]`$, and the risk with multiplier $`G`$ is at most $`\alpha`$ for both rules.

* **On average $`G`$ is hardly closer to the exact value than (7).** On our grid ($`n`$ from 100 to $`10^6`$, $`\alpha`$ from 0.01 to 0.5) the mean excess is 5.4 percent for $`G`$ and 5.7 percent for (7). The largest is 14.2 and 16.5 percent. What $`G`$ adds is a proof for every $`\alpha`$ up to 0.5, and growth like $`\ln\ln n`$.
* **At very small $`\alpha`$ it is wasteful:** 32 percent high at $`n=100`$, $`\alpha=10^{-10}`$, and for fixed $`n`$ the excess has no bound as $`\alpha\to0`$.
* **This type of bound was known.** Equation (11) of Howard, Ramdas, McAuliffe and Sekhon ([arXiv:1810.08240](https://arxiv.org/abs/1810.08240)) together with Theorem A gives, for even $`n`$,

```math
\beta(n,\alpha)\le1.7\sqrt{\ln\ln(2n)+0.72\ln(5.2/\alpha)} .
```

| n | $`\alpha`$ | bound from Howard et al. | G |
|---|---|---|---|
| $`10^6`$ | 0.05 | 4.17 | 3.13 |
| $`10^6`$ | $`10^{-12}`$ | 8.29 | 8.43 |

Their bound is the smaller one for $`\alpha`$ below about $`10^{-15.9}`$ at $`n=100`$, $`10^{-12.6}`$ at $`n=10^4`$, $`10^{-10.7}`$ at $`n=10^6`$ and $`10^{-8.8}`$ at $`n=10^9`$.

(Corollary 4 in the proof is the classical limit law of Darling and Erdős, carried over to the tie.)

## Why it works

**One fact about random walks does most of the work.** Write $`+1`$ for a vote for A and $`-1`$ for a vote for B. The running sum is a random walk that must end at 0, because the contest is a tie. The rule stops when the walk first reaches the curve $`b\sqrt t`$.

Look at one way of getting there, a definite order of the first $`t`$ votes with lead $`s`$. Its probability depends on $`n`$ in a simple way. When two more ballots are added, one for each side, this probability goes up or stays the same exactly when

```math
s^2\ \ge\ t\,\frac{N-t}{N-1},\qquad N=n+2 .
```

On the curve with $`b\ge1`$ we have $`s^2\ge t`$, so the condition always holds. The risk therefore grows with $`n`$. As $`n`$ grows without end, the walk becomes a fair coin walk, so the fair coin is an upper bound for every $`n`$. For odd $`n`$ the computation is similar, but one short path spoils it when $`b\le\sqrt2`$.

**This turns infinitely many cases into finitely many.** Formula (7) grows with $`n`$, and so does the risk. So for a block of values $`n_1\le n\le n_2`$ one needs (7) only at $`n_1`$ and the risk only at $`n_2`$. The same trick works for $`\alpha`$. Start at $`\alpha=1/2`$, take the multiplier there, compute the risk $`\alpha'`$ it gives, and all $`\alpha`$ between $`\alpha'`$ and $`1/2`$ are settled. Then start again at $`\alpha'`$. This gives a staircase that goes down until the formula fails or the range ends.

**Beyond a million ballots** the fair coin walk is used, and time is cut into blocks of growing length. In each block a classical inequality bounds the chance of reaching the curve. For large multipliers these bounds alone are enough, and nothing needs to be computed.

**Why (7) must fail at tiny α.** The first $`k`$ votes can all be for A, with probability about $`2^{-k}`$. Then the lead is $`k`$ and the multiplier must be about $`\sqrt k`$. With $`k`$ near $`(\ln n)^2`$ this is about $`\ln n`$. At this $`\alpha`$ formula (7) gives only about $`0.9\ln n`$.

## The computer part

Two separately written programs do the work, and every step is rounded in the unfavourable direction.

* **Program A** (C++, `dpA.cpp` and `freeA.cpp`) follows the walk from its definition. Each operation is rounded outward. The comparison with the curve is done in whole numbers.
* **Program B** (Python, `progB.py`) uses the fair coin walk and the exact ratio of probabilities, in ordinary rounding with a proved error bound. States far below zero are no longer followed, and their probability is added to the upper bounds (why this is allowed: section 5 of the [proof](proof.md)). It proves every line of A's certificates again and compares the two risks.

| Range | Program A | Program B |
|---|---|---|
| (7), $`n`$ to $`10^6`$ | `small.py`, `mid.py` | `check_cert.py` |
| (7), $`n`$ above $`10^6`$ | `large.py`, with a table to $`t=4194304`$ from `freeA.cpp` | `check_free.py`, `check_large.py` |
| (7), all $`\alpha`$, $`n`$ to 350 | `allalpha.py` | `check_allok.py` |
| (7) fails at $`n=352`$ | not used | `n352.py`: `progB.py`, and an exact count of paths in whole numbers |
| (7) fails, $`n`$ to 30000 | `failall.py`; larger $`n`$ on paper | `check_fail.py` |
| First and last failure | `ranges.py`, `fixed_large.py` | `check_ranges.py` (all $`n\ge100`$, for $`\alpha=1/500`$ and $`1/1000`$) |
| G, $`n`$ to $`10^6`$ | `stairG.py` | `check_G.py` |
| G, $`n`$ above $`10^6`$ | `largeG.py`, `closedG.py` | `check_freeG.py`, `check_largeG.py`, `check_closedG.py` (a grid only) |

**What they share.** Beyond $`t=4194304`$ both rest on Lemmas 5 and 6 of the proof, so an error there would hurt both. All programs on the B side share `progB.py`. For the two failures just below the range of Theorem 1 ($`n=10772`$ and $`11973`$, `sharp.py`), the upper bound for (7) is computed once and used for both programs. Both sides use the library mpmath for the normal distribution.

## Credit

* **The rule and formula (7):** Ronald L. Rivest, [*ClipAudit: A Simple Risk-Limiting Post-Election Audit*](https://arxiv.org/abs/1701.08312), arXiv:1701.08312 (2017). The advice to round $`n`$ up, which relies on the growth with $`n`$, is there. The statement that a tie is the worst case, and the step to several candidates, are there too, the latter with credit to Philip Stark.
* **The worst case, proved:** Huang, Rivest, Stark, Teague and Vukcevic (2020) and Vora (2019), linked above.
* **Bounds that grow like the iterated logarithm:** Howard, Ramdas, McAuliffe and Sekhon, linked above. The first bound of our Lemma 5, for one block of time, is also theirs (proof of their Theorem 1).
* **What we add, as far as we found:** the proved range of (7) and its exceptions, a proof that the risk grows with $`n`$, the step to any number of invalid ballots, and the formula $`G`$ with its proof.

The search was limited. In particular, papers that cite these works were not searched. Details are in [PRIOR_WORK.md](PRIOR_WORK.md).

## Limits

* The model assumes that ballots are drawn uniformly at random without replacement and read correctly.
* Upper bounds for odd $`n`$ use the paper's convention, one vote more for A. The true worst case for odd $`n`$ is one vote more for B, which has a smaller risk (Theorem C).
* The proof is computer-assisted. Whoever trusts it trusts two programs, a compiler and the libraries numpy and mpmath.
* $`G`$ is proved from $`n=100`$ on only.

## Running the checks

From this folder. Needs a C++ compiler (g++) and Python 3 with numpy and mpmath. No network.

| Command | What it does | Time |
|---|---|---|
| `bash verify.sh` | A selection, listed below | 2 to 4 minutes |
| `bash verify.sh full` | Makes every table and certificate again, checks all of them with both programs, and compares them with the published files | about 1.5 hours, on our other machine 2.5 hours |

Times are for 4 cores. Memory stays below 3 GB. Set `PYTHON` or `CXX` to choose another interpreter or compiler. If a tool is missing, the script says so and ends with code 77.

**The selection:** exact counts of paths in whole numbers against both programs (774 cases, $`n`$ up to 350); 4800 random cases of Theorems A, B and C straight from the definition; the certificates for (7) up to $`n=20000`$, for $`G`$ up to $`n=20000`$, and for the failures up to $`n=6000`$; the failures at 10772 and 11973; the case $`n=352`$; the range above $`10^6`$ for (7) by program B; the closed ends; the numbers in the tables above. It also alters 16 certificates and statements, one at a time, and requires that each is rejected.

The logs of the full run are in [checks/logs/](checks/logs/). Only `gap2356.log` comes from a separate run. In `mid0.log` and `mid1.log` a line "failed" lists blocks of $`n`$ that were too long for the staircase and are cut in two; the last such line is empty. The certificates are compressed with xz, and the programs read them directly. The programs in `audit/programs/` are the referee's. They are not part of `verify.sh`.
