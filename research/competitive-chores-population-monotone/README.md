# When one more helper makes your chores worse

> **Checking status (22 December 2026):** written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no error in the mathematics, asked for corrections to credit and scope (all applied) and supplied the shorter example used below, which was then checked by hand by another AI session. Not yet re-checked on our other machine. **No human expert has reviewed it.**

**The competitive rule for dividing chores can hurt someone when a new person joins, so no selection from it is population monotone.** This proves a conjecture of Bogomolnaia, Moulin, Sandomirskiy and Yanovskaia. A second result answers one case of a question in the same paper. With two chores and $`n\ge2`$ people whose costs are independent exponentials of a common rate, there is more than one competitive outcome with probability exactly $`1-1/n`$.

**Links:** [proof](proof.md) · [prior work and credit](PRIOR_WORK.md) · [scope of the Lean proofs](lean/faithfulness.md) · [referee report](audit-opus/AUDIT.md)

## In plain words

Some people must share a fixed pile of chores. The chores can be split into parts, and each person dislikes them to different degrees. A well-known fair method works like a small market:

* Each chore gets a price, which is the pay for doing all of it.
* Everybody must earn the same amount, one unit.
* Everybody picks the cheapest way to earn it, meaning the least unpleasant mix of chores.
* The prices must be such that together these choices cover every chore exactly once.

A division that arises this way is called *competitive*. There may be several.

Now one more person joins, and the pile of chores stays the same. There is less work per head, so one would hope that nobody ends up worse off. This property is called *population monotonicity*. We give an example with two chores in which it fails. Three people become four, and one of the first three is worse off. In the example there is only one competitive outcome before and only one after. So nothing can be repaired by choosing among several outcomes, or by drawing one at random.

## The example

There is one unit of each of two chores. The table shows how unpleasant it is to do all of a chore.

| Person | Chore one | Chore two |
|---|---|---|
| A (joins later) | 7 | 13 |
| B | 7 | 13 |
| C | 12 | 13 |
| D | 12 | 13 |

| | Before: B, C, D | After: A, B, C, D |
|---|---|---|
| Only competitive prices | $`(36/25,\ 39/25)`$ | $`(7/5,\ 13/5)`$ |
| What B does | 25/36 of chore one | 1/2 of chore one and 3/26 of chore two |
| B's disutility (total unpleasantness) | $`175/36\approx4.86`$ | $`5`$ |
| What C and D each do | 11/72 of chore one, 1/2 of chore two | 5/13 of chore two |
| Disutility of C and D | $`25/3`$ | $`5`$ |

B and the newcomer A both prefer chore one. Once they compete for it, its price falls from 1.44 to 1.40, and B pays more in effort for the same earnings. C and D gain a lot, but B loses.

The numbers in the table are easy to check. That no other prices work takes a few more lines, given in full in [proof.md, section 2](proof.md#2-one-person-joins). The example does not depend on A and B being alike. The rows (35,65), (48,52), (60,40) joined by (30,70) also have one competitive outcome before and after, and the person with costs (35,65) goes from $`875/36\approx24.31`$ to 25. Small changes to these last numbers do not matter, so such examples are not isolated.

## Exact statements

The source is Bogomolnaia, Moulin, Sandomirskiy and Yanovskaia, [*Dividing bads under additive utilities*](https://doi.org/10.1007/s00355-018-1157-x), *Social Choice and Welfare* 52 (2019), 395–417 ([journal text](https://d-nb.info/1171982321/34)). An outcome is recorded as its *disutility profile*, the list of everybody's disutilities. The set of competitive profiles of a problem $`Q`$ is written $`F^c(Q)`$. A *single-valued selection* picks one competitive profile for every problem.

**Theorem 1.** No single-valued selection of the competitive rule is population monotone. This is already true for two divisible chores and strictly positive costs. One entry, from three people to four, is enough, and the competitive profile can be unique before and after. The same example rules out lotteries over competitive profiles, compared by expected disutility.

At the end of §6 the authors write "we conjecture that no single-valued selection of this rule satisfies it", where "it" is population monotonicity. Theorem 1 proves this. Their introduction already says that this property "cannot be satisfied for any selection of the C rule, except in a local sense". No proof is given there, and §6 states it as a conjecture.

**Theorem 2.** Take one unit of each of two chores and $`n\ge2`$ people. Let the costs $`(a_i,b_i)`$ be positive and random, such that the numbers $`a_i/(a_i+b_i)`$ are independent and uniform on $`(0,1)`$. This holds when all costs are independent and exponential with a common rate. Then

```math
\Pr\{|F^c|=2j-1\}=\frac{n!\,j}{(n-j)!\,n^{j+1}},\qquad 1\le j\le n,
```

and other values have probability zero. In particular the outcome is unique with probability $`1/n`$.

This answers one case of a question the authors ask in §5, after their Theorem 1: "if disutilities are generated by a simple random process, how likely is it that $`F^c`$ is multi-valued?" Their question is open-ended and covers any number of chores. Our formula is for two chores and this one model.

**Why the formula holds.** Divide the interval from 0 to 1 into $`n`$ equal bins and place the numbers $`a_i/(a_i+b_i)`$ in them. Let $`J`$ be the number of $`k`$ from 1 to $`n`$ for which the first $`k`$ bins hold exactly $`k`$ numbers. Almost surely there are $`J`$ competitive profiles in which exactly one person does some of both chores, and $`J-1`$ in which nobody does. That makes $`|F^c|=2J-1`$ in all. The distribution of $`J`$ is classical. The average number of competitive profiles is $`2\sum_{j=1}^{n}\frac{n!}{(n-j)!\,n^j}-1`$, which grows like $`\sqrt{2\pi n}`$.

For independent draws from any other distribution of $`a_i/(a_i+b_i)`$ without atoms, [proof.md, section 5](proof.md#5-general-bin-probabilities) gives an exact recursion. The value $`1-1/n`$ belongs to the uniform case only.

## What Lean proves and what it does not

Lean 4 with Mathlib checks these parts:

* **The example.** Both markets are defined with real prices, individual bundles, individual optimization and full coverage of both chores. Lean proves that B is worse off in *every* competitive outcome after entry than in *every* one before, and that such outcomes exist in both markets.
* **The counting.** For every possible path of bin counts, the two kinds of price in the argument above number $`2J-1`$ in all. The weighted count over all bin occupancies has the closed form in Theorem 2, for every $`n`$ and $`j`$.

These steps are proved on paper only: the passage from the example to an arbitrary selection or lottery, the uniqueness of the prices, the link between competitive prices and bins for general $`n`$, the fact that different prices give different profiles, everything about random variables, and the recursion for other distributions. See [lean/faithfulness.md](lean/faithfulness.md).

## Credit

* **The model and both questions** are from the paper above. So is the description of competitive prices for two chores.
* **The law of** $`J`$ **is not new.** Endre Csáki and Gábor Tusnády published it in 1972. J. S. Rao and R. C. Tiwari printed it again in 1983 in this exact form. The value $`1-1/n`$ was also a problem in the 1970 Miklós Schweitzer competition. The same numbers count the cyclic points of a random mapping and are in the OEIS as [A066324](https://oeis.org/A066324) and [A243203](https://oeis.org/A243203).
* **What we add** is the example, and the identity $`|F^c|=2J-1`$ that links the market to the classical law.

We found no earlier proof of the conjecture and no earlier statement of the equilibrium count. The search was limited, and we do not claim to be first. Details are in [PRIOR_WORK.md](PRIOR_WORK.md).

## Limits

* Both results are about two chores. An example with two chores is enough to refute monotonicity for the rule as a whole. The probability formula says nothing about three or more chores.
* The example has three people before and four after. We do not know whether monotonicity can fail when a third person joins two. An exact computer check of 17,122 cost tables with three people in total found no failure. That is evidence, not a proof.
* We read the 1972 article only through Csáki's 1974 survey.

## Running the checks

From this folder, run `bash verify.sh`. The Python programs need only the standard library. The Lean step needs a checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) with a built Mathlib. Its place is read from the variable `FC`, and the default is `~/lean/formal-conjectures`. We used Lean 4.33.1.

| Command | What it checks |
|---|---|
| `python3 check_entry.py` | Both one-entry examples: that the competitive price is unique, that the listed divisions are competitive, and that B is worse off. Exact fractions. |
| `python3 check_counts.py` | The table of counts for 1 to 40 people by two routes: splitting at returns for 1 to 40, and listing all bin assignments by rank for 1 to 8. For four people the counts are 64, 96, 72 and 24. |
| `python3 mutation_test.py` | That seven damaged certificates and two damaged versions of the checker are rejected. |
| `python3 audit-opus/one_entry.py` | The referee's own check of the examples. It tries every pattern of who does which chore and does not use the counting argument. It also runs the three-person search. |
| `bash lean/check.sh` | Compiles both Lean files and prints the axioms used. Only `propext`, `Classical.choice` and `Quot.sound` occur. |
| `bash verify.sh` | All of the above. |

Three further programs of the referee are not part of `verify.sh`. `audit-opus/check_edges.py` tests random small markets with ties, `audit-opus/recursion_and_smaller.py` tests the recursion and the averages, and `audit-opus/sim.cpp` is a simulation with exponential costs.
