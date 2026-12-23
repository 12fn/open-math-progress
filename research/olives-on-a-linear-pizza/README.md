# Olives on a linear pizza: Conjecture 10 of Bermond, Havet and Cosnard

**In short.** A long pizza is cut into a row of slices. On some slices lies an olive. Alice and Bob take turns, Alice first, and each may take only the slice at the left end or at the right end of what is left. Both want olives. What happens if the olives are placed at random and the row is very long?

It matters whether the number of slices is even or odd.

- **Even: Alice always gets at least half of the olives.** This is an old puzzle. The question is by how much she wins on average. For one, two and three olives she gets on average 1, 1.5 and 2.25.
- **Odd: now Bob has the advantage.** The question is how likely it is that Alice still gets half.

In 2022 Jean-Claude Bermond, Frédéric Havet and Michel Cosnard conjectured from the cases up to six olives that with many olives Alice's share comes down to one half in the even case, and that her chance to get half goes to 0 in the odd case. **Both parts are true.** More exactly, for k olives:

1. **Even case.** Alice's average lies between k/2 + m/2 and k/2 + m. Here m is the average distance from the start after k steps of a random walk (a coin decides each step, left or right). It is about $`0.8\sqrt k`$. So Alice's advantage is of the size of the square root of k, neither more nor less.
2. **Odd case.** For an even number k = 2p of olives, her chance to get at least half is in the limit at most $`\binom{2p}p/4^p`$, which is less than $`1/\sqrt{\pi p}`$. (For odd k the chance is 0 in the limit.)

**An example you can play by hand.** Take 8 slices with olives on 2, 3, 6 and 8:

```
 1   2   3   4   5   6   7   8
 .   o   o   .   .   o   .   o
```

- **Alice can get three olives.** She takes slice 8. Now both ends, 1 and 7, are odd. Whatever Bob takes, an even slice comes to an end of the row, and Alice takes it. In this way she gets all even slices: 2, 4, 6, 8, with three olives.
- **Bob can get one olive.** He thinks in pairs {1, 2}, {3, 4}, {5, 6}, {7, 8} and always takes the partner of the slice that Alice has just taken. If Alice begins with slice 8, he takes 7. If she takes 1 at any later time, he takes 2 and has his olive. If she goes on from the right to the end, she takes 6 and he takes 5, she takes 4 and he takes 3 and has his olive. If she begins with slice 1, he has the olive on 2 at once.

So with best play the result is 3 to 1.

**These two strategies are the whole proof.** Alice's way gives her the larger of the two groups, the olives on even and those on odd slices. With random places the difference of the two groups is like the end point of a random walk. Bob's way limits Alice's lead by the highest points of two random walks, and these are not much larger than the end point. In the odd case Alice first has to take a slice, usually an empty one, and then Bob can use Alice's strategy. Alice reaches one half only if the two groups are exactly equal, and with many olives this is unlikely.

> **Checking status (23 December 2026):** hand proof, one page, with exact computer tests. The notes behind this page were refereed once, by a separate AI session with its own programs. The verdict was "sound". The sharper two-sided bound in the even case comes from that session. Its proof was worked through again when this page was written. A second separate AI session then read all of this page, with the proof, and tested it with its own programs. The verdict was "ready with fixes", and the fixes are made here. Nothing is checked in Lean. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** we found no earlier proof. A later paper of the authors (FUN 2026) does not mention the conjecture. GitHub was searched by name and topic, code and issues, on the same day, with nothing relevant. See [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## The source

Jean-Claude Bermond, Frédéric Havet and Michel Cosnard (under the name "Hungry Coatis"), [*Grabbing Olives on Linear Pizzas and Pissaladières*](https://doi.org/10.4230/LIPIcs.FUN.2022.12), 11th International Conference on Fun with Algorithms (FUN 2022), LIPIcs 226, 12:1–12:20. On p. 12:12:

> **Conjecture 10.** Let $`C_k=\lim_{n\to\infty,\ n\text{ even}}\mathrm{col}^A_1(P_n,k)`$ and $`D_k=\lim_{n\to\infty,\ n\text{ odd}}\mathrm{win}^A_1(P_n,k)`$. Then $`\frac{C_k}k\to\frac12`$ when k → ∞ and $`D_{2p}\to0`$ when p → ∞.

Here $`P_n`$ is the row of n slices, col is the average number of olives that Alice collects, and win is the probability that Alice wins, "that is grab at least half the olives" (p. 12:4). The k olives are uniformly distributed.

## What is proved

Let $`m_k=\frac{k}{2^{k-1}}\binom{k-1}{\lfloor(k-1)/2\rfloor}`$, the mean of |W| for a random walk W with k steps. It is at most $`\sqrt k`$ and close to $`\sqrt{2k/\pi}`$.

**Theorem 1.** For every k ≥ 1

```math
\frac k2+\frac{m_k}2\ \le\ C_k\ \le\ \frac k2+m_k .
```

The upper bound holds for every even n and not only in the limit.

**Theorem 2.** For every p ≥ 1

```math
D_{2p}\ \le\ \binom{2p}p\frac1{4^p}\ <\ \frac1{\sqrt{\pi p}} .
```

The proofs are in [PROOF.md](PROOF.md). The next table shows the exact values, found by going through all parity patterns.

| k | lower bound | $`C_k`$ | upper bound | $`D_k`$ | bound for $`D_k`$ |
|---|---|---|---|---|---|
| 1 | 1 | 1 | 1.5 | 0 | |
| 2 | 1.5 | 1.5 | 2 | 0.5 | 0.5 |
| 3 | 2.25 | 2.25 | 3 | 0 | |
| 4 | 2.75 | 2.875 | 3.5 | 0.25 | 0.375 |
| 6 | 3.938 | 4.094 | 4.875 | 0.188 | 0.313 |
| 8 | 5.094 | 5.289 | 6.188 | 0.141 | 0.273 |
| 10 | 6.230 | 6.465 | 7.461 | 0.109 | 0.246 |
| 12 | 7.354 | 7.624 | 8.707 | 0.089 | 0.226 |

Up to k = 6 these values are in Table 1 of the source. For k from 4 to 12 the lower bound is not exact, because Alice can sometimes do better than the even-odd strategy. With olives on 2, 5, 7 and 10 of 12 slices the strategy gives 2, and the best play gives 3.

## What is not proved

- Whether $`(C_k-k/2)/\sqrt k`$ has a limit, and which. By Theorem 1 it stays between about 0.40 and 0.80 for large k. For k = 12 it is 0.469.
- How fast $`D_{2p}`$ really goes to 0. The computed values fall faster than our bound.
- Anything about rectangular pizzas, the "pissaladières" of the paper.

## What was known, and by whom

- **The game and Alice's strategy for even n** are classical. The source quotes them from Peter Winkler's *Mathematical Puzzles* ("Coins in a Row").
- **Bermond, Havet and Cosnard (2022):** optimal strategies for rows, the reduction of the averages to parity patterns, the values for k ≤ 6, and the conjecture.
- **Bermond, Cosnard, Havet, Kodate and Pérennes (FUN 2026):** for a related game on directed grids they state a lower bound k/2 + Ω(√k) for one player's average. Our lower bound for rows is of the same kind.
- What we add is the bound from Bob's strategy of pairs, and with it both parts of the conjecture. The tools (pairing, the reflection principle for random walks) are standard. The second part follows quickly once Alice's strategy is given to Bob.

## Check it yourself

```sh
sh check.sh        # a few seconds, needs Python 3.9
```

Set `PYTHON` to choose an interpreter.

[check.py](check.py) computes the exact values for k ≤ 12 and compares them with the bounds and, for k ≤ 6, with Table 1 of the source. It also plays all rows with an even number of slices up to 12, with best play and with Bob's strategy of pairs, and tests the bound of the odd case for all rows up to 13 slices ([check.out](check.out)). The programs test finitely many rows. The theorems rest on the proof.

## Not checked

- The full version of the paper (HAL 3623938), which contains the details of the reduction to parity patterns, was not read. Our bounds do not depend on it. The table does use the statement of the source that the result depends only on the parities.
- The quotation was compared with the text extracted from the PDF of the paper, where the layout of formulas is partly lost, and not with the page image.

## Use of AI

The notes, the programs, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Bermond, Havet and Cosnard for the question and the conjecture.
