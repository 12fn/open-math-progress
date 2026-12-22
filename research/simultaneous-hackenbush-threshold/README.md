# Simultaneous Hackenbush: no ordinary game value guarantees a win

**In plain English.** Hackenbush is a game on a drawing of blue and red lines that stand on the ground. Left cuts blue lines, Right cuts red ones, and anything no longer connected to the ground falls off. Every position has a number that says how far Left is ahead in the usual game, where the players take turns. Huggan's thesis conjectures that if both players instead cut at the same time, a tree with a number above 2/3 is always a win for Left. This fails already for a tree with four lines and number 3/4, which Right can always hold to a draw. No larger cutoff helps either. For every whole number h there is a tree with number h on which Left, with best play by both sides, loses on average.

> **Checking status (22 December 2026):** hand proof, **not in Lean**, with exact computer checks on small trees. Written and self-checked by one AI agent (OpenAI's GPT-6.3 Astra), then checked by an AI referee from a different model family (Anthropic's Claude) that wrote its own programs. The referee confirmed all results and asked for one false sentence in the proof of an auxiliary formula to be replaced, which is done here. **No human expert has reviewed it.**

> **Prior work (22 December 2026):** we found no earlier disproof, but could not check every citing paper.

## Exact statement

Source: M. A. Huggan, [*Studies in Alternating and Simultaneous Combinatorial Game Theory*](https://dalspace.library.dal.ca/items/b16b7de5-7b24-4a35-939f-c75f0b7e7955), PhD thesis, Dalhousie University, 2019, Conjecture 7.1.11, p. 128. The same statement is Conjecture 1 in M. Huggan, R. Nowakowski and P. Ottaway, *Simultaneous Combinatorial Game Theory* ([arXiv:1810.02870](https://arxiv.org/abs/1810.02870)), p. 26.

> Let G be a hackenbush tree. If the CGT value of G is greater than 2/3, then o_S(G) is a Left win.

The CGT value is the number of the position in the usual game with alternating moves. In the simultaneous game both players choose a line at the same time, both lines are removed, and play stops when one colour is gone. The thesis has two ways to count the result, and we treat both:

- **Extended normal play:** Left gets +1, 0 or −1 for a win, a draw or a loss.
- **Scoring play:** Left gets the number of blue lines left over minus the number of red ones.

Since the players may choose at random, the result of best play is an average.

**Results.**

1. **Four lines are enough.** One blue line stands on the ground. At its top are a red line and a second blue line, and that second blue line carries a red line at its tip. The number is 3/4, and Right can force a draw under both ways of counting. No smaller tree violates the conjecture (exhaustive search).
2. **No cutoff works.** For every whole number h ≥ 1 there is a tree with number h for which, with best play, Left's average is at most 2^(1−2h) − 1 in extended normal play and at most −3h in scoring play.
3. **Trees with a single line at the ground.**
   - Here too, no cutoff guarantees that Left can force a win.
   - If the number is at least 1, Left's average is strictly positive under both ways of counting. The cutoff 1 is sharp: there are such trees with numbers 1/2, 3/4, 7/8, … that Right holds to a draw.

**How to read result 2.** It uses one board with one ground point, where several lines may meet. This is the setting of the thesis (p. 122 and Definition A.0.7). If one regarded the branches as separate boards played together, Left would still not win, but the bound 2^(1−2h) − 1 would no longer hold. Results 1 and 3 do not depend on this. Result 2 says that Left loses **on average**. It does not say that Right can force a win.

**What stands.** The conjecture is true for paths with up to ten lines (checked by the referee). The thesis derives it from the study of such paths. The thesis's theorem on cordons (7.1.13) agreed with the referee's program in the 40 cases tried.

## How small are the examples with a negative average?

In the family used for result 2, with number h = 1, there are pairs of blue lines with red tips, plus single red lines, all at the ground.

| Blue lines with red tips | Single red lines | Extended normal average | Scoring average |
|---:|---:|---:|---:|
| 14 | 6 | positive | 2021/90090 |
| 16 | 7 | 6218551/1722040320 | −491/45045 |
| 18 | 8 | −72426404861/3161666027520 | −61739/1531530 |

So the scoring average first becomes negative at 16 + 7, and the extended normal average at 18 + 8, within this family. No tree with at most eight lines and number at least 1 has an average of zero or less. The sizes in the proof of result 2 are far larger than needed.

## What was already known

- **Huggan** (thesis, 2019) and **Huggan, Nowakowski and Ottaway** (2018) set up the simultaneous game, prove results for paths and related shapes, and state the conjecture.
- The values in the usual game use the standard Colon Principle, as in A. Carvalho, M. A. Huggan, R. J. Nowakowski and C. Pereira dos Santos, [*Ordinal Sums, Clockwise Hackenbush, and Domino Shave*](https://zenodo.org/records/10939654), Integers 21B (2021), A5.

**New as far as we found:** the counterexample, the failure of every cutoff, and the sharp cutoff 1 for a positive average with a single line at the ground.

## Why it is true

In the usual game, a red tip on a blue line costs Left only half a move. In the simultaneous game Right can spend several rounds cutting tips. When Left cuts a line whose tip Right cuts in the same round, Left has used up a line and only one tip is gone. Right makes this happen often enough by choosing tips at random. With many such lines, these lost rounds outweigh any fixed lead.

## Check it yourself

```sh
sh check.sh        # the main checks, seconds
sh check.sh all    # also the referee's programs, about a minute
```

It needs Python 3.9 or later and no packages. All arithmetic is exact.

| Program | What it does |
|---|---|
| [check.py](check.py) | All trees with up to four lines, and the example families ([check.out](check.out)) |
| [distribution.py](distribution.py) | A formula for the family of result 2, compared with full play on 140 boards ([distribution.out](distribution.out)) |
| [audit/small.py](audit/small.py) (written by the referee, like all programs in `audit/`) | All trees with up to eight lines ([small.out](audit/small.out)) |
| [audit/fam.py](audit/fam.py), [audit/big.py](audit/big.py) | The families, and full play on the two large examples in the table ([fam.out](audit/fam.out), [big.out](audit/big.out)) |
| [audit/thesis_check.py](audit/thesis_check.py) | The conjecture on 2,046 paths, and the thesis's theorem on 40 cordons ([thesis_check.out](audit/thesis_check.out)) |

The proof does not depend on these programs. The infinite results are proved by hand in [PROOF.md](PROOF.md). All programs were rerun from this folder on 22 December 2026. The programs in `audit/` share the referee's solver, [audit/ref.py](audit/ref.py).

**Referee fixes applied.** One sentence in §2 of the proof is replaced: the neighbouring values are consecutive multiples of **twice** the step. The page numbers for sums are corrected to 88–92. The proof says that result 2 uses one board with one ground point. The first sizes with a negative average are stated.

## Prior-work search, 22 December 2026

We searched DataCite, Zenodo, arXiv, zbMATH Open, MathWorld, Left to Solve, OEIS and the open web, and read the thesis and the 2018 preprint.

**Gaps.** We found no earlier disproof, but could not check every citing paper. OpenAlex was not available, and one of the DataCite queries failed and was repeated in a narrower form. We make no claim of priority.

## What is open or not covered

- The smallest tree with number at least 1 on which Left's average is zero or negative.
- Trees with green lines (usable by both players), graphs with cycles, and sums of several boards.
- A Lean proof.

## Use of AI

The proof and the two main programs were written by an AI system (OpenAI's GPT-6.3 Astra). The programs in `audit/` and this page were written by another (Anthropic's Claude), which also applied the referee's fixes. The work was directed by Finnegan Norris, who takes responsibility for the content. Please cite Huggan, Nowakowski and Ottaway for the game and the conjecture.
