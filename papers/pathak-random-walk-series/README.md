# How long does a fair game keep you ahead?

## In short

**You play the same game again and again. It is fair on average, and no round influences another one.** After n rounds you have won or lost some amount in total. Call it S. Now keep a second account:

- If you are ahead after round n, add S/n to the account.
- If you are behind, add nothing.

**Can this second account stay finite forever?** For a coin toss it cannot, since you are ahead about half of the time. But there are fair games in which you lose a little in most rounds and win a large amount very rarely. In such a game you can be behind almost all the time. Perhaps the account then stops growing?

**No. For every fair game the account grows beyond all bounds, with probability 1.** The only exception is the game in which nothing is ever won or lost.

This is even true if one adds only S/(n√n), which is much less. **This stronger statement is the main result here.** The reason is a statement about the walk itself: again and again there is a time T such that you are ahead by at least a fixed multiple of √T, and stay so for the next T/2 rounds.

The question about S/n was entered by P. K. Pathak in 1977 in the *New Scottish Book*, a problem book kept by mathematicians in Wrocław, in the tradition of the Scottish Book of Lwów. It was printed in 1979. The answer for S/n alone also follows quickly from an older theorem of C. Stone (1969), see [below](#what-is-easy-and-what-is-not).

![Left: a sketch of a walk that goes down, jumps up by at least 4d at time T, and then stays above the level 2d for n steps. Right: 40 simulated sums, most of which stop growing early](figure/pictures.svg)

*Left: the event that the proof looks for. Right: 40 simulated accounts with S/(n√n), up to 2²¹ rounds. Most of them seem to stop. In truth they all grow beyond all bounds, with probability 1.*

**Status.** Draft, 6 pages. The proof is by hand. The main result is also **proved in Lean 4**, so a computer has checked every step of a proof of it. All proofs were found and written by AI sessions. Two other AI sessions refereed it: one the notes behind the paper, the other the paper itself. No human expert has checked the work. Details are [below](#status).

## An example that you can follow

**A fair game in which you are usually behind.** Each round costs 1. You win

| Win | 2 | 4 | 8 | 16 | ... | 2^k |
|---|---|---|---|---|---|---|
| Probability | 1/4 | 1/24 | 1/96 | 1/320 | ... | 1/(2^k · k(k+1)) |

1. **It is fair.** The average win is 2/4 + 4/24 + 8/96 + ... = 1/2 + 1/6 + 1/12 + ... = 1, and this is what a round costs.
2. **But you are usually behind.** In 69 % of the rounds you win nothing. After 1024 rounds you are ahead only with probability 0.16. For more and more rounds this probability goes to 0. A part of the average comes from huge wins that you will not see for a long time.
3. **The account.** Suppose that the first rounds bring −1, −1, +3, −1, −1, −1. Then the totals are −1, −2, 1, 0, −1, −2. You are ahead only after round 3, and you add 1/3. After that nothing is added until the next large win.
4. **Why it still grows.** When you have lost 100 in total, a win of 1024 puts you ahead by more than 900, and it takes hundreds of rounds to lose this again. All these rounds count. The theorem says that such wins come often enough, however rare they are.

This game is known from W. Feller's textbook.

**Do not trust simulations here.** The right picture belongs to a similar game, in which a much larger part of the average win comes from huge wins. After 2²¹ (about two million) rounds, 14 of 40 simulated accounts are still at 0, and 35 of them have not changed since round 2¹⁵. One would guess that they stay finite. But 14 % of the average win comes from wins above 2⁶⁰, and no simulation will ever show one of these. We use no simulation as evidence.

## The result

Let X₁, X₂, ... be independent random variables with the same distribution (also called the *law* of X), integrable, with mean 0 and not all 0. Let Sₙ = X₁ + ... + Xₙ, and let Sₙ⁺ be Sₙ if this is positive, and 0 otherwise.

**Theorem.** There is a constant c > 0 such that, with probability 1, there are infinitely many T with S_k ≥ c√T for all k from T to 3T/2. Consequently the sum of Sₙ⁺/n^(3/2) over all n is infinite with probability 1.

- **The exponent 3/2 cannot be raised in a statement for all such X.** If the variance is finite, then the sum of Sₙ⁺/n^s is finite for every s > 3/2. For a single law with infinite variance a larger exponent may be possible.
- **Mean zero.** For integrable X, the sum of Sₙ⁺/n is finite with probability 1 exactly if the mean is negative or X = 0. The same holds with n^(3/2).
- **Symmetric laws** need no mean at all: if X and −X have the same distribution and X is not 0, then the theorem holds.

The question, Problem 931 of the New Scottish Book (17 May 1977) and P 1059 in Colloquium Mathematicum, reads:

> Does there exist a sequence (Xₙ) of independent and identically distributed random variables with E Xₙ = 0 and for which Σ Sₙ⁺/n < ∞ with probability 1, where Sₙ⁺ = max(0, X₁ + ... + Xₙ)?

The answer is no, except for X = 0.

## How the proof works

1. **Look at the times n = 8, 64, 512, ...** For each n take a depth b such that the walk goes below −b with probability about 99 %.
2. **If b is small compared with √n** for infinitely many n, then the walk is high often enough, because a random walk cannot stay in a short interval.
3. **Otherwise the walk usually makes a long decline.** The game is fair, so something must balance it, and only wins larger than 2b can do this. So the part of the average win that comes from such wins is at least b/(2n).
4. **Suppose that large wins come too rarely.** Then the part of the average that comes from wins above a level u hardly shrinks when u grows. But it has to go to 0, because the average is finite. This is a contradiction.
5. **So large wins come often enough.** Each time there is a fixed chance that the walk was not too deep before and does not fall too fast afterwards. Then the account grows by a fixed amount.

### What is easy and what is not

A theorem of C. Stone says, as far as we remember it, that such a walk exceeds every multiple of √n infinitely often. We could not get the paper to check the wording. After such a time T the walk stays high for about √T rounds, and this is enough for S/n. The paper has the details. For S/(n√n) one needs about T rounds, not √T, and this is where the work lies. The proof of our theorem does not use Stone's theorem.

**What stays open.** For which weights a(n) is the sum of a(n)·Sₙ⁺ always infinite? It is necessary that the sum of a(n)·√n is infinite. We do not know whether this is enough.

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 6 pages. **Start here.** Section 1 has the result, Section 2 the idea, Sections 3 and 4 the proof, Section 5 symmetric laws, Section 6 the theorem of Stone, Section 8 searches and status |
| [lean/](lean/) | The proof of the main result in Lean 4 with Mathlib. Its README says how to read the statement and how to check it |
| [check/run.sh](check/run.sh) | Runs all tests and compares with the stored output in [check/logs](check/logs) |
| [check/check.py](check/check.py) | The tests, with planted errors |
| [check/walk.py](check/walk.py) | The simulation for the right picture |
| [figure/figure.py](figure/figure.py) | Draws the pictures |

## Check it yourself

```sh
sh check/run.sh        # less than a minute, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

The first line needs Python 3.9 or later and no packages. The variable `PYTHON` selects the Python program. The script

- tests the three inequalities behind steps 3 and 4 with exact fractions, for 41 fair games and 2009 cases (1435 cases for one of the three);
- tests the bound for the event in the left picture exactly, for up to 4 rounds per block, and the constants of the proof;
- plants twelve errors, which have to be noticed;
- repeats the simulation with a fixed seed.

If something is wrong, the script stops with a line `CHECKS FAILED` and a non-zero exit code. **These are tests, not a proof.**

## Credit and prior work

- **The question:** P. K. Pathak, *P 1059*, Colloq. Math. 40 (1979), 349.
- **Growth of random walks:** C. J. Stone, *The growth of a random walk*, Ann. Math. Statist. 40 (1969), 2203–2206, [doi:10.1214/aoms/1177697300](https://doi.org/10.1214/aoms/1177697300). Not read, quoted from memory.
- **The size of Sₙ without the sign:** M. J. Klass, D. Li, A. Rosalsky, J. Theoret. Probab. 35 (2022), 1556–1573, [doi:10.1007/s10959-021-01101-9](https://doi.org/10.1007/s10959-021-01101-9). By the abstract, their criterion gives the divergence for \|Sₙ\| in place of Sₙ⁺. Only the abstract was read.
- **Earlier papers on such series, not read:** L. H. Koopmans, N. Martin, P. K. Pathak, C. Qualls, Ann. Probab. 2 (1974), 546–550, [doi:10.1214/aop/1176996674](https://doi.org/10.1214/aop/1176996674); V. F. Gaposhkin, Math. Notes 20 (1976), 852–857, [doi:10.1007/BF01098902](https://doi.org/10.1007/BF01098902); C. Deo, Canad. J. Statist. 6 (1978), 91–94.
- **The example:** W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, Chapter X. Cited from memory; the paper has a short proof.

**What the searches found.** On 24 December 2026 we searched zbMATH, DataCite, OpenCitations, the web (one extended search), the problem pages of Colloquium Mathematicum as far as we could get them, and public lists of recent proofs made with AI. We found no answer to the question and no statement like the theorem in these places. The papers marked "not read" may contain a remark on it. GitHub, Crossref and Google Scholar were not searched. If you know of earlier work, please open an issue.

## Status

- **The proof was found by one AI session.** A second session read it line by line.
- **The notes were refereed by another AI session** (also a Claude model) on 24 December 2026. It proved every step again and found no gap. It asked for changes of the wording, which are included. It pointed out the theorem of Stone and the short argument for S/n, and it proposed the result on symmetric laws and the example of the right picture.
- **When the paper was written,** a further AI session proved every statement again. It added a short proof of a known estimate that was only quoted before, and the calculation for the example above. These parts, the symmetric case and the short argument for S/n have had fewer readers than the main proof.
- **The text of the paper was refereed by a further AI session** on 24 December 2026. It proved every step by hand again, before it read the notes, and found no gap. It repeated the simulation with its own program. It planted twelve more errors in the programs; three of them were not noticed, and one test was made sharper. It corrected a false sentence about the game of the right picture, the lemma numbers in the programs, one count of tests and some wording.
- **In Lean 4** ([lean/](lean/)): Theorem 1, the corollary for all weights that are at least n^(−3/2), and the answer to the question of Pathak, without gaps (`sorry`) and with the three standard axioms only. An AI session wrote this proof, and another one compared the statement with Theorem 1. The proof in Lean uses other tools in some places. Symmetric laws without a mean, the part on Stone's theorem and the remarks are not in Lean.
- **Not done:** a comparison with the printed text of Stone's theorem.
- No peer review, no human expert.

## Use of AI

The proof, the programs, the search for prior work and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite P. K. Pathak for the question.

This work is at [github.com/12fn/open-math-progress](https://github.com/12fn/open-math-progress/tree/main/papers/pathak-random-walk-series).

## Licence

Code, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
