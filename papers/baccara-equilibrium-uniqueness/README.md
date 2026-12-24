# Baccara: is there only one optimal way to play?

## In short

**The game.** In baccara chemin de fer, Player and Banker get two cards each, and only the last digit of the sum counts (ace = 1; ten, jack, queen and king = 0). A total of 8 or 9 with two cards ends the game at once. Otherwise Player may take a third card, face up, and then Banker may take one too. The higher total wins, and equal totals are a tie. In a casino the house keeps a share of Banker's wins, usually five percent.

**When is there a choice?** Player must draw with a total of 0 to 4 and must stand with 6 or 7. With a total of 5 Player is free. Banker is always free. We assume that each side looks at its own two cards, not only at their total. This is called Model B3.

**What an equilibrium is.** It is a pair of strategies, one for each side, such that neither side can do better by changing only its own strategy. A strategy may use chance.

**Why uniqueness matters.** A game can have several equilibria, and a choice that is right in one of them can be wrong in another. Only if there is a single equilibrium can one say what "the" optimal play is.

**What was known.** S. N. Ethier and J. Lee (2023) found an equilibrium for every number of decks and every commission up to ten percent. They wrote that they were unable to prove that it is the only one.

**What is shown here: it is the only one, for every number of decks and every rational commission from 0 to 10 percent.** Five percent is included, and so is the game without commission. Among the irrational commissions there are exactly 17 exceptions, each for one number of decks and one commission. In these, Player's strategy is still the only one, but Banker has some freedom.

**The hand with the coin toss.** Player must leave exactly one hand to chance: **an ace and a four.** With six decks and five percent, Player draws a third card with probability **0.6087** (exactly 221683/364176).

| Player's hand (total 5) | Optimal play |
|---|---|
| ten, jack, queen or king with a five | draw |
| **ace and four** | **draw with probability 0.6087** (six decks, five percent) |
| two and three | stand |
| six and nine | draw |
| seven and eight | draw |

**Status.** Draft, 6 pages. The proof is **computer-assisted**: a short argument by hand reduces the question to finitely many inequalities, and a program checks them with exact fractions. It was found by one AI session and refereed by another one, and this text was refereed by a further one. No human expert has checked the work. Details are [below](#status).

This is mathematics, not advice on gambling.

## Banker's strategy

Banker sees Player's third card. For six decks and five percent, the only equilibrium strategy is this one (D = draw, S = stand):

| Banker's total | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | Player stands |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 0, 1, 2 | D | D | D | D | D | D | D | D | D | D | D |
| 3 | D | D | D | D | D | D | D | D | S | D | D |
| 4 | S | S | D | D | D | D | D | D | S | S | D |
| 5 | S | S | S | S | * | D | D | D | S | S | D |
| 6 | S | S | S | S | S | S | D | D | S | S | ** |
| 7 | S | S | S | S | S | S | S | S | S | S | S |

The columns are the value of Player's third card.

- \* Stand with (1,4) and (2,3). Draw with (0,5), (6,9) and (7,8).
- \*\* With a card of value 0 and a six, draw with probability 0.5135 (exactly 18885571/36781056). Draw with (8,8). Stand with (1,5), (2,4), (3,3) and (7,9).

This table is due to Ethier and Lee. Other numbers of decks have small changes in a few places.

## The result

**Theorem.** Let d ≥ 1 be the number of decks and 0 ≤ α ≤ 1/10 the commission.

- **Player.** In every equilibrium, Player draws with (0,5), (6,9), (7,8), stands with (2,3), and draws with (1,4) with one certain probability p.
- **Uniqueness.** The equilibrium is unique, except for 17 pairs (d, α). In all 17 pairs α is irrational.
- **The exceptions.** There, Banker is indifferent at two decisions instead of one. The equilibrium strategies of Banker are the mixtures of four pure strategies that keep Player indifferent with (1,4). They form a quadrilateral. Its corners are four strategies already found by Ethier and Lee.

The formula of Ethier and Lee for d ≥ 2 is

$$p=\frac{(12d-1)(16d^2-14d+1)+8\alpha d(112d^2-24d+1)}{32d^2(11d-1)-16d^2\alpha(12d-1)}$$

and p = (4 + 203α)/(2(38 − 21α)) for a single deck. The exceptions, rounded:

| Decks | Exceptional commission α |
|---|---|
| 1 | 0.0655294 |
| 2 | 0.0046904, 0.0281623 |
| 3 | none |
| 4 | 0.0120709 |
| 5 | 0.0392263 |
| 6 | 0.0569147 |
| 7 | 0.0693518 |
| 8 | 0.0244435, 0.0785740 |
| 9 | 0.0056651, 0.0763202, 0.0856851 |
| 10 | 0.0544215, 0.0913356 |
| 11 | 0.0932285, 0.0959335 |
| 12 | 0.0997480 |
| 13 or more | none |

## How the proof works

1. **Single decisions.** Player has 5 free decisions and Banker has 484. In every play at most one of each comes up. So the payoffs are simple sums, and only the drawing probability of each decision matters.
2. **Without commission** the game is zero-sum: what one side wins, the other one loses. Then uniqueness is easy to check.
3. **With commission** this fails, but only a little. We may multiply Banker's gain at each decision by a positive number. This does not change the equilibria. We choose the numbers so that everything that belongs to Player's hand (1,4) becomes exactly zero-sum.
4. **The rest is small.** For the four other hands a small error stays. If it is smaller than what Player loses by a wrong decision with this hand, all equilibria have the same strategy of Player. It is never more than 4.3 percent of this loss.
5. **The computer** checks this and the signs of all gains: for 1 to 12 decks one by one, and for all d ≥ 13 at once, because all numbers are polynomials in d.

**What stays open.** Commissions above ten percent. By computation, the same picture holds up to α = 5/34 (about 14.7 percent) for 2 to 40, 60, 100 and 1000 decks. We have not proved this for all d. For still larger commissions the equilibrium changes its form.

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 6 pages. **Start here.** Section 1 has the statement, Section 3 the lemma, Section 4 the proof, Section 5 the computation, Section 7 searches and status |
| [check/run.sh](check/run.sh) | Runs both programs and compares with the stored output in [check/logs/](check/logs/) |
| [check/proof.py](check/proof.py) | **The computer part of the proof** |
| [check/baccara.py](check/baccara.py) | The rules of the game and the payoffs |
| [check/check.py](check/check.py) | Tests, with planted errors |

## Check it yourself

```sh
sh check/run.sh        # less than a minute, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

You need Python 3.9 or later and no packages. The variable `PYTHON` selects the Python program. All arithmetic is exact. The programs were written by the AI session that wrote the paper. No code of the other sessions is used.

- `proof.py` checks the five conditions (A) to (E) of the paper for all d ≥ 1 and all α from 0 to 1/10. The proof needs this program.
- `check.py` deals the cards one by one for random strategies and compares the payoffs. It compares with the tables of Ethier and Lee. It tests the lemma on small random games, where all equilibria are found by brute force. It plants 11 errors, for example a wrong number of tens or a commission on the wrong side, and all have to be noticed. These are tests, not a proof.

## Credit and prior work

- **The equilibrium, the exceptional commissions, the four strategies of Banker there, and the question of uniqueness:** S. N. Ethier and J. Lee, *A game-theoretic analysis of baccara chemin de fer, II*, Games 14(5) (2023), 63, [doi:10.3390/g14050063](https://doi.org/10.3390/g14050063), [arXiv:2308.00118](https://arxiv.org/abs/2308.00118). They also proved uniqueness, with rare exceptions, for the simpler Model B2, where Player sees only the total.
- **The game without commission:** S. N. Ethier and C. Gámez, *A game-theoretic analysis of baccara chemin de fer*, Games 4(4) (2013), 711–737.
- **The lemma** is elementary, and we do not claim it. Relatives are the uniqueness theorem of J. B. Rosen (1965) and the strategically zero-sum games of H. Moulin and J.-P. Vial (1978).

Only the uniqueness, and with it the full list of equilibria, is added here.

**A small misprint.** In the 2 × 4 matrix on page 21 of the journal version of the 2023 paper, the entry 1,939,185,798 should be 19,391,857,983. The last digit is missing. The results there are right.

**What the searches found.** On 24 December 2026 we searched DataCite, OpenCitations, zbMATH, the web, and public lists of recent proofs made with AI. We found no proof of uniqueness for Model B3 in these places. GitHub, Crossref, Google Scholar and the publication list of S. N. Ethier were not searched. If you know of earlier work, please open an issue.

## Status

- **The proof was found by one AI session.**
- **It was refereed by another AI session** (also a Claude model) on 24 December 2026, with its own programs. The verdict was "sound with fixes". The fixes are included: one missing step (that every point of the quadrilateral is an equilibrium) and more precise wording. It also observed that the exceptional commissions are irrational.
- **A third AI session wrote this text.** It proved every step again and wrote a third set of programs, the one in `check/`.
- **A fourth AI session refereed this text** (also a Claude model) on 24 December 2026. It proved every step again and found no gap. It asked for corrections of the wording, which are included. Its own programs, written from the rules, confirmed the conditions for 1 to 40 decks one by one and for all d ≥ 13 at once. All four sets of programs agree.
- No peer review, no human expert. Nothing is proved in Lean.

## Use of AI

The proof, the programs, the search for prior work and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Ethier and Lee for the equilibrium and the question.

This work is at [github.com/12fn/open-math-progress](https://github.com/12fn/open-math-progress/tree/main/papers/baccara-equilibrium-uniqueness).

## Licence

Code and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
