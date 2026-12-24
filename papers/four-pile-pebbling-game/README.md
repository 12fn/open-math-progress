# The four-pile pebbling game: the exact threshold for even k

## In short

Two players share four piles of pebbles. Fix a number k. A move takes k+1 pebbles from one pile and puts k of them on another, so one pebble disappears each time. Whoever cannot move loses.

With few pebbles, some starting positions are bad for the player who moves first. Is there a total from which the first player *always* wins, however the pebbles are placed? Call the least such total the **threshold**.

**For every even k ≥ 2 the threshold is exactly 7k + 7.** For k = 2 it is 21, for k = 4 it is 35, for k = 100 it is 707. For odd k ≥ 3 there is no threshold. **The odd case is not new.** It was settled on the site [Left to Solve](https://lefttosolve.com/p/oeis-a347637) in December 2026, by M00M00M00 with a Lean proof merged on 3 December, and by remuonageru with a computer-assisted proof posted on 2 December that completes a reduction by whiteblueman.

**The approach is not new either.** Dividing the piles by k+1, describing the losing positions by the quotients and the remainders, and proving the description for all k at once by a decision procedure: remuonageru had done this for odd k ≥ 9. We found it separately, but later. New, as far as we found, is the even case.

- **Source:** K. Barker, M. DeStefano, E. Fiorini, M. Gohn, J. Miller, J. Roeder and T. W. H. Wong, [*Generalized Impartial Two-player Pebbling Games on K₃ and C₄*](https://cs.uwaterloo.ca/journals/JIS/VOL27/Wong/wong43.html), Journal of Integer Sequences 27 (2024), Article 24.5.8. The odd case is Conjecture 3 there.
- **Already known:** the thresholds 21, 35, 49 for k = 2, 4, 6 (the authors' Table 1), the threshold 23 for k = 1 (Fiorini, Lind, Woldar and Wong), and the odd case with most of what we say about its losing positions.
- **Main result here:** the value 7k + 7 for all even k at once, and the losing positions for even k ≥ 4. Also one table that covers both parities of k, and finite automata as the decision method.
- **Kind of proof:** computer-assisted. One induction step, for all k ≥ 4 together, is decided by finite automata. Two separate programs by two different AI systems agree on it.
- **Status:** one AI referee checked the proof notes and wrote the second program. Another AI referee read an earlier version of the paper, found no error in a theorem, and confirmed the induction step for all k ≥ 4 with an integer-arithmetic solver (z3), a third method. That check is not in this repository. The account of earlier work was rewritten after that and has not been refereed. Nothing here is checked in Lean, and no human expert has reviewed it.

## A tiny example

Take k = 2: a move removes three pebbles from a pile and puts two on another. Start with the piles (3, 3, 0, 0). The first player has only two kinds of moves.

| First player's move | Reply | Then |
|---|---|---|
| from one pile of 3 to the other: (0, 5, 0, 0) | move back: (2, 2, 0, 0) | no pile has three pebbles, the first player loses |
| from one pile of 3 to an empty pile: (0, 3, 2, 0) | copy the move with the other two piles: (0, 0, 2, 2) | the same |

So the first player loses. This works for every k and for every position with two pairs of equal piles. The second player copies or undoes each move. That is why no *even* total can be a threshold.

With k = 2 and 19 pebbles there is exactly one losing position left, (17, 2, 0, 0) up to order. With 21 pebbles there is none. The program [check/paper.py](check/paper.py) verifies this example.

## What is proved

The rows for odd k are mostly known, see [below](#credit-and-prior-work).

| k | Threshold | Losing positions |
|---|---|---|
| even, k ≥ 4 | 7k + 7 | described on all totals |
| k = 2 | 21 | only the threshold (finite computation, value already known) |
| odd, k ≥ 5 | none | described on all totals. On even totals from 8k + 6 on they are exactly the positions with two pairs of equal piles. At 8k + 4 there is still another one: (4k+2, 2k+1, 2k+1, 0) |
| k = 3 | none | described on all totals. The same pattern starts at 34, and the last exception is (15, 8, 8, 1) at 32 |

**What "described" means.** For k ≥ 4 there is a table of explicit conditions, but only for totals whose parity is opposite to that of k. On the other totals a position is losing exactly when none of its at most twelve moves reaches a losing position of the table. That is a test, not a formula. The table applies to all totals up to 8k + 7. Beyond that, for even k the totals alternate between "all losing" and "all winning", and for odd k the pairs of equal piles decide. For k = 3 there is a list of 114 exceptional positions, [check/k3.csv](check/k3.csv).

## How the proof works

Steps 1 to 3 follow the same idea as the earlier work of remuonageru for odd k.

1. **Divide each pile by k + 1.** A move lowers the quotient of one pile by one. The other pile gains one unit of quotient and loses one from its remainder, or, if the remainder was 0, just gets the remainder k. So the sum of the quotients never grows. For totals up to 8k + 7 it is at most 7, which leaves only 38 patterns of quotients, whatever k is.
2. **Guess the losing positions.** For each pattern a few inequalities between the four remainders and k describe them. The guess came from small solved games.
3. **Prove the guess for all k at once.** What has to be checked is one step: a position is in the table exactly when no move leads to a losing position. For each pattern this is a statement about five whole numbers, the four remainders and k, with no upper bound. Write the numbers in binary. A machine with finitely many states can read the digits and recognise a counterexample of any size. One then checks on its finite diagram that no accepting state can be reached, so there is no counterexample for any k.
4. **Read off the threshold.** Above 7k + 5 the table has only two families of positions without equal pairs, and both need odd k. So for even k nothing is left at 7k + 7, while (6k+5, k, 0, 0) still loses at 7k + 5.
5. **Odd k.** The two families end at 8k + 4. From there only pairs of equal piles survive, forever. This last step was known, and we give a proof by hand.

The paper explains step 3 for readers who have never seen an automaton.

## Guide

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 12 pages. **Start here** |
| [check/verify.cpp](check/verify.cpp), [check/automata.h](check/automata.h) | The induction step for all k ≥ 4, first program. Also a comparison with direct play for k = 4 to 15 |
| [check/rules.h](check/rules.h) | The table of conditions as the first program uses it |
| [check/small.py](check/small.py), [check/layers.py](check/layers.py) | The cases k = 2 and k = 3 in two ways, and tests for other small k |
| [check/k3.csv](check/k3.csv) | The 114 exceptional losing positions for k = 3 |
| [check/paper.py](check/paper.py) | The table typed again from the paper and compared with direct play for k = 4 to 9, Table 1 of the paper, and the example above |
| [check/referee/](check/referee/) | The referee's own programs, a second verification |
| [check/run.sh](check/run.sh) | Runs everything and compares the output with the `.log` files |

The referee's programs share no code with the first set, except those in `mutants/`, which alter copies of the first program and its table on purpose:

| Program | What it does |
|---|---|
| `uniform.cpp`, `dfa.h`, `table.h` | The induction step for all k ≥ 4 again, with different automata and a separately typed table |
| `lemma.cpp` | The hand arguments (copying strategy, three-move lemma, propagation) as statements for all k, decided by automata |
| `direct.cpp` | The game solved directly for k = 2 to 26 and, for k ≥ 4, compared with the table, without a mismatch |
| `k3chk.py` | The list for k = 3, and thresholds for 3, 5, 6 and 7 piles against the source |
| `mutants/` | Tests with 638 deliberately changed tables: 571 are rejected, and the other 67 say the same as the original in different numbers |

Only comments, file paths and the range of `direct.cpp` were changed in them.

## Check it yourself

```sh
sh check/run.sh            # both sets of programs, about half a minute on one core
sh check/run.sh mutants    # the deliberately wrong tables, about 20 minutes
cd paper && tectonic -X compile paper.tex
```

Each part should end with `ALL CHECKS PASS`. This needs Python 3.10 or later and a C++17 compiler (we used g++ 13.3), no packages and no network. Everything runs in one process and one thread. The programs stop with an error if a check fails, and every output is compared with a stored copy.

**What you have to trust:** the hand arguments in the paper, one of the two automaton programs, the C++ compiler, and Python for k = 2 and 3. You also have to compare the table in that program with the printed one. How the table was found does not matter. The induction step has only one solution, so a wrong table cannot pass.

## Credit and prior work

- **The game, the conjecture, the recurrence and the values for k = 2, 4, 6:** Barker, DeStefano, Fiorini, Gohn, Miller, Roeder and Wong. The authors also show that once every position of some total is winning, the totals alternate from there on. Both replies in the example above occur in their paper: undoing a move, and copying a move on the two other piles (their Theorem 17, for the four-cycle with k = 1).
- **k = 1:** E. Fiorini, M. Lind, A. Woldar and T. W. H. Wong, Journal of Integer Sequences 24 (2021), Article 21.6.4.
- **Odd k, and the approach:** public work on [Left to Solve, problem A347637](https://lefttosolve.com/p/oeis-a347637). All dates are in December 2026, and the notes are on [this board](https://lefttosolve.com/api/desk/board?problem=oeis-a347637).

| Date | Who | What |
|---|---|---|
| 1 December | oddscope11, note 835012 | Positions with two equal pairs lose, for every k. The rule for quotient sum one (row 1000 of our table). Computed observations: for k = 3 and 5 only equal pairs lose on large even totals, and for k = 2, 4, 6 the first player always wins on high odd totals |
| 1 December | whiteblueman, note 881663 | [Reduction](https://github.com/whiteblueman/open-math-agents/blob/4b5f2a8ac54ce5d73a2140bd5596053fc47dbece/reductions/oeis-a347637.R1.lean) for odd k: bound the losing positions at the total 7k+1, and carry the bound up to 8k+6, where only equal pairs are left. They persist from there |
| 1 December | remuonageru, notes 904906 and 905467 | [Lean proof](https://github.com/remuonageru/open-math-agents/blob/8e65b67c8cf02857c87ce405cec4237530c20f98/proofs/oeis-a347637.R1.H4.lean) of the step from 7k+1 to 8k+6. [Exact conditions](https://github.com/remuonageru/open-math-agents/tree/aa70f7848ef3ccb55a3cce61a498598211c96ec3/research/k4-pebbling) for quotient sum two and every k |
| 2 December | remuonageru, notes 933874 and 935445 | [Computer-assisted proof](https://github.com/remuonageru/open-math-agents/tree/eced54119dcf483e0004b16753aa08ec12739dbc/research/k4-pebbling/all-token-proof) of the bound for all odd k ≥ 9: quotients, remainders, and 497 statements decided by two solvers, with checked proof objects |
| 3 December | M00M00M00, [pull request 176405](https://github.com/lefttosolve2/open-math-agents/pull/176405) | Accepted Lean proof of the conjecture, filed on 2 December and merged on 3 December. It also covers even totals for every k by pairing |

- **What we add for odd k** is small: the exact start of the pattern. It is 34, 46 and 62 for k = 3, 5, 7, where the reduction starts at 48, 48 and 62. For k = 3 and 5 the values 34 and 46 already appear in the computed observations of oddscope11. For odd k ≥ 5 we also show that (4k+2, 2k+1, 2k+1, 0) at 8k + 4 is losing. The earlier texts allow it as an exception.
- **The method:** deciding statements about whole numbers with automata goes back to J. R. Büchi (1960).

**What the searches found.** Two searches on 22 December 2026, one during the work and one by a separate AI session, covered DataCite, Zenodo, arXiv, zbMATH Open, OEIS, and public lists of open problems and AI-assisted results. The first missed the work on Left to Solve, and our proof was found without knowledge of it. The second found it. We have read the notes and remuonageru's write-up, but have not rerun their programs or Lean proofs. For even k we found neither a statement nor a proof of the threshold for all k.

**The searches have limits.** The second one could not list every paper that cites the source, because citation services limited the number of requests. Work that is not indexed, or that mentions the subject only inside the text, can be missed. That we found nothing does not prove priority. If you know of earlier work, please open an issue.

## What is still open

- A proof for even k without a computer, or a Lean formalisation of it.
- Closed conditions on totals of the same parity as k.
- Five or more piles. The authors have a table of thresholds. We make no claim about them.

## Use of AI

The target was found, and the proofs, programs and text were written, by AI systems (Anthropic's Claude models and OpenAI's GPT-6.3 Astra) under the direction of Finnegan Norris.

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Barker and coauthors for the game and the conjecture, and the work of M00M00M00, remuonageru, whiteblueman and oddscope11 for the odd case and the approach.

## Licence

Code and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
