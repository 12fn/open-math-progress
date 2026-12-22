# When a small ordered graph is as easy to force as possible, are its parts too?

**In plain English.** Take the numbers 1 to N and colour every pair red or blue. Fix a small *ordered graph*, a pattern of pairs in which the order matters, and a number n. If N is large enough, we must find either the pattern in red, in the right order, or n numbers whose pairs are all blue. For a connected pattern on k numbers this can never be forced with fewer than (k − 1)(n − 1) + 1 numbers. If exactly that many are enough, the pattern is called *n-good*.

**Example.** The pattern 12, 23 (three numbers going up, first to second red, second to third red) is 3-good: among any 5 numbers there is a red copy or a blue triangle. The pattern 13, 23, 24 is 3-good but not 4-good.

In 2020 Marian Poljak asked in a bachelor's thesis: if a connected pattern is n-good, is every connected part of it n-good as well? Poljak doubted that the answer is yes. **We give a partial answer: yes in the cases below. The general question stays open, and we found no counterexample.**

For each fixed n, the answer is yes for

- **patterns without crossings** (no pairs ac and bd with a < b < c < d),
- **patterns in which each pair is crossed by at most one other,**
- **all connected patterns on at most ten numbers,**
- and everything glued together from such pieces, last number to first number.

> **Checking status (22 December 2026):** hand proofs plus complete computer searches. **Nothing is checked in Lean.** Written by one AI agent (OpenAI's GPT-6.3 Astra), then checked by a separate AI referee (Anthropic's Claude), which found no mathematical error. The agent's own search went up to eight numbers. **The cases of nine and ten numbers were added by the referee** and were checked by two programs, both written by that same referee. **No human expert has reviewed it.**

> **Prior-work audit (22 December 2026): partly known.** The rule for gluing, the obstructions for many trees, and the case n ≥ 4 up to six numbers are in earlier papers, listed below. The audit found no earlier claim for the three classes above. The searches are limited, and we make no claim of priority.

## The source

Marian Poljak, [*Computing and estimating ordered Ramsey numbers*](https://dspace.cuni.cz/handle/20.500.11956/119412), bachelor's thesis, Charles University, 2020, Problem 3.24, p. 28:

> Does it hold that a connected ordered graph is n-good if and only if each of its connected ordered subgraphs is n-good?

It is a question, not a conjecture. The thesis was encouraged by computations up to six vertices, but says of a positive answer that "this seems unlikely". Martin Balko and Marian Poljak repeat the question in a [later paper](https://arxiv.org/abs/2201.07637), after Conjecture 17.

**What stands.** Everything in these works that we used. Our partial answer does not settle whether Poljak's doubt is right.

## What is proved

"Good" always means good for the one fixed n under discussion. A *split* is a number strictly inside the pattern that no pair jumps over. Cut the pattern at every split, keeping that number in both parts.

**Theorem.** Suppose that each resulting piece has at most ten vertices, or has a pair joining its first and last vertex, or has each pair crossed by at most one other. Then, for every n, if the pattern is n-good, so are all its connected parts. More precisely:

- **For n ≥ 4** such a pattern is n-good exactly if every piece is a star centred at its first or last vertex (or a single vertex).
- **For n = 3** there is one more kind of allowed piece, the *crossing double-star* with at most ten vertices: two neighbouring centres joined to each other, all earlier vertices joined to the right centre, all later ones to the left centre. The smallest is 13, 23, 24.
- **For n = 1 and 2** every connected pattern is good.

**What a counterexample would need.** Reduced to one piece, it has at least eleven vertices and no pair joining its ends. Every neighbour of the last vertex comes before every neighbour of the first. And one of the two pairs that reach furthest in from the ends is crossed by a third.

**What the statement for nine and ten vertices rests on.**

- For every tree on nine or ten vertices that could matter and is not a double-star, 831,482 and 18,187,085 of them, one of 399 and 877 colourings shows that it is not 3-good. The colourings are in this folder, with a program that checks them against a complete list of all trees. For ten vertices it goes through all 100,000,000 trees, which took about two minutes.
- That the double-stars with nine and ten vertices are 3-good was shown with the solver Z3. Up to eight vertices a complete search without a solver shows it.
- For n ≥ 4, the failure of the double-stars with nine and ten vertices relies on Lemma 6.4 of Gishboliner, Kravtsov and Li. Up to eight vertices the folder has explicit colourings.

If one trusts only the original agent's computation, "ten" becomes "eight" and "eleven" becomes "nine".

## What is ours and what is not

- **Marian Poljak (2020):** the question, that good for n + 1 implies good for n, and that stars and their gluings are good. Figure 3.4 of the thesis already shows that 13, 23, 24 is 3-good but not 4-good.
- **Martin Balko and Marian Poljak (2022):** a characterization of the glued stars by forbidden parts, and a computation showing that up to six vertices nothing else is 4-good. Together these already answer the question for n ≥ 4 up to six vertices.
- **Lior Gishboliner, Artur Kravtsov and Xiangyu Li (2026),** [*Ordered Trees with Linear Off-Diagonal Ramsey Numbers*](https://arxiv.org/abs/2610.28299): the exact rule for gluing at each fixed n (Lemma 2.1(2)), the colouring method with a five-cycle that we adapt, and the obstructions in section 6. Those show that a large class of trees is not 3-good, and that crossing double-stars are not 4-good. They also classify the trees that are good for all n at once, which is a different question.
- **Special families** with a pair joining the ends, or without crossings, were known not to be good, for example monotone cycles ([Balko and coauthors](https://arxiv.org/abs/1310.7208)). Alternating paths, which do cross, were treated by [June Kim](https://zenodo.org/records/24626509) and [Qianghao Wu](https://zenodo.org/records/24854835).
- **Ours, as far as we found:** the analysis at a fixed n for patterns without crossings, with a pair joining the ends, and with at most one crossing per pair, and the complete case up to ten vertices.

## Check it yourself

```sh
sh check.sh        # needs Python 3.10 and g++, orders up to eight
sh check.sh all    # also nine and ten vertices: a few minutes, 1 GB of memory
```

Set `PYTHON` to choose an interpreter.

| Program | What it does |
|---|---|
| [verify.cpp](verify.cpp) | All trees up to eight vertices against the colourings in `hosts5` to `hosts8`, and the double-stars up to eight vertices ([verify.out](verify.out)) |
| [check.py](check.py) | All connected patterns up to four vertices, n = 3 and 4, straight from the definition ([check.out](check.out)) |
| [stress.py](stress.py) | Tests the colourings used in the hand proofs ([stress.out](stress.out)) |
| [generate.cpp](generate.cpp) | How the colourings up to eight vertices were found. Not needed for the check |
| [audit/recheck.cpp](audit/recheck.cpp) (referee) | **The verifier for nine and ten vertices**, with [hosts_k9.txt](audit/hosts_k9.txt) and [hosts_k10.txt](audit/hosts_k10.txt). It also rechecks five to eight ([recheck.out](audit/recheck.out)) |
| [audit/trees.cpp](audit/trees.cpp) (referee) | A second program with a different list of trees and a different test, which also found the colourings. About 13 minutes for ten vertices, not run by `check.sh` ([trees.out](audit/trees.out), final lines) |
| [audit/check_ds4.py](audit/check_ds4.py) | Checks the referee's colourings in [ds4_hosts.txt](audit/ds4_hosts.txt), which show that double-stars up to eight vertices are not 4-good. Written while this page was prepared ([check_ds4.out](audit/check_ds4.out)) |
| [audit/truth.py](audit/truth.py), [audit/ds.py](audit/ds.py) (referee, need Z3) | All connected patterns up to five vertices for n = 3 and 4, and up to six for n = 3, and the double-stars ([truth.out](audit/truth.out), [ds.out](audit/ds.out), [ds3_orders9up.out](audit/ds3_orders9up.out)) |
| [audit/cons.py](audit/cons.py), [audit/ext.py](audit/ext.py) (referee, need Z3 to be installed) | Test the colourings of the hand proofs up to ten vertices, and the step from n = 3 to 4 and 5 ([cons.out](audit/cons.out), [ext.out](audit/ext.out)) |

**Referee fixes applied.** The bound is raised from eight to ten with the referee's colourings. A nine-vertex tree that looked like an open case is not 3-good and is no longer called one. The thesis is credited for 13, 23, 24 and described more fully. The one-crossing argument is stated as a lemma in its stronger form.

## Not checked

- The general question from eleven vertices on.
- Whether all crossing double-stars are 3-good. The referee's solver confirmed it through eleven vertices, and for all but one with twelve.
- The solver's answers for nine and ten vertices have no separate certificate, and we did not check Lemma 6.4 of Gishboliner, Kravtsov and Li beyond the colourings above.
- The extension to nine and ten vertices was not checked by anyone other than the referee who made it, apart from rerunning the verifier for this folder.

## Use of AI

The proof and the programs in this folder were written by an AI system (OpenAI's GPT-6.3 Astra). The programs in `audit/` were written by the AI referee (Anthropic's Claude), except `check_ds4.py`. Another Claude agent applied the referee's fixes and wrote this page and `check_ds4.py`, which have not been refereed separately. The work was directed by Finnegan Norris. Please cite Poljak for the question.
