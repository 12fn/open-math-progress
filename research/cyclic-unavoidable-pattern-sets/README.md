# Which sets of local patterns can no circle of numbers avoid?

**In plain English.** Put different numbers around a circle and look at every group of k neighbours. Each group has a pattern: the order of its entries, small to large. Some lists of patterns cannot be escaped: every large enough circle shows at least one of them. For k = 3 the list {123, 132} is such a list, because the three neighbours that start at the smallest number of the circle always form 123 or 132. The list {123, 321} can be escaped, for example by the circle 1 3 2 4, whose groups 132, 324, 241 and 413 have the patterns 132, 213, 231 and 312.

Rupert Li studied these *unavoidable sets* in 2022. We add three things:

- **A test.** A finite computation decides for any given set whether it is unavoidable.
- **All smallest unavoidable sets for k = 4.** There are exactly 44, each with 6 patterns.
- **All smallest unavoidable sets for k = 5.** There are exactly 11,082, each with 24 patterns.

**And an observation:** Li's Conjecture 6.3, that the smallest size is always (k − 1)!, already follows from two of Li's own results in the same paper. We do not present this as our result.

> **Checking status (22 December 2026):** hand proofs for the test and the observation. The two counts also use complete computer searches. **Nothing is checked in Lean.** Written by one AI agent (OpenAI's GPT-6.3 Astra), then checked by a separate AI referee (Anthropic's Claude), which found no mathematical error and obtained both lists again with its own search. It asked for changes in wording, which are made here. **No human expert has reviewed it.**

> **Prior-work audits (22 December 2026): the test and the two complete lists were not found elsewhere.** The smallest size and some of the sets are in Li's paper: at least 8 for k = 4 and 10 for k = 5. Graph-based tests have an important precedent, named below. The searches are limited, and we make no claim of priority.

## The source

Rupert Li, *Vincular pattern avoidance on cyclic permutations*, Enumerative Combinatorics and Applications 2:4 (2022), S4PP3 ([PDF](https://ecajournal.haifa.ac.il/Volume2022/ECA2022_S4PP3.pdf#page=18), [arXiv:2107.12353](https://arxiv.org/abs/2107.12353)). Conjecture 6.3, p. 18:

> For all k ≥ 1, the minimum cardinality of an unavoidable subset of S̄ₖ is (k − 1)!.

Here S̄ₖ is the set of all k! patterns of k neighbours. On p. 19 Li adds that "a characterization of unavoidable sets or even minimal unavoidable sets may be quite difficult".

**What stands.** All of Li's theorems that we used. The conjecture is true.

## The observation

- Group the k! patterns by rotation: 123, 231 and 312 belong together. There are (k − 1)! groups.
- Li's Proposition 7.2 builds arbitrarily large circles that show only patterns from one chosen group. So an unavoidable set must contain at least one pattern from every group, that is, at least (k − 1)! patterns.
- Li's Theorem 6.1 gives unavoidable sets of exactly this size: fix the place of the smallest number, or of the largest, among the k neighbours.

It follows that a smallest set takes exactly one pattern from each group. For k = 3 there are six smallest sets, and all are of Li's kind. For k = 4, Li's named families already give 8 of the 44, and for k = 5 they give 10 of the 11,082.

## The test

Draw a point for each pattern of k − 1 neighbours. For every pattern of length k that is still allowed, draw an arrow from the pattern of its first k − 1 entries to that of its last k − 1 entries. Split the picture into its strongly connected parts, the parts in which every point can be reached from every other.

**Criterion.** The forbidden set is unavoidable exactly if in every part one can choose one entry at each point such that along every arrow the chosen value never goes down, or along every arrow it never goes up.

One direction is short: round a circle such a value would have to stay constant, and with different numbers this is impossible. In the other direction the proof builds an explicit circle that avoids the set. Details are in [PROOF.md](PROOF.md), §2.

## The two lists

| k | patterns in a smallest set | candidates (one pattern per group) | smallest unavoidable sets | up to symmetry |
|---:|---:|---:|---:|---:|
| 4 | 6 | 4,096 | **44** | 13 |
| 5 | 24 | 5²⁴ | **11,082** | 2,800 |

The symmetries are reading backwards and swapping large and small. For k = 4, circles of 4 and 5 numbers already rule out every wrong candidate. For k = 5 one needs circles of up to 8 numbers, and 7 are not enough: 12,334 candidates survive up to 7.

The lists are in [classes4.txt](classes4.txt) and [classes5.txt](classes5.txt), one representative per symmetry class, with a certificate for the criterion on each line. PROOF.md, §3, explains the code. The certificates show why each set on the list works. That there are no others rests on the search.

## What is ours and what is not

- **Rupert Li:** the subject, the definitions, the conjecture, the named families of sets of size (k − 1)! (8 sets for k = 4 and 10 for k = 5) and the avoiding circles. The proof of the conjecture is a short combination of these.
- **Zixuan He,** [*Maximum cyclic avoidance beyond rotation classes*](https://worldresearchstate.com/research/papers/WRS-P000361/v/1/), answers Li's Question 7.3 about the largest avoidable sets, which is a different question. (The version read is the one at World Research State, on 22 December 2026.)
- **Richard Ehrenborg, Sergey Kitaev and Peter Perry,** *A spectral approach to consecutive pattern-avoiding permutations*, [arXiv:1009.2119](https://arxiv.org/abs/1009.2119), Example 3.9 and Lemma 3.10: an important precedent for tests based on the overlap picture. Their example {312, 321} shows that a closed loop of arrows does not decide the question by itself. The pattern 123 is still allowed and gives a loop, yet no circle can go up forever, and the set is unavoidable. They also give conditions under which a loop does lead to real circles. The criterion here is a condition that is both necessary and sufficient, for every set.
- **Ours, as far as we found:** the criterion and the two classifications.

## Check it yourself

```sh
sh check.sh        # under a minute, needs only Python 3.10
sh check.sh all    # also the referee's programs, needs NetworkX and g++
```

Set `PYTHON` to choose an interpreter.

| Program | What it does |
|---|---|
| [classify.py](classify.py) | Finds both lists and their certificates ([classify.out](classify.out)) |
| [independent.py](independent.py) | A separate program by the same author for k = 4, using neither the branching search nor the criterion ([independent.out](independent.out)) |
| [verify.py](verify.py) | Checks every certificate, without using the search ([verify.out](verify.out)) |
| [audit/enum.cpp](audit/enum.cpp) (written by the referee) | A different complete search, up to circles of 8 numbers for k = 4 and 9 for k = 5 ([enum.out](audit/enum.out)) |
| [audit/run.py](audit/run.py), [audit/crit.py](audit/crit.py) (referee) | The criterion in both directions: for each failing set tested it builds an avoiding circle. Then both lists are compared with ours ([run.out](audit/run.out)) |
| [audit/dots.py](audit/dots.py) (referee) | Two details of the files and of Li's construction ([dots.out](audit/dots.out)) |
| [audit/small.py](audit/small.py) | The six sets for k = 3, from the referee's code. Added while this page was written ([small.out](audit/small.out)) |

**Referee fixes applied.** The criterion is connected to Li's remark on p. 19. The heading "Why 44" is replaced by a more modest one. The separate programs are described as by the same author. The credit to Ehrenborg, Kitaev and Perry was extended after the prior-work audit.

## Not checked

- k = 6 and larger.
- How many unavoidable sets there are that are minimal in the sense that no pattern can be dropped. That is a different and larger family.
- For k = 5, the criterion was compared with constructed circles for 3,000 random sets and for the searches above, not for all sets.
- Whether the criterion, or something equivalent, is already known in the literature on overlap graphs of permutations. The referee could not search for it, and the audit found the precedent above but no such test.

## Use of AI

The proofs and the programs in this folder were written by an AI system (OpenAI's GPT-6.3 Astra). The programs in `audit/` were written by the AI referee (Anthropic's Claude), except `small.py`. Another Claude agent applied the referee's fixes and wrote this page and `small.py`, which have not been refereed separately. The work was directed by Finnegan Norris. Please cite Li for the question and the ingredients.
