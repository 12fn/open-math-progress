# How many extra digits fit into a string without too much repetition?

## In short

Take a long string of 0s and 1s that never repeats itself too much. Now try to squeeze in one more digit somewhere in the middle, so that the longer string obeys the same rule.

**Whether this is possible depends on a hair's breadth in the rule.** Measure a repetition by its length divided by the length of the repeated block. The critical value is $`7/3`$.

- **If repetitions of $`7/3`$ and more are forbidden,** a new digit fits only close to an end, with at most four of the old digits on one side. That insertions are confined to the ends was known before. The number four is what we add.
- **If exactly $`7/3`$ is allowed and only more is forbidden,** some strings of every length take a new digit in about one of ten gaps, *and you can use these gaps in any combination, all at once*.

A small example. `0110110` is `011 011 0`, the block `011` repeated two and one third times. This is exactly $`7/3`$, so it is allowed under the second rule. Now start with `010110` and three chosen insertions: a 1 after the first digit, a 0 after the third, a 0 after the fifth. You can make any selection of the three:

| Insert at gaps | Result | Largest repetition |
|---|---|---|
| none | `010110` | 2 |
| 1 | `0110110` | 7/3 |
| 3 | `0100110` | 2 |
| 5 | `0101100` | 2 |
| 1, 3 | `01100110` | 2 |
| 1, 5 | `01101100` | 7/3 |
| 3, 5 | `01001100` | 2 |
| 1, 3, 5 | `011001100` | 9/4 |

All eight results are allowed. This is not automatic. A 1 can also go into gap 2 alone, but gaps 1 and 2 together give `01110110`, where the digit 1 stands three times in a row. The program [check/example.py](check/example.py) verifies all of this.

- **Status:** arguments by hand around exact finite computations, each done by at least two programs. One AI referee checked the proof notes with separate programs and found the mathematics correct. A second AI referee read the present text line by line, with programs of its own, and found no error in the proofs. It asked for corrections of wording, which are made. Nothing is checked in Lean, and no human has reviewed it.
- **Not ours:** the restriction to the ends. See [Credit and earlier work](#credit-and-earlier-work).

## What is proved

The *exponent* of a string is its length divided by its smallest period. A string is *legal* if no piece of it has an exponent greater than $`7/3`$. Both the old and the new string must be legal. A string of length $`n`$ has $`n-1`$ inner gaps.

- $`M_{\mathrm I}(n)`$ is the largest number of gaps in a legal string of length $`n`$, each with a prescribed digit, such that **every subset** can be inserted at the same time.
- $`M_{\mathrm S}(n)`$ is the largest number of gaps that accept a digit when each gap is tested **on its own**.

For every $`n\ge1`$

```math
\left\lceil\frac{n-1}{10}\right\rceil\le M_{\mathrm I}(n)\le\frac{3n+138}{29},
\qquad
\left\lceil\frac{16(n-1)}{59}\right\rceil\le M_{\mathrm S}(n)\le\frac{376n+14720}{1379}.
```

So the shares $`M(n)/n`$ have limits, and these lie in narrow intervals:

| | at least | at most |
|---|---|---|
| every subset | $`1/10`$ = 10 % | $`3/29`$ = 10.34… % |
| one gap at a time | $`16/59`$ = 27.11… % | $`376/1379`$ = 27.26… % |

**The contrast.** If exponents equal to $`7/3`$ are forbidden too, and if the old and the new string both obey this stricter rule, then at most four old digits lie on one side of the new one. For every length from 8 on there is an example with exactly four. If only the new string had to obey the rule, this would be false.

The paper also gives upper bounds for larger limits below $`5/2`$.

We count gaps, not resulting strings. Two gaps can give the same string. For example, a new 0 in front of a 0 and behind it make no difference.

## Why it is true

**Many insertions.** Take a few short blocks in which some digits are marked, and string them together in the order given by a classical sequence without immediate repetitions. Doubling any set of marked digits never creates a forbidden repetition. Short repetitions are excluded by a finite check. A long repetition would force a repetition in the sequence of blocks, and there is none.

**Not many more.** Read a string from left to right and remember only a bounded amount about its end, and about all its edited versions. This gives a finite network with about 100,000 states. Give each state a whole number such that every step of the network obeys one simple inequality. Adding the inequalities along a string gives the upper bound. Anybody can test the numbers without knowing how they were found.

**Only at the ends.** There are 48 strings of length ten that obey the stricter rule, and none of them accepts a digit in the middle.

## Guide

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 12 pages. **Start here** |
| [check/blocks.txt](check/blocks.txt) | The five blocks of the constructions: three for every subset, two for single gaps |
| [check/lower.py](check/lower.py) | The ten-digit check (Lemma 3) and the finite facts behind the lower bounds |
| [check/words_I.txt](check/words_I.txt), [words_S.txt](check/words_S.txt), [runs_I.txt](check/runs_I.txt), [runs_S.txt](check/runs_S.txt) | The forbidden patterns for the upper bounds. Section 5 of the paper explains each entry |
| [check/cycle_I.txt](check/cycle_I.txt), [cycle_S.txt](check/cycle_S.txt), [caps.txt](check/caps.txt) | Cycles showing that the networks allow no better bound, and the data for larger limits |
| [check/upper.py](check/upper.py) | Tests every pattern, builds the networks, finds and tests the numbers |
| [check/verify.cpp](check/verify.cpp) | A second program for all of this, with different methods |
| [check/flank.py](check/flank.py) | The examples with four digits on one side, and the remarks in Section 2 of the paper |
| [check/example.py](check/example.py), [brute.py](check/brute.py) | The example above, exact values up to length 10, and a second check of two prefixes for Theorem 2 |
| [check/mutations.py](check/mutations.py) | Damages the data on purpose and confirms that the programs notice |
| [check/referee/](check/referee/) | The first referee's own programs, described below |
| [check/run.sh](check/run.sh) | Runs everything and compares the output with the saved `.log` files |

The letters I and S in file names stand for the two ways to count, as above. The first referee's programs:

| Program | What it does |
|---|---|
| `claim1.py` | The ten-digit check from the definitions |
| `lower_ref.py`, `lower.cpp` | The finite facts for the lower bounds, and direct tests on strings of up to about 900,000 digits |
| `upper_ref.py` | The networks again, with plain strings as states, and all ten upper bounds |
| `cover.py` | Every legal string of length up to 26 is accepted by the networks, with a largest set of marks or with all open gaps |
| `ownlist.py` | Weaker upper bounds from patterns that the program finds itself |
| `small.cpp` | Exact values of $`M_{\mathrm I}(n)`$ and $`M_{\mathrm S}(n)`$ for $`n\le46`$. The second referee computed them again and got the same values |

The second referee's programs are not in the repository. In the programs above we changed only file names, comments and output, replaced assertions by ordinary tests, and added a short mode to `lower.cpp`.

## Check it yourself

```sh
sh check/run.sh            # everything the proofs need: under two minutes on one core
sh check/run.sh referee    # the first referee's programs, shortened: under two minutes, needs numpy
sh check/run.sh all        # everything, with the long runs: about ten minutes
cd paper && tectonic -X compile paper.tex
```

Each run should end with `ALL CHECKS PASS`. This needs Python 3.10 or later and a C++17 compiler. The default run needs no packages.

**What you have to trust:** the arguments by hand in the paper, the programs, Python and the C++ compiler. All programs for the best two upper bounds read the same pattern files, but each of them tests every line that it uses.

## Credit and earlier work

- **Zixuan He**, "The exact exponent 7/3 under sparse least-frequency insertion into Thue-Morse", 12 December 2026 ([DataCite record 10.5281/zenodo.25117633](https://api.datacite.org/dois/10.5281/zenodo.25117633)). The version on Zenodo was removed. The manuscript is still in the [author's public catalogue on GitHub](https://github.com/eli3360593302-hue/published-preprints). Its Theorem 2 already confines insertions to the ends under the stricter rule, also when a whole block of $`d`$ digits is inserted, with $`32d`$ digits in place of our constant. Its Theorem 1 gives an infinite set of insertions with largest exponent exactly $`7/3`$. This set is sparse, $`O(\log N)`$ insertions up to position $`N`$. *This description comes from an AI audit of the literature that read the manuscript.*
- **L. Mol, N. Rampersad and J. Shallit**, [Extremal overlap-free and extremal β-free binary words](https://doi.org/10.37236/9703), Electronic Journal of Combinatorics 27(4), P4.42. Their Lemma 6 covers 44 of the 48 strings of length ten.
- **J. Karhumäki and J. Shallit**, [Polynomial versus exponential growth in repetition-free binary words](https://arxiv.org/abs/math/0304095). They showed that the number of allowed strings grows quite differently on the two sides of $`7/3`$. Their description of the strings under the stricter rule already implies that insertions are confined to the ends.
- **Companion paper:** [squarefree-insertion-density](https://github.com/12fn/open-math-progress/tree/main/papers/squarefree-insertion-density) treats single insertions into strings of three letters without immediate repetitions, with a similar plan. There the exact density is known.

New here, as far as we know: a positive share of gaps with every subset allowed, the narrow bounds on both shares, and the exact constant four.

**Limits of the searches.** AI sessions searched arXiv, zbMATH Open, DataCite, Zenodo, OEIS, citation lists, and public lists of open problems and AI-assisted results on 22 December 2026. Some services refused or limited the queries. One long list of hits was read only in part. The search during the work missed the preprint of Zixuan He, and only a later audit found it. Work that is not indexed can be missed as well. That nothing else was found does not prove priority. If you know of earlier work, please open an issue.

## What is still open

- The exact values of the two limits.
- Whether the limits stay the same if the rule is relaxed slightly beyond $`7/3`$.
- A proof of the upper bounds without a computer, or a Lean formalisation.

## Use of AI

The question was found, and the proofs, programs and text were written, by AI systems under the direction of Finnegan Norris.

## Cite

See [CITATION.cff](CITATION.cff). For the restriction to the ends, please cite Zixuan He, and Mol, Rampersad and Shallit.

## Licence

Code, data and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
