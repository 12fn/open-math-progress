# How many places in a repetition-free word accept one more letter?

## In short

**In a long word over three letters without immediate repetitions, at most about 24.4 percent of the gaps between letters can accept one more letter. The exact share is 11 out of 45, and it can be reached.**

A small example shows what this means. Take the letters a, b, c, and allow only words in which no block stands twice in a row. `abac` is allowed. `abab` is not, because `ab` is followed by `ab`. Such words are called **squarefree**, and they can be arbitrarily long. Now insert one extra letter somewhere between two letters, so that the word is still squarefree.

- In `abca` every gap is **open**: `acbca`, `abaca` and `abcba` are all fine.
- In `abac` the last gap is **closed**. An a or a c would stand next to itself, and b gives `ababc`, where `ab` is repeated.

A short word can have all its gaps open. In a long word most gaps are closed, whatever the word is. Each gap is tested on its own, with one inserted letter at a time.

More exactly, let I(k) be the largest number of insertions that one squarefree word of length k over three letters allows. Then for every k ≥ 1

> 11(k−1)/45 ≤ I(k) ≤ (11(k−1) + 166)/45.

The two sides differ by less than 4. The number 166 cannot be made smaller, because I(35) = 12. If insertions at the two ends are counted as well, there are at most four more, so the limit of 11/45 is the same.

- **Source:** J. Grytczuk, H. Kordulewski and B. Pawlik, "Squarefree Extensions of Words", [Journal of Integer Sequences 24 (2021), Article 21.8.7](https://cs.uwaterloo.ca/journals/JIS/VOL24/Grytczuk/grytczuk7.pdf). The paper introduced these counts, proved the upper bound 5k/7 + 2 for large k, and conjectured that the count grows at least in proportion to k (Conjecture 10).
- **Not ours:** the proof that the count grows in proportion to k. See [Credit and prior work](#credit-and-prior-work).
- **Status:** a proof by hand around two finite computations, each done by two programs. An independent AI referee checked the notes behind this paper with its own programs, found no gap, and found the simpler proof that is used here. A second AI referee read the present text, repeated the finite computations with its own programs, and found no error in the proofs. Not checked in Lean, not peer reviewed. No human expert has reviewed it.

## Why it is true

**No more than 11 of 45.** Give each open gap 34 points and each closed gap −11 points. The claim is that no word collects more than 166 points. Add the points from left to right and cut the word where the running total is lowest for the last time. The part before the cut contributes nothing positive. In the part after it, the running total always stays above zero. Such words are so special that a computer can follow all of them through a window of 200 letters. Up to renaming the letters there are only 16,053 different windows, and the total never exceeds 166.

**11 of 45 can be reached.** There are three blocks of 1080 letters. Put them together in the order given by any squarefree word, and the long word is squarefree too. In each block 264 gaps are open, which is 22 of every 90. A finite check of short pieces, together with an argument about how equal pieces must line up, excludes repetitions of every length.

## Exact values

I(k) is the number in the row that starts with k, and so on along the row.

| k | +0 | +1 | +2 | +3 | +4 | +5 | +6 | +7 | +8 | +9 | +10 | +11 | +12 | +13 | +14 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| **1** | 0 | 1 | 2 | 3 | 4 | 3 | 2 | 3 | 3 | 3 | 4 | 4 | 4 | 5 | 5 |
| **16** | 5 | 6 | 6 | 6 | 7 | 7 | 7 | 8 | 8 | 8 | 9 | 9 | 9 | 10 | 10 |
| **31** | 10 | 11 | 11 | 11 | 12 | 11 | 11 | 11 | 12 | 12 | 12 | 12 | 12 | 13 | 13 |
| **46** | 13 | 14 | 14 | 14 | 15 | 15 | 15 | 16 | 16 | 16 | 16 | 16 | 16 | 17 | 17 |
| **61** | 17 | 17 | 17 | 17 | 18 | 18 | 18 | 19 | 19 | 19 | 20 | 20 | 20 | 21 | 21 |
| **76** | 21 | 22 | 22 | 22 | 22 | 22 | 22 | 23 | 23 | 23 | 23 | 23 | 23 | 24 | 24 |
| **91** | 24 | 25 | 25 | 25 | 26 | 26 | 26 | 27 | 27 | 27 | 27 | 27 | 27 | 28 | 28 |
| **106** | 28 | 28 | 28 | 28 | 29 | 29 | 29 | 30 | 30 | 30 | 31 | 31 | 31 | 32 | 32 |
| **121** | 32 | 33 | 33 | 33 | 33 | 33 | 33 | 34 | 34 | 34 | 34 | 34 | 34 | 35 | 35 |
| **136** | 35 | 36 | 36 | 36 | 37 | 37 | 37 | 38 | 38 | 38 | 38 | 38 | 38 | 39 | 39 |
| **151** | 39 | 39 | 40 | 40 | 40 | 40 | 40 | 41 | 41 | 41 | 42 | 42 | 42 | 43 | 43 |

The computed values go up to k = 357. Two separate programs agree up to k = 222. Above that, the values rest on one program. For k = 110 to 312 they satisfy I(k+45) = I(k) + 11. **This is an observation, not a theorem.** Whether it holds for all k ≥ 110 is open.

## Guide

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 10 pages. **Start here** |
| [check/upper.cpp](check/upper.cpp), [upper.py](check/upper.py) | The window computation behind the upper bound (Proposition 7) |
| [check/lower.cpp](check/lower.cpp), [lower.py](check/lower.py) | The finite facts behind the lower bound (Lemma 11) |
| [check/blocks.txt](check/blocks.txt), [blocks.py](check/blocks.py) | The three blocks and their 264 open gaps in full, and the program that assembles them |
| [check/exact.cpp](check/exact.cpp), [exact.log](check/exact.log) | Exact values of I(k) for k ≤ 357, with a word for each k |
| [check/brute.cpp](check/brute.cpp), [values.py](check/values.py) | The same values for k ≤ 45 without shortcuts, and tests of all listed words |
| [check/mutations.py](check/mutations.py) | Damages the data on purpose and confirms that the checks notice |
| [check/prefix/](check/prefix/) | A second proof of the upper bound, with the weaker constant 5684 (Section 6) |
| [check/referee/](check/referee/) | The referee's own check of the blocks, with no limit on the length of repetitions |
| [check/run.sh](check/run.sh) | Runs everything and compares the output with the `.log` files |

`upper.cpp`, `upper.py` and `exact.cpp` follow the referee's programs. They were rewritten so that every test ends the program with an error when it fails. No check relies on assertions that a compiler or interpreter option can switch off.

## Check it yourself

```sh
sh check/run.sh         # about one minute on one core, should end with ALL CHECKS PASS
sh check/run.sh all     # also the slow second program and all exact values, about ten minutes in total
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.8 or later and a C++17 compiler, and no packages. The SHA-256 value of `check/blocks.txt` is `dd93926d9d5d3898851e352b921ded25c048c0909122037305e50744869ae45c`.

## Credit and prior work

- **Problem, Conjecture 10, the upper bound with 5/7, the table for k ≤ 50:** Grytczuk, Kordulewski and Pawlik (link above). They also note that 5/7 can be lowered to 4/7, and they print the word of length 35 that reaches the constant 166.
- **Linear lower bound:** it follows from a substitution of J. Currie, T. Harju, P. Ochem and N. Rampersad (2019, [arXiv:1901.06351](https://arxiv.org/abs/1901.06351), proof of Theorem 20) together with Lemma 2 of Delépine, Ochem and Rosenfeld (2026, [arXiv:2605.29853](https://arxiv.org/abs/2605.29853)). This gives I(k) ≥ ⌊k/24⌋. An earlier [note of Ochem](https://www.lirmm.fr/~ochem/morphisms/ochem_stem_FI.pdf) (2013, proof of Theorem 3) gives 2⌊k/17⌋ in a similar way. A linear bound is also claimed in Lean by richcfno1 ([formal-math-studies, PR 38](https://github.com/richcfno1/formal-math-studies/pull/38), 20 December 2026).
- **Words that accept no letter at all** (extremal squarefree words) were studied before: J. Grytczuk, H. Kordulewski and A. Niewiadomski, *Extremal square-free words*, Electron. J. Combin. 27(1) (2020), [arXiv:1910.06226](https://arxiv.org/abs/1910.06226), and L. Mol and N. Rampersad, *Lengths of extremal square-free ternary words*, Contrib. Discrete Math. 16 (2021), 8–19. We read only the abstracts.
- **Number sequences:** OEIS [A343435](https://oeis.org/A343435) (inside only) and [A343436](https://oeis.org/A343436) (with the ends), with terms up to k = 59 by M. S. Branicky.

**What the searches found.** Searches on 22 December 2026, some by us and some by separate AI sessions, covered arXiv, zbMATH Open, DataCite, Zenodo, OEIS, citation lists, and public lists of open problems and AI-assisted results. We found no earlier value of the limit. Some services limited the number of queries, and work that is not indexed can be missed. That we found nothing does not prove priority. If you know of earlier work, please open an issue.

## What is still open

- Whether I(k+45) = I(k) + 11 for all k ≥ 110.
- A proof of the upper bound without a computer.
- The corresponding number for four or more letters. We have not studied it.
- A Lean formalisation.

## Use of AI

The target was found, and the proofs, programs and text were written, by AI systems under the direction of Finnegan Norris.

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Grytczuk, Kordulewski and Pawlik for the problem.

## Licence

Code, data and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
