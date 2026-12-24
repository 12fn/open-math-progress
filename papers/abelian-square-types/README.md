# Words with more than n^(3/2) inequivalent abelian squares

## In short

Take a string of 0s and 1s and look for two neighbouring blocks that contain the same digits in a possibly different order. `01·10` is an example: both halves have one 0 and one 1. Such a pair of blocks is called an **abelian square**. Its **type** says how many 0s and how many 1s it has in total. `0110` and `0101` have the same type, two 0s and two 1s, and count only once here.

How many different types can one string of length n contain? In 2014 Tomasz Kociumaka, Jakub Radoszewski, Wojciech Rytter and Tomasz Waleń conjectured for strings of 0s and 1s: at most a constant times $`n\sqrt n`$. In 2017 Gabriele Fici, Filippo Mignosi and Jeffrey Shallit stated this for all strings. **We show that this is false, already for strings of 0s and 1s.** An explicit string of length $`24\cdot4^k-15\cdot3^k-9`$ contains at least $`9^k`$ types. For large n that is more than any constant times $`n\sqrt n`$.

**A small example.** The string `00110011` has eight digits and contains six types. No other string of 0s and 1s of length 8 has more.

| 0s | 1s | an abelian square in `00110011` |
|---:|---:|---|
| 2 | 0 | `0·0` |
| 0 | 2 | `1·1` |
| 2 | 2 | `01·10` |
| 4 | 2 | `001·100` |
| 2 | 4 | `110·011` |
| 4 | 4 | `0011·0011` |

The program [check/example.py](check/example.py) finds this by trying all strings.

- **What was known.** The same guess for sets of numbers was already known to fail. There one counts the common differences of three-term arithmetic progressions in a set of n whole numbers (Erdős Problem 1097). Even the numbers $`4^k`$ and $`9^k`$ have a precedent there, by the contributor EmadY on Left to Solve in November 2026, with the same three choices per digit. **So the additive core of our example was known, and so was the exponent C below.** Kociumaka, Radoszewski, Rytter and Waleń had already applied results on sums and differences to strings, to get upper bounds.
- **What is new,** as far as we know, is the way back: one string of 0s and 1s that carries all the progressions and whose length is still of order $`4^k`$.
- **Only very long strings.** The guaranteed number $`9^k`$ exceeds $`n\sqrt n`$ for the first time at k = 41, for a string of about $`1.2\cdot10^{26}`$ digits. In the strings that we could build, the number of all types divided by $`n\sqrt n`$ goes down. So the computations support the construction, but not the growth. The growth rests on the proof.
- **Status:** hand proof. One AI referee checked the proof notes with separate programs and found no mathematical error. Its corrections are made. The AI session that coordinated the work also checked the direct proof in the notes line by line. A second AI referee read the present text, with new programs of its own, and found no mathematical error. Its corrections of the wording are made. After that the passages on earlier work were revised, and a count of runs was added. Nothing is checked in Lean, nothing is peer reviewed, and no human expert has reviewed it.

## What is proved

Let $`F_2(n)`$ be the greatest number of types in a string of n digits 0 and 1, and $`F_q(n)`$ the same for an alphabet with q letters.

1. **A direct example.** For every k ≥ 1 there is an explicit string of 0s and 1s of length $`24\cdot4^k-15\cdot3^k-9`$ with at least $`9^k`$ types. So for all n ≥ 96

```math
F_2(n)>\left(\frac n{96}\right)^{\log_4 9},\qquad \log_4 9=1.5849\ldots>\frac32 .
```

2. **The exponent.** For every number of letters q ≥ 2, also infinitely many,

```math
F_q(n)=n^{C+o(1)} .
```

Here C is a known constant about sums and differences. Take finitely many pairs (a, b) of real numbers such that there are at most m different a, at most m different b and at most m different sums a + b. Then C is the least number such that there are always at most $`m^C`$ different values of b − a.

The upper half of statement 2 is due to Tomasz Kociumaka, Jakub Radoszewski, Wojciech Rytter and Tomasz Waleń, who proved $`F_q(n)\le(n-1)^{11/6}`$ in this way. The lower half is proved here. The exact value of C is not known. By the published bounds of Lemm and of Katz and Tao it lies between 1.77898 and 11/6 = 1.8333….

## Why it is true

Read the string from left to right and keep count of the 0s and the 1s. This gives a path in the plane, one step to the right for each 0 and one step up for each 1. If three points of the path are equally spaced on a line, the string between them is an abelian square. The type is the step from the first to the third point: so many to the right, so many up. So we need a short path with many such triples of different spacing.

For the direct example, let p(c) be a list of $`4^k`$ points on a path such that p(a) + p(b) = p(a + b) whenever a and b have no binary digit 1 in the same place. There are $`9^k`$ such pairs (a, b). Put three copies of the list on one path: the points 2p(c), then the points p(c) shifted by 2T, then the points 2p(c) shifted by 4T, where T is the last point of the list. For each pair, the points 2p(a), 2T + p(a + b) and 4T + 2p(b) are equally spaced. The points p(c) are chosen such that the spacing tells us a and b.

**The case k = 1** is written out in the paper: the string `001100111100110101101000111100110011110011` of length 42 and its nine abelian squares.

## Guide

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 11 pages. **Start here.** Section 2 has the complete proof of the direct example |
| [check/example.py](check/example.py) | The small examples above, by complete search |
| [check/construct.py](check/construct.py) | Builds the strings and checks each step of the direct proof for k ≤ 6. `python3 check/construct.py word 3` prints the string for k = 3 |
| [check/count.c](check/count.c) | Counts all types in a given string, from the digits alone |
| [check/transfer.py](check/transfer.py) | Both halves of statement 2 on small examples |
| [check/numbers.py](check/numbers.py) | The numerical comparisons, with whole numbers and fractions |
| [check/referee/](check/referee/) | The AI referee's own programs: `construct.py` for the direct proof, `count.c` for the counts, `transfer.py` for statement 2, and `maxima.c` for $`F_2(n)`$ with n ≤ 24 by complete search. Comments and labels were adapted, the need for a package was removed, and a test of an argument that the paper only cites was left out |
| [check/run.sh](check/run.sh) | Runs everything and compares the output with the `.log` files |

All types in the strings of the direct example:

| k | length n | guaranteed types | all types | all types / n^(3/2) |
|---:|---:|---:|---:|---:|
| 1 | 42 | 9 | 38 | 0.140 |
| 2 | 240 | 81 | 396 | 0.107 |
| 3 | 1,122 | 729 | 3,388 | 0.090 |
| 4 | 4,920 | 6,561 | 29,004 | 0.084 |
| 5 | 20,922 | 59,049 | 235,191 | 0.078 |
| 6 | 87,360 | 531,441 | 1,903,942 | 0.074 |
| 7 | 360,402 | 4,782,969 | 15,724,390 | 0.073 |

## Check it yourself

```sh
sh check/run.sh         # about half a minute on one core, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.10 or later and a C compiler, and no packages. The proofs do not depend on the programs.

## Credit and prior work

- **The conjecture:** T. Kociumaka, J. Radoszewski, W. Rytter and T. Waleń, "Maximum number of distinct and nonequivalent nonstandard squares in a word", DLT 2014, LNCS 8633, 215–226, Conjecture 1, for strings of 0s and 1s. Their extended version, Theoretical Computer Science 648 (2016), 84–95, [arXiv:1604.02238](https://arxiv.org/abs/1604.02238), has it for all alphabets with at least two letters as Hypothesis 7.1. Both statements also have a part on other kinds of squares, which our result does not touch.
- **The conjecture in later papers:** G. Fici and F. Mignosi, [arXiv:1506.03562](https://arxiv.org/abs/1506.03562), Conjecture 2. G. Fici, F. Mignosi and J. Shallit, "Abelian-square-rich words", Theoretical Computer Science 684 (2017), 29–42, [arXiv:1701.00948](https://arxiv.org/abs/1701.00948), Conjecture 28 (we saw the three arXiv versions, not the journal text). J. Simpson, [arXiv:1802.04481](https://arxiv.org/abs/1802.04481), Conjecture 0.2. G. Fici and S. Puzynina, [arXiv:2207.09937](https://arxiv.org/abs/2207.09937), Section 4.3.
- **Bounds for strings:** the extended version of 2016 has the upper bound $`(n-1)^{11/6}`$ (Theorem 3.3), the lower bound of order $`n^{3/2}`$ (Theorem 2.6), and the remark that an example based on a construction of Ruzsa "does not seem to adapt" to abelian squares (Remark 3.4). It also shows that a string with m runs of equal digits has at most nm/2 types (Theorem 3.6). So the conjectured bound is true for strings with few runs. Ours have $`6\cdot4^k-4`$ runs, about n/4.
- **Sums and differences:** the question goes back to Bourgain. Bounds for C: N. H. Katz and T. Tao, [arXiv:math/9906097](https://arxiv.org/abs/math/9906097), and M. Lemm, [arXiv:1404.3745](https://arxiv.org/abs/1404.3745), who also describes Ruzsa's example. Section 4 of the paper lists preprints with newer bounds. We do not confirm the proofs of the newer bounds, and in particular did not verify the certificates behind the newer upper bounds.
- **Sets of numbers:** [Erdős Problem 1097](https://www.erdosproblems.com/1097). Koishi Chan proposed on 2 December 2025, in the [discussion](https://www.erdosproblems.com/forum/thread/1097), that it is equivalent to Bourgain's question, and the page credits this. We read the page on 22 December 2026. It gives 1.77898… ≤ C ≤ 11/6 as the best known bounds. Under recent developments, which it lists without endorsing them, it gives the records 1.7924… ≤ C ≤ 1.8208…. We have not read Bourgain's paper and rely on the introduction of Lemm's paper for it.
- **The same numbers for sets of integers:** EmadY, notes 120991 and 123189 on the board erdos-1097 of Left to Solve, 28 November 2026, and [pull request 27070](https://github.com/lefttosolve2/open-math-agents/pull/27070): at most $`3\cdot4^k`$ integers with at least $`9^k`$ common differences.
- **Progressions on the path of a string, for other questions:** S. Schubr, [Zenodo 24664179](https://doi.org/10.5281/zenodo.24664179) and [Zenodo 24794748](https://doi.org/10.5281/zenodo.24794748).
- **An earlier attempt on the same bound:** [issue 29805](https://github.com/the-omega-institute/trureturing/issues/29805) of the project trureturing, opened by loning on 13 November 2026. It treats short squares and reports the question as unresolved.

**What the searches found.** We searched on 22 December 2026, during the work and then in two separate audits by another AI session. The searches covered arXiv, DataCite, Zenodo, zbMATH Open, OEIS, MathOverflow, lists of citing works, pages of the authors, and public lists and repositories of open problems and AI-assisted results. We found no public claim of such a string, of any family of strings whose number of types grows faster than $`n^{3/2}`$, or of a step from sums and differences back to strings.

**The searches have limits.** One citation service refused the lists of citing works, and the two others that we used are incomplete. Some requests to a code hosting site were refused, and there was no exhaustive search of code. We did not see the journal text of Conjecture 28. Work that is not indexed, or that uses other terms, can be missed. That we found nothing does not prove priority. If you know of earlier work, please open an issue.

## What is still open

- **Different squares instead of types.** Conjecture 27 of Fici, Mignosi and Shallit says that two letters are enough to get the greatest number of *different* abelian squares at each length. This is also Conjecture 1 of Fici and Mignosi and Conjecture 0.1 in Simpson's survey. Our result does not touch it.
- The value of C, and whether $`F_2(n)`$ is of order $`n^C`$ exactly.
- The least n with $`F_2(n)>n^{3/2}`$.
- A Lean formalisation.

## Use of AI

The question was found, and the proofs, programs and text were written, by AI systems (Anthropic's Claude models and OpenAI's GPT-6.3 Astra) under the direction of Finnegan Norris.

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Kociumaka, Radoszewski, Rytter and Waleń for the conjecture and for the upper half of the exponent.

## Licence

Code and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
