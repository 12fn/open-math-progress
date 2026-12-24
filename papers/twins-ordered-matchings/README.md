# Larger twins in ordered uniform matchings

## In short

Take a string in which every letter occurs exactly three times. Pick some of the letters and delete all others. Then pick the same number of *other* letters and again delete all others. If the two remaining strings have the same pattern, so that one becomes the other by renaming the letters, the two groups of letters are called **twins**.

**A small example.** In `ABABCADBCCDD` the letters A, C and the letters B, D are twins:

```text
keep A and C:   AACACC
keep B and D:   BBDBDD      the same pattern, with B for A and D for C
```

How large must the largest twins be in *every* string of this kind with n different letters? In a random string they typically have size about the square root of n. Andrzej Dudek, Jarosław Grytczuk and Andrzej Ruciński asked for the worst case, and conjectured that it is about the square root of n as well. They proved a guarantee of order $`n^{1/5}`$. **We prove a guarantee of order $`n^{3/8}`$.** The conjectured $`n^{1/2}`$ remains open. There is a similar improvement if every letter occurs r times, for each fixed r ≥ 3.

- **Status:** hand proof. One AI referee checked the proof notes line by line with separate programs and found no mathematical error. Its corrections are made. The present text was written after that. A second AI referee checked it in the same way and found no error in the proofs of the theorems. Nothing is checked in Lean, nothing is peer reviewed, and no human expert has reviewed it.
- **A part of the improvement was within easy reach.** The exponent 1/3 follows in a few lines from an argument of the three authors for random strings. The step from 1/3 to 3/8 needs more.
- **Only extremely long strings.** The constants in the proof are tiny. For r = 3 the main argument starts only when n has about 174 digits.

## What is proved

Let $`t^{(r)}(n)`$ be the largest size of twins that occur in every string in which each of n letters occurs exactly r times. Such a string is also called an ordered r-matching of size n. The known bounds, by Dudek, Grytczuk and Ruciński, say that $`t^{(r)}(n)`$ is at least of order $`n^{3/(5(2^{r-1}-1))}`$ and at most of order $`n^{2/(r+1)}`$.

**Theorem 1.** For every fixed r ≥ 3 there is a constant $`c_r>0`$ such that for all n ≥ 2

```math
t^{(r)}(n)\ \ge\ c_r\,n^{3/(3r-1)} .
```

| r | known exponent | simple argument | Theorem 1 | conjectured |
|---:|---:|---:|---:|---:|
| 3 | 1/5 = 0.200 | 1/3 = 0.333 | 3/8 = 0.375 | 1/2 = 0.500 |
| 4 | 3/35 = 0.086 | 1/4 = 0.250 | 3/11 = 0.273 | 2/5 = 0.400 |
| 5 | 1/25 = 0.040 | 1/5 = 0.200 | 3/14 = 0.214 | 1/3 = 0.333 |
| 6 | 3/155 = 0.019 | 1/6 = 0.167 | 3/17 = 0.176 | 2/7 = 0.286 |

- **The simple argument** gives the exponent 1/r. It is the block argument of Dudek, Grytczuk and Ruciński for random matchings with another block size. We state it as a lemma, not as a result.
- **For r = 2 the formula gives 3/5, and this was known.** It is a theorem of Bukh and Rudenko on permutations, carried over to matchings by Dudek, Grytczuk and Ruciński. So we state everything for r ≥ 3 only.
- **A further tiny gain.** For every r ≥ 3 the exponent can be raised a little more. For r = 3 it becomes 1530/4079, which is larger than 3/8 by about 0.00009. For larger r the gain is far smaller still. This is in Section 5 of the paper because of its method, not because of the number.

## Why it is true

Cut the string into K blocks of equal length and note for each letter which blocks contain its r copies. If two letters have the same list of blocks, we can put one into each twin, and the order of the blocks takes care of most comparisons. If no block is used twice, it takes care of all of them.

With few blocks, many letters share their list, and this gives the exponent 1/r. To get more, we take more blocks. Then all lists may be different, and we ask only that two letters agree in the blocks of their *later* copies. The first copies need extra care: their order must be the same in both twins. For this there is a known lemma: among three orders of s objects, two agree on at least $`s^{1/3}`$ of them. So we look for lists that occur three times.

The difficulty is that some lists may occur very often and others hardly ever. We cut the string at the first copies again and again into halves, look at all levels of this division at once, and show by counting that one level works well enough.

**What stops the method.** The lemma on three orders gives only a cube root, and it cannot be improved for arbitrary orders. Suppose that the later copies caused no loss at all within a stretch of the string, but that each pair still uses up its own blocks, as in our proof. Then the exponent for r = 3 would be 3/7, still less than 1/2. Moreover two estimates in the proof break down before that point. These are limits of this proof, not evidence against the conjecture.

## Guide

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 13 pages. **Start here.** Section 2 is the plan in words, Sections 3 and 4 contain the complete proof of Theorem 1 |
| [check/example.py](check/example.py) | The example above, and two more strings with their largest twins |
| [check/twelve.py](check/twelve.py) | With three copies of each letter, 12 letters always contain twins of size two, and 11 letters need not |
| [check/numbers.py](check/numbers.py) | All exponents, constants and thresholds, for r from 3 to 8 |
| [check/lemmas.py](check/lemmas.py) | The single lemmas on small cases, mostly complete |
| [check/small.cpp](check/small.cpp) | The largest twins in all strings with three copies of up to 5 letters |
| [check/referee/](check/referee/) | The AI referee's own programs, described below |
| [check/run.sh](check/run.sh) | Runs everything and compares the output with the `.log` files |

The referee wrote these programs separately from ours. Comments and labels were adapted to the paper, and the need for a package was removed. A program that checked the exponents and thresholds is left out, because `numbers.py` does the same.

| Program | What it does |
|---|---|
| `lib.py` | The whole proof as a procedure, with all counting inequalities as assertions, and a test for twins that reads only the string |
| `greedy.py` | Random and structured strings with 1000 and 8000 letters. Here the simple argument does nearly all the work |
| `dense.py` | Strings with up to 34,220 letters in which the simple argument finds nothing, so that the later steps are really used |
| `thin.py` | The selection behind the further tiny gain |
| `small.py` | The simple argument on 21,500 short strings, complete, and the counting over all levels |
| `extend.cpp` | Counts strings without twins of size two, by another method than `small.cpp` |

**The tests check single steps on small cases. They say nothing about the growth rate,** which rests on the proof alone.

## Check it yourself

```sh
sh check/run.sh         # about 20 seconds on one core, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.10 or later and g++ with C++17, and no packages.

## Credit and prior work

- **The problem, the conjecture, both earlier bounds, and the block argument:** A. Dudek, J. Grytczuk and A. Ruciński, "Twins in ordered hyper-matchings", Discussiones Mathematicae Graph Theory 45 (2025), 377–394, [doi:10.7151/dmgt.2535](https://doi.org/10.7151/dmgt.2535), [arXiv:2310.01394](https://arxiv.org/abs/2310.01394). The conjecture is Conjecture 8 there and Conjecture 4.1 in the preprint. The authors also prove the conjectured order for almost all matchings.
- **The case r = 2, and the pattern of our proof:** B. Bukh and O. Rudenko, "Order-isomorphic twins in permutations", SIAM Journal on Discrete Mathematics 34 (2020), 1620–1622, [arXiv:2003.00363](https://arxiv.org/abs/2003.00363). Their proof of Theorem 1 already works stretch by stretch, takes three candidates for each place, uses the lemma on three orders, and then removes what lies near the places used. The new parts for r ≥ 3 are the treatment of whole lists of blocks and the counting over all levels of the division. For matchings with r = 2 see A. Dudek, J. Grytczuk and A. Ruciński, [arXiv:2210.14042](https://arxiv.org/abs/2210.14042).
- **The lemma on three orders:** P. Beame and D.-T. Huynh-Ngoc, Electronic Colloquium on Computational Complexity, TR08-024 (2008), Lemma 5.9.
- **Common orders among more than three** (used for the tiny gain): B. Bukh and L. Zhou, "Twins in words and long common subsequences in permutations", Israel Journal of Mathematics 213 (2016), 183–209, [arXiv:1307.0088](https://arxiv.org/abs/1307.0088), Theorem 24. The same paper shows that the cube root cannot be improved by taking more orders.
- **The family of 51 sets** (used for the tiny gain): H. L. Abbott and D. Hanson, Canadian Mathematical Bulletin 12 (1969), 823–829. We took it from J. Mathews, M. K. Panda and S. Shannigrahi, [arXiv:1308.5766](https://arxiv.org/abs/1308.5766).

**Ongoing work.** The size of twins in ordered matchings is a stated research task of a current project of Andrzej Ruciński, funded by the National Science Centre of Poland ([2024/53/B/ST1/00164](https://projekty.ncn.gov.pl/en/?projekt_id=622125), January 2025 to January 2029). Its public description names no particular exponents. Look there too for further progress.

**What the searches found.** We searched on 22 December 2026, during the work and then in a separate audit by another AI session. The searches covered arXiv, DataCite, Zenodo, zbMATH Open, Semantic Scholar, OpenCitations, OEIS, MathOverflow, pages of the authors, and public lists and repositories of open problems and AI-assisted results. We found no public proof or claim of the exponents in Theorem 1 or Section 5 for any r ≥ 3.

**The searches have limits.** One citation index refused the list of citing works, and two others were used in its place. Code hosting sites could not be searched completely. Work that is not indexed, or that uses other terms, can be missed. That we found nothing does not prove priority. If you know of earlier work, please open an issue.

## What is still open

- The conjecture, for every r ≥ 2.
- For r = 3, any exponent above 1530/4079, for example 2/5.
- A Lean formalisation.

## Use of AI

The question was found, and the proofs, programs and text were written, by AI systems (Anthropic's Claude models and OpenAI's GPT-6.3 Astra) under the direction of Finnegan Norris.

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Dudek, Grytczuk and Ruciński for the problem and the earlier bounds, and Bukh and Rudenko for the method for permutations.

## Licence

Code and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
