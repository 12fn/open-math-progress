# The diagonal threshold for powers and antipowers has exponent four

## In short

Write a long string of letters and look at neighbouring blocks of equal length. Two extremes are of interest.

- A **power** is one block repeated. `010101` is `01·01·01`, three equal blocks.
- An **antipower** is a row of blocks that are all different. `001100110` is `001·100·110`, three different blocks.

A long string cannot avoid both. How long is long enough to force r equal neighbouring blocks or r neighbouring blocks that are all different? **We show that the answer grows like the fourth power of r, up to logarithmic factors.** The best earlier bounds that we know left everything between the third and the fifth power open.

**The smallest interesting case is r = 3.** The string `00110011` has eight digits. It contains neither three equal neighbouring blocks nor three different ones. Any ninth digit spoils it: `001100110` is `001·100·110`, and `001100111` ends in `1·1·1`. In fact each of the 512 strings of nine 0s and 1s contains one of the two patterns, so the answer for r = 3 is 9. For strings of 0s and 1s and r = 2, 3, 4, 5 it is 2, 9, 24, 55. The program [check/example.py](check/example.py) checks the statements about r = 3.

- **Status:** hand proofs. Two AI referees checked earlier proof notes step by step, one the upper bounds and one the lower bounds, each with its own programs. They found no mathematical error, and their corrections are made. A third AI referee read the present text and found no error in the proofs. It asked for a few corrections of wording, which are made. Nothing is checked in Lean, nothing is peer reviewed, and no human expert has reviewed it.
- **The results are about very large r.** They say little about small cases. Details are below.

## What is proved

Let $`N_\alpha(k,r)`$ be the least length at which every string over an alphabet with $`\alpha`$ letters contains k equal neighbouring blocks or r different ones. The question above is the case k = r. Logarithms are natural.

1. **An explicit upper bound,** for all $`k,r\ge2`$ and every alphabet, even an infinite one:

```math
N_\alpha(k,r)\ \le\ 4kr(r-1)+1024\,r^3\min(k,r)\log(2r).
```

2. **A lower bound of nearly the same size,** for every alphabet with at least two letters and all $`r\ge2^{32}`$:

```math
N_\alpha(r,r)\ >\ \frac{r^4}{2^{36}\log r}.
```

3. **A smaller logarithmic factor.** For all $`k,r\ge2`$ and a constant C we have $`N_\alpha(k,r)\le C\,(kr^2+r^4\log\log(3r))`$. In particular $`N_\alpha(r,r)\le 2C\,r^4\log\log(3r)`$.

4. **Many equal blocks against few different ones.** Let r tend to infinity. If $`k/(r^2\log\log r)\to\infty`$, then $`N_\alpha(k,r)`$ is asymptotically $`kr^2`$. If $`r\le k`$ and k is of smaller order than $`r^2/\log r`$, then $`N_\alpha(k,r)/(kr^2)`$ tends to infinity.

**How large must r be?**

- Bound 1 beats the best published upper bound for k = r from r = 21,889 on.
- Bound 2 beats the earlier cubic lower bound only from about $`r=2^{41}`$.
- Bound 3 is of theoretical interest only. For k = r and with our constants it can beat bound 1 only for numbers r with more than 30,000 digits.
- The proof of bound 2 is probabilistic. It shows that long strings without the two patterns exist, but gives no explicit one.
- **The computer tests do not confirm the growth rate.** They test single steps of the proofs. The strings that we could test directly have $`r\le192`$ and are shorter than those known from the cubic bound.

## Why it is true

**Upper bound.** Suppose that a string is long and avoids both patterns. Put marks on it at regular distances, each covering a long interval. For every block length b, two of the first r blocks are equal. So some marked interval has a copy at distance j·b, where j < r. In such a string a long interval has few copies, because otherwise it would be so repetitive that one of the patterns appears. So few distances are available. But when b runs through many large primes, or through these primes multiplied by one fixed number, all the distances j·b are different. There are too many primes, so the string cannot exist.

**Lower bound.** Join many periodic pieces with random starting points. The lengths of the pieces differ widely, and they are arranged like a tree: a long piece in the middle, shorter ones on both sides, and so on. A short row of blocks meets one piece in a long stretch, and two blocks there are equal. A long row of blocks meets many pieces, and with random starting points two of the blocks are almost surely equal. Marks at the beginnings of the pieces prevent r equal blocks in a row.

## Guide

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 12 pages. **Start here.** Sections 1 to 3 contain the complete proof of the explicit upper bound |
| [check/example.py](check/example.py) | The example above, by complete search |
| [check/numbers.py](check/numbers.py) | From which r each bound is better than others, and the inequalities behind the lower bound for r from 2^32 to 2^400 |
| [check/brute.py](check/brute.py) | The lemmas on marks and copies, on all short words |
| [check/tree_check.py](check/tree_check.py) | Two small examples of the tree construction |
| [check/referee/](check/referee/) | Programs of the two AI referees, described below |
| [check/run.sh](check/run.sh) | Runs everything and compares the output with the `.log` files |

The referees' programs, each with its output in a `.log` file of the same name. Comments and labels were adapted to the paper, and two programs were rewritten to need no packages.

| Program | What it does |
|---|---|
| `exact.cpp` | Exact values of N in 52 small cases, by complete search, and a test of Lemma 6 on every word found |
| `mark.cpp` | Lemma 7 on all binary words of length 10, 13 and 16 |
| `sec2.py` | All inequalities behind the explicit bound, for r from 2 to 10,000 |
| `sieve.cpp` | The estimate for primes by Rosser and Schoenfeld, up to 3·10^8 |
| `inj.py` | Different primes need different distances, on long repetitive words. A control outside the allowed range fails, as it should |
| `sec3.py`, `arith5.py` | The counting argument behind the log log bound |
| `chk.cpp`, `chk_small.py` | The tree construction with small parameters: every position and block length is tested, and compared with a naive search |
| `coll.py` | The probability bound, compared with simulation |
| `cert.py` | The tree construction with its true parameters, r from 2^32 to about 2^80, on 30,000 sampled windows |

## Check it yourself

```sh
sh check/run.sh         # about one minute on one core, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.10 or later and a C++20 compiler, and no packages. The proofs do not depend on the programs.

## Credit and prior work

- **Antipowers, and the fact that N is finite:** G. Fici, A. Restivo, M. Silva and L. Q. Zamboni, [arXiv:1606.02868](https://arxiv.org/abs/1606.02868).
- **The best published upper bound for k = r,** of order $`k^5`$: A. Burcroff, [Electronic Journal of Combinatorics 25(4) (2018), P4.41](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v25i4p41), Theorem 27. It also has the lower bound $`2k^2-2k`$.
- **An upper bound for all k and r, and the rotation argument that we use:** S. Riasat, [master's thesis, University of Waterloo, 2019](https://uwspace.uwaterloo.ca/handle/10012/14974), inequality (3.2) and Lemma 3.2. The bound is $`N(k,r)\le r(kr-k+r)\binom r2`$.
- **Lower bounds and open problems:** L. Fleischer, S. Riasat and J. Shallit, [arXiv:1912.08147](https://arxiv.org/abs/1912.08147). The first version mentions a known upper bound that is cubic in r, without a proof. The second version corrects this to quartic. The authors ask for a subquartic upper bound for the additive term f(r) in an expected formula (2r−4)k + f(r). We do not answer that question.
- **Exact values:** Daniel Liao, [Zenodo 21506338](https://doi.org/10.5281/zenodo.21506338), for four different blocks, and Tyler B. Hughes, [Zenodo 25155946](https://doi.org/10.5281/zenodo.25155946), for r = 5 and 6.
- **The cubic lower bound, the use of random starting points, and the lower half of the first statement in item 4:** the companion draft [antipower-thresholds](https://github.com/12fn/open-math-progress/tree/main/papers/antipower-thresholds).
- **Primes:** J. B. Rosser and L. Schoenfeld, Illinois Journal of Mathematics 6 (1962), 64–94, inequality (3.8).
- **The constant in the lower bound:** our notes had $`2^{44}`$ in place of $`2^{36}`$. The second AI referee found the simplification that gives the better constant.

**What the searches found.** Two searches on 22 December 2026, one by us and one by a separate AI session, covered DataCite, Zenodo, arXiv, zbMATH Open, OEIS, Semantic Scholar, citation indexes, and public lists of open problems and AI-assisted results. We found no earlier upper bound for k = r of order below $`r^5`$ with a proof, no earlier lower bound of order above $`r^3`$, and no earlier statement of item 4. Part of item 4 follows quickly from known arguments, and the paper shows how (remark in Section 6).

**The searches have limits.** One large citation index refused our queries, so not all works that cite the papers above were checked. Work that is not indexed, or that mentions the subject only inside the text, can be missed. That we found nothing does not prove priority. If you know of earlier work, please open an issue.

## What is still open

- The exact order for k = r. The bounds differ by a factor of order log r · log log r. We do not know whether a constant times $`r^4`$ is enough, or whether the order is smaller than $`r^4`$.
- An explicit string that avoids both patterns and is much longer than $`r^3`$.
- The size of $`N_\alpha(k,r)`$ for k between $`r^2/\log r`$ and $`r^2\log\log r`$.
- Burcroff's conjecture that $`N_\alpha(k,k)`$ is the same for all alphabets with at least two letters.
- A Lean formalisation.

## Use of AI

The question was found, and the proofs, programs and text were written, by AI systems (Anthropic's Claude models and OpenAI's GPT-6.3 Astra) under the direction of Finnegan Norris.

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Burcroff and Riasat for the earlier upper bounds.

## Licence

Code and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
