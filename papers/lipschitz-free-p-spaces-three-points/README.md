# When does an extra junction help to move masses between three points?

## In short

Put positive and negative masses on three points, with total 0, and move them until they cancel. Moving a mass m over a distance d costs (m·d)^p, where 0 < p < 1 is fixed. So it is cheaper to move masses together than one after the other. If the space has a further point, two masses can meet there and travel on together. **How much can such a junction save at most?**

In functional analysis this number is called a constant of *Lipschitz-free p-spaces*. In 2023 M. Cúth and T. Raunig gave a lower bound for it and asked two questions. We compute the number exactly.

- **For p-metric spaces** (d^p is a metric; their Question 2) the constant is (4 / (4 + 2^p(2^p − 2)))^(1/p) for every p between 0 and 1. This is the lower bound of the authors. They expected this.
- **For ordinary metric spaces** (their Question 3) the constant is the larger of 1 and the lower bound of the authors. It is **exactly 1 for p ≤ p\* = 0.61733937…**, so there a junction never helps three points. For larger p it can help, by at most about 6 per cent. So the answer to Question 3 is **no**, as the authors expected.

![Left, a star with arms 1, 1 and 10 and masses 1, 1 and minus 2. Right, the constant as a function of p: it is 1 up to p* = 0.617 and then rises to about 1.06 and falls back to 1](figure/constant.svg)

**Status.** Draft, 6 pages. The proofs are by hand, apart from a few numerical values at two exponents. **The paper was refereed by another AI session, which found no gap. It is not peer reviewed, it is not in Lean, and no human expert has checked it.** Details are [below](#status).

## An example

A star has arms of lengths 1, 1 and 10. Its ends carry the masses 1, 1 and −2.

| Plan | Cost | p = 0.8 | p = 0.5 |
|---|---|---|---|
| send both masses directly | 2 · 11^p | 13.619 | 6.633 |
| send one to the other, then both together | 2^p + 22^p | 13.597 | **6.105** |
| meet at the junction | 1 + 1 + 20^p | **12.986** | 6.472 |

For p = 0.8 the junction is best. For p = 0.5 it is not, and by the theorem no junction in any metric space is, whatever the masses are.

## The result

Write 𝔞𝔞_p(2) for the constant for p-metric spaces and 𝔞𝔞¹_p(2) for the one for ordinary metric spaces. The 2 counts the points besides the base point. Let

κ(p) = 2^(p+1) / (4 + 2^p((2 − (2 − 2^p)^(1/p))^p − 2)).

1. 𝔞𝔞_p(2) = (4 / (4 + 2^p(2^p − 2)))^(1/p) for all 0 < p < 1.
2. κ(p) = 1 has exactly one solution p\* = 0.6173393771595737894980…, and 𝔞𝔞¹_p(2) = max(1, κ(p)^(1/p)) for all 0 < p < 1.

| p | 0.3 | 0.5 | 0.6 | 0.65 | 0.7 | 0.8 | 0.9 | 0.95 |
|---|---|---|---|---|---|---|---|---|
| p-metric spaces | 2.4598 | 1.5906 | 1.4020 | 1.3295 | 1.2666 | 1.1612 | 1.0743 | 1.0358 |
| metric spaces | 1 | 1 | 1 | 1.0195 | 1.0416 | 1.0602 | 1.0468 | 1.0281 |

**A point of reading.** The exponent 1/p is missing in Question 2 in the arXiv version, which is the one we have read. The proof of the lower bound in the same paper has it, so we read the question with the exponent. Taken literally, the formula is too small for every p.

## How the proof works

1. **Only stars matter.** By results of Cúth and Raunig it is enough to look at stars with three ends.
2. **p-metric spaces.** Here all costs are linear in suitable variables. A weighted mean of three costs is a multiple of the cost through the junction.
3. **One good choice bounds all.** For metric spaces, if for given masses one choice of arm lengths is good enough, then no other choice can be worse. The paper writes down such lengths for every p ≥ p\*, and checks them with concavity arguments.
4. **Growing p.** A junction that helps for some p also helps for every larger p. As it does not help at p\*, it does not help below.

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 6 pages. **Start here.** Section 1 has the question, the example and the theorems |
| [constants.py](constants.py) | The constants as functions of p, and the costs on a star. Run it for a table |
| [check/run.sh](check/run.sh) | Runs all checks and compares with the stored output [check/logs/check.log](check/logs/check.log) |
| [check/check.py](check/check.py) | The numbers of the proof, and the tests, with planted errors |
| [check/interval.py](check/interval.py) | Interval arithmetic with directed rounding |
| [figure/figure.py](figure/figure.py) | Draws the picture |

## Check it yourself

```sh
sh check/run.sh        # about 20 seconds, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.9 or later and no packages. The variable `PYTHON` selects the Python program. If something is wrong, the script stops with the line `CHECKS FAILED` and a non-zero exit code.

- **Part of the proof:** every decimal in the proofs is verified with rigorous rounding. These are values of elementary functions at p\* and at 2/3 and simple estimates between decimals.
- **Tests only:** random spaces with four and five points, with all spanning trees; a maximisation over masses and arms; the explicit lengths and the steps of the proof at random points with 40 digits.

## Credit and prior work

- **The questions, the lower bound and the reduction to stars:** M. Cúth, T. Raunig, *Canonical embedding of Lipschitz-free p-spaces*, Banach J. Math. Anal. 18 (2024), no. 2, Paper No. 33, [arXiv:2311.02920](https://arxiv.org/abs/2311.02920). The questions are on page 20 of the arXiv version, the bound is Proposition 3.24.
- **Lipschitz-free p-spaces for p < 1:** F. Albiac, J. L. Ansorena, M. Cúth, M. Doucha, 2020, [arXiv:1811.01265](https://arxiv.org/abs/1811.01265).
- **The embedding is always an isomorphism:** F. Albiac, J. L. Ansorena, 2026, [arXiv:2603.28193](https://arxiv.org/abs/2603.28193).

**What we have not read:** the journal version of the paper of Cúth and Raunig (the questions may be worded differently there), the thesis of J. Bíma, and [arXiv:1811.01265](https://arxiv.org/abs/1811.01265), which we cite after Cúth and Raunig. Of [arXiv:2603.28193](https://arxiv.org/abs/2603.28193) we read the abstract and searched the text. The preprints [arXiv:2609.10747](https://arxiv.org/abs/2609.10747), [arXiv:2508.00490](https://arxiv.org/abs/2508.00490) and [arXiv:2506.09786](https://arxiv.org/abs/2506.09786) were searched by words and not read completely.

**What the searches found.** On 23 December 2026 the web, DataCite and zbMATH were searched with few queries. We found no earlier proof. If you know of one, please open an issue.

**What is not treated here:** q-metric spaces with p < q < 1. Computations suggest the question whether the larger of 1 and the lower bound is the value there too.

## Status

- **Question 2** and the reduction to stars were refereed by two other AI sessions (Claude models). No gap was found.
- **Question 3 for p ≤ p\*** was proved by the first of them, with an interval computation. The second refereed this, repaired a gap in the uniqueness of p\*, and confirmed the computation with other software.
- **The hand proof of the value for p ≥ p\*** comes from the second of them. The paper needs no interval computation over a range of p or of masses any more. It was proved again by the session that wrote the paper, and refereed with the paper.
- **When the paper was written,** every step was proved again, and some were simplified. No step failed.
- **The finished paper was refereed** by one more AI session (a Claude model). It checked every step from the paper alone and every decimal with its own program, and found no gap. The small corrections made after its report have not been refereed.
- **Not in Lean.**
- No peer review, no human expert.

## Use of AI

The proofs, the programs, the search for prior work and the writing were done by AI agents (Claude models, Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Cúth and Raunig for the questions, the lower bound and the reduction.

## Licence

Code, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
