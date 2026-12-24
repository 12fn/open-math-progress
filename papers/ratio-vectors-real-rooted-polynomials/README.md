# When does the ratio vector determine a real-rooted polynomial?

## In short

Take a polynomial whose zeros are all real and different. Between two neighbouring zeros its curve has exactly one turning point. Write down where it lies, as a fraction of the gap: 1/2 is the middle, 1/3 is closer to the left zero. The list of these fractions is the **ratio vector**. It does not change if the picture is moved or stretched sideways.

**Do the fractions determine the zeros, up to moving and stretching?** In 2008 Alan Horwitz conjectured that they do. This was known for up to 4 zeros. **The answer depends only on the number of zeros:**

- **5 zeros: yes.**
- **6 or more zeros: no.** For example, there are two polynomials of degree 6 with the same fractions 1/3, 20/39, 1/2, 19/39, 2/3 and really different zeros.

Both answers hold for all multiplicities, and also if these are arbitrary positive real numbers. With N ≥ 6 zeros there are even ⌊N/3⌋ functions with the same fractions, so 3 for N = 9 and 4 for N = 12.

![Two curves, one above the other, each with six zeros and five turning points. The fractions at the turning points are the same in both, 1/3, 20/39, 1/2, 19/39, 2/3. The zeros of the first are ±1, ±1.109, ±1.491, those of the second ±1, ±1.045, ±1.293](figure/sextics.svg)

The gap from −1 to 1 is drawn shorter than it is, and every arch is drawn with the same height. The rest is to scale.

**Check it on a pocket calculator.** The first polynomial has the zeros ±1, ±b, ±c with the b and c of the first row, the second one those of the second row. The turning points on the right are the square roots of the two solutions y of 3y² − 2(1 + b² + c²)y + (b² + c² + b²c²) = 0.

| b | c | turning points | (first − 1) / (b − 1) | (second − b) / (c − b) |
|---:|---:|---|---:|---:|
| 1.10915542 | 1.49124390 | 1.05317828 and 1.36388107 | **0.48718** | **0.66667** |
| 1.04501988 | 1.29293063 | 1.02193276 and 1.21029371 | **0.48718** | **0.66667** |

Here 19/39 = 0.48718. The other three fractions follow from the symmetry.

**The exact proof** is also short. Let

```math
f(u)=u^4-111u^3+2777u^2-7410u+758290 .
```

Section 3 of the paper shows by multiplying out: whenever u > 0 and f(u) = 0, the numbers

```math
b=1+\frac{234}{u^2+73},\qquad c=1+\frac{18(u+13)}{u^2+73}
```

give exactly the fractions above. Now f(45) = 34015 and f(46) = −33278, and f(71) = −85403 and f(72) = 64066. So f has one zero between 45 and 46 and another one between 71 and 72. They give the two rows of the table.

- **What is checked.** All proofs are by hand. The case of 5 zeros and the pair of sextics above are also **checked in Lean 4** with Mathlib, with the standard axioms only. **The general theorem for 6 or more zeros is not checked in Lean.**
- **Who has read it.** A separate AI referee read an earlier version of the paper with the proofs for 5 zeros and for the pair above, and found no error in them. The general theorem came later. Another AI referee checked the notes with its first proof, found it proved, and proposed a shorter proof. The paper contains the shorter proof, written out in full. After this change a further AI referee read the whole text, derived the proofs again, tested the general theorem with its own program, and found no error in a proof. Its small corrections are included. Nothing is peer reviewed, and no human expert has read it.

## What is proved

Let $`p(x)=\prod_{k=1}^N|x-r_k|^{m_k}`$ with $`r_1<\dots<r_N`$ and exponents $`m_k>0`$. The question is whether the exponents and the ratio vector determine the zeros up to $`x\mapsto ax+b`$ with $`a>0`$.

| Number N of zeros | Exponents | Answer | Proof |
|---|---|---|---|
| 3, 4 | all | yes | Horwitz; short proofs in Section 2 of the paper |
| 5 | all | **yes** | by hand, and in [Lean 4](lean/README.md) |
| 6 | all 1 | **no**, the explicit pair above | by hand, and in [Lean 4](lean/SIX.md) |
| 6 or more | all | **no**, at least ⌊N/3⌋ functions share a ratio vector | by hand, not in Lean |

## Why five zeros are enough and six are not

**Five zeros.** Every exponent, divided by the sum of all exponents, is a product of simple fractions in the gaps and the ratios. We compare two sets of gaps with the same ratios. If the third gap is larger, relative to the second, then the formulas for the second and the fourth exponent force the other gaps to change in a definite direction. Then the formula for the first exponent gives a larger value, but the exponent is fixed. So the gaps agree.

**Six or more zeros.** Put the zeros in groups of three, each group very small and far from the others. The two fractions inside a group hardly notice the other zeros. For a suitable shape of the group they notice its size only through a quadratic function, and a quadratic function takes the same value at two sizes. So every group has two possible sizes with the same inner fractions. The fractions between the groups give one more condition, and it can be met by at least two choices of the sizes. With five zeros there is only one group of three, so this does not work.

## Guide

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 11 pages. **Start here.** Section 2 has the case of five zeros, Section 3 the pair above, Section 4 the general theorem for six or more zeros |
| [lean/](lean/README.md) | The case of five zeros and the pair of sextics in Lean 4, with notes on what they cover |
| [check/hand.py](check/hand.py) | The pair above: exact algebra, then the ratios computed independently |
| [check/five.py](check/five.py) | The identities in the proof for five zeros, and tests on random data |
| [check/families.py](check/families.py) | Families with one ratio vector for nine exponent vectors with 6 to 11 zeros, computed along the proof. A test |
| [check/logs/](check/logs/) | Stored outputs |
| [figure/figure.py](figure/figure.py) | Draws the picture for this page and for the paper |

## Check it yourself

```sh
sh check/run.sh        # about half a minute on one core, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.10 or later with mpmath and sympy. The variable `PYTHON` selects the Python program. For the Lean files see [lean/README.md](lean/README.md).

**What the programs show.** No program is a part of a proof. They check the algebra of the paper and test the statements on examples.

## Credit and prior work

- **The conjecture:** A. Horwitz, "Ratio vectors of polynomial-like functions", Journal of Inequalities in Pure and Applied Mathematics 9 (2008), no. 3, Article 76, Conjecture 2.2 on page 10, also [arXiv:math/0509488](https://arxiv.org/abs/math/0509488).
- **Three and four zeros:** the same paper, and for four simple zeros A. Horwitz, "Ratio vectors of fourth degree polynomials", Journal of Mathematical Analysis and Applications 313 (2006), 132–141, [arXiv:math/0312404](https://arxiv.org/abs/math/0312404).
- **Bounds for the ratios:** G. Peyser (1967), P. Andrews (1995), Horwitz (1997 and 2008) and A. Melman (2008).
- **A recent neighbour:** Y. Gati and V. P. Kostov, [arXiv:2512.07322](https://arxiv.org/abs/2512.07322), on critical points and midpoints. It does not treat this question.

**A paper that should be compared.** Boelkins and Wells, Missouri Journal of Mathematical Sciences 19 (2007), 15–28, was not available to us. As far as we could learn, it computes ratio vectors of special families, and it could contain a remark on this question.

**What the searches found.** A separate AI session searched on 23 December 2026 and found nothing that proves, refutes or implies the conjecture. GitHub was searched by name and topic on the same day, and nothing relevant was found. Both searches were made before the general theorem was proved. They looked for the conjecture and not for the number of functions that share a ratio vector. Work that is not indexed, or that uses other terms, can be missed. If you know of earlier work, please open an issue.

## What is still open

- The largest number of functions, up to moving and stretching, that can share one ratio vector. For N ≥ 6 zeros and any exponents we know that it is at least ⌊N/3⌋.
- Whether this number can be infinite.

## Use of AI

The proofs, the programs, the Lean files, the refereeing, the prior-work audit and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Horwitz for the conjecture and for three and four zeros.

## Licence

Code, Lean files, figure and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
