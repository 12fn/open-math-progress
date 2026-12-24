# The Hornich–Hlawka inequality for functions of the norm

## In short

Walk 3 steps east, then 4 steps north. You are 5 steps from the start. A triangle inequality says 3 + 4 ≥ 5. The **Hornich–Hlawka inequality** is a relative of it for three walks x, y, z:

|x| + |y| + |z| + |x+y+z| ≥ |x+y| + |y+z| + |z+x|.

Here |x| is the length of x. **What happens if we do not count the length itself, but a function f of the length?** For example the logarithm, or a quantity that saturates, like 1 − e^(−t).

- **Theorem.** Let f be increasing, with a slope f′ that is decreasing and convex. In terms of derivatives: f′ ≥ 0, f″ ≤ 0, f‴ ≥ 0. Then

  f(|x|) + f(|y|) + f(|z|) + f(|x+y+z|) ≥ f(|x+y|) + f(|y+z|) + f(|z+x|) + f(0)

  for all vectors x, y, z, in the plane, in space, and in every real or complex inner product space.
- **The question** is from P. Ressel (2015), who proved this for real numbers x, y, z and asked about vectors. C. P. Niculescu wrote in 2024 that no functional inequality of this kind was known.
- **The proof** is short: one page about eight numbers.
- **The theorem is also proved in [Lean](lean/README.md),** a computer program that checks every step of a proof.

![Left side minus right side of the inequality for three equal vectors of length 1. The building blocks of the theorem, with a parameter s, never go below 0. The function min(t, s) goes down to −1 at s = 2](figure/gap.svg)

**Status.** Draft. **One other AI session refereed the notes behind the paper, and another one refereed the paper. No human expert has checked it.** Special cases were known; see [below](#credit-and-earlier-work).

## An example by hand

Take x = 3 steps east, y = 4 steps north, z = 4 steps south.

- The lengths of x, y, z and x+y+z are 3, 4, 4, 3.
- The lengths of x+y, y+z, z+x are 5, 0, 5.

So the inequality says 2f(3) + 2f(4) ≥ 2f(5) + 2f(0), that is **f(3) + f(4) ≥ f(5) + f(0)**.

| f(t) | f(3) + f(4) | f(5) + f(0) | |
|---|---|---|---|
| t | 7 | 5 | true |
| t² | 25 | 25 | equal: Pythagoras |
| t/(1+t) | 0.75 + 0.8 = 1.55 | 0.83 | true |
| ln(1+t) | ln 20 | ln 6 | true |
| t³ | 91 | 125 | **false** |

It is not enough that f is increasing and concave. Take f(t) = min(t, 1) and x = y = z with length ½. Then the left side is ½ + ½ + ½ + 1 = 2.5, and the right side is 1 + 1 + 1 + 0 = 3.

## The results

1. **Theorem 1.** The inequality above, for all f that are continuous on [0, ∞) with f′ ≥ 0, f″ ≤ 0, f‴ ≥ 0. All Bernstein functions (f ≥ 0, f′ ≥ 0, f″ ≤ 0, f‴ ≥ 0, and so on with alternating signs) are of this kind, for example tᵃ with 0 < a ≤ 1, ln(1+t), t/(1+t), 1 − e^(−t). A third derivative is not needed; the paper has the exact condition. One can add b·t² to f, for any real number b.
2. **Theorem 2.** Among the functions with f‴ ≥ 0 there are no others. For these functions it is enough to test f(2t) + 3f(0) ≤ 4f(t) for all t.
3. **If the inequality must also hold for all shifted functions f(s + t), s ≥ 0,** then the functions of Theorem 1 plus b·t² with b ≥ 0 are exactly the possible ones.
4. **An example** shows that f‴ ≥ 0 is not necessary without shifts: f(t) = 15t + 8/t for t ≥ 2, with two other formulas for t < 2.

**Open here:** which functions f are possible in all inner product spaces?

## How the proof works

1. **Building blocks.** Every function of Theorem 1 is a constant plus a mixture of t and the functions s² − (s−t)₊², where u₊ is u if u > 0 and 0 otherwise. So it is enough to prove the inequality for these.
2. **Eight numbers.** The three vectors enter only through the eight numbers |x|, |y|, |z|, |x+y+z|, |x+y|, |y+z|, |z+x|, 0. Three facts are needed: an identity for their squares (M. Fréchet), the Hornich–Hlawka inequality, and one triangle inequality.
3. **Three ranges of s.** For small s and for large s the claim is a line of algebra. Between them the right side minus the left side is a convex function of s. So it is largest at the ends, and there it is at most 0.

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 5 pages. **Start here.** Section 2 has the eight numbers, Section 3 the proof of Theorem 1, Section 4 the other results, Section 5 the earlier work |
| [lean/](lean/README.md) | Lean 4 proof of Theorems 1 and 2 |
| [check/run.sh](check/run.sh) | Runs all checks and compares with the stored output [check/logs/check.log](check/logs/check.log) |
| [check/check.py](check/check.py) | Hlawka's identity with integer coefficients, tests with exact fractions and with random vectors, the examples. With planted errors |
| [figure/figure.py](figure/figure.py) | Draws the picture |

## Check it yourself

```sh
sh check/run.sh        # a few seconds, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.9 or later and no packages. The variable `PYTHON` selects the Python program. If something is wrong, the script stops with the line `CHECKS FAILED` and a non-zero exit code. **The proofs do not depend on it.** How to check the Lean proof is described in [lean/README.md](lean/README.md).

## Credit and earlier work

- **The question and the case of real numbers:** P. Ressel, *The Hornich–Hlawka inequality and Bernstein functions*, J. Math. Inequal. 9 (2015) 883–888, [doi:10.7153/jmi-09-72](https://doi.org/10.7153/jmi-09-72). On vectors: "If an analogue of Theorem 1 holds likewise in this generality, perhaps 'only' for Bernstein functions, remains open for the time being."
- **A related remark:** C. P. Niculescu, *Functional inequalities in the framework of Banach spaces*, [arXiv:2405.20097v2](https://arxiv.org/abs/2405.20097v2), Section 7: "So far, no such functional inequality is known". It is about inequalities attached to Fréchet's identity that include the square root.
- **The powers tᵃ with 0 < a ≤ 1 were known:** D.-Ș. Marinescu and C. P. Niculescu, *A survey of the Hornich–Hlawka inequality*, [arXiv:2407.03278](https://arxiv.org/abs/2407.03278), Theorem 9; for a = 1/2, 1/4, 1/8, … already Ressel. Other positive powers, except t², are not possible: Ressel for a > 2, and S. Lee, [arXiv:2610.23785](https://arxiv.org/abs/2610.23785), for all of them.
- **The case ln(1+t) is not a result of this repository.** The survey says that no extension to inner product spaces is known. Two public lists of machine-assisted results, lean4human and trureturing, have an entry on it of 9 December 2026 ("MultiplicativeHornichHlawkaInnerProductSpaces", "marinescu-niculescu-2024-multiplicative-hornich-hlawka"). We saw only the titles.
- **More on real numbers:** D.-Ș. Marinescu and C. P. Niculescu, *Old and new on the 3-convex functions*, Math. Inequal. Appl. 26 (2023) 911–933, [doi:10.7153/mia-2023-26-56](https://doi.org/10.7153/mia-2023-26-56), Theorem 7: the same inequality for real numbers, without Ressel's condition f ≥ 0.
- **From S² to S:** X. Luo, *Interactions between Hlawka type-1 and type-2 quantities*, Math. Inequal. Appl. 24 (2021) 913–925, [arXiv:2003.06457](https://arxiv.org/abs/2003.06457). Its Section 3.2 extends a theorem of Ressel: for suitable functions the inequality for S² implies the one for S. We read this section. It does not characterise the functions of the norm for which the inequality holds.
- **General real functions on groups and vector spaces:** W. Fechner, *Hlawka's functional inequality*, Aequationes Math. 87 (2014) 71–87, [doi:10.1007/s00010-012-0178-2](https://doi.org/10.1007/s00010-012-0178-2). By its review, which is all we have read, it describes all solutions of the inequality under additional assumptions. The review does not mention functions of the norm.
- **Numbers x, y, z ≥ 0 and vectors in a cone:** T. Popoviciu (1946) for numbers; C. P. Niculescu and S. Sra, [arXiv:2301.08342](https://arxiv.org/abs/2301.08342), for cones.

We found no earlier proof of the general statement in the places searched (24 December 2026: DataCite, web searches, the two lists; no citation index was used).

**Not read:** the journal version of the survey, *A new look at the Hornich–Hlawka inequality*, Results Math. 80 (2025) 149, [doi:10.1007/s00025-025-02464-9](https://doi.org/10.1007/s00025-025-02464-9). It may contain more than the preprint. If you know what is in it, or if you know of other earlier work, please open an issue.

## Status

- **The notes** with a proof of Theorem 1 were written by one AI session and refereed by one other AI session.
- **The paper** was written by a third AI session. It proved every step again, found a shorter proof for the eight numbers, and added Theorem 2, the example and the Lean file.
- **A fourth AI session refereed the paper, the Lean statements and the check program,** with its own programs. It found no wrong statement and no gap. Its corrections are included: credit, one side remark, and wording.
- **In Lean 4,** without `sorry`: Theorem 1 for three times differentiable functions and for the building blocks, with the term b·t²; the examples ln(1+t), t/(1+t), 1 − e^(−t), tᵃ; Theorem 2 for three times differentiable functions. Not in Lean: the shifted functions, functions without a third derivative, more than three vectors, and the example for f‴.
- No peer review, no human expert.

## Use of AI

The proofs, the programs, the search for earlier work and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Ressel for the question and for the case of real numbers.

## Licence

Code, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
