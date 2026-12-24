# When can antenna panels work on their own without losing information?

## In short

A large base station has many antennas, grouped in **panels**. If every panel sends all its data to one central processor, the cables become the bottleneck. So each panel should first do a small calculation of its own, and a fixed module should add up the results. How small can the calculation be so that **no information is lost**?

In 2023 J. Vidal Alegría and F. Rusek described a very simple module for this. It is a matrix with few nonzero entries, almost all of them equal to 1. They **conjectured** that it always works down to the bound

L ≥ K · (M_P − T_P) / (M_P − 1).

Here M_P is the number of panels, L the number of antennas in a panel (and of multiplications per antenna), K the number of users, and T_P · L the number of values that reach the central processor. They proved some families of cases and tested many others by simulation.

- **The conjecture is true** if the channel is random with a density, for example with independent Gaussian entries. This is the example that the authors name.
- **The bound is exact,** as the simulations of the authors indicated. Below it almost no channel works. No other module of the same type (a matrix Ã ⊗ I_L) does better, and a dense random one only does equally well. So the simple 0/1 matrix loses nothing.
- **"Random" has to be read with care.** The definition in the 2023 paper only asks that every submatrix of the channel has full rank. Under this weaker condition the statement fails. We give a channel matrix with 8 rows and 3 columns of small whole numbers as a counterexample.

![Left, the 9 by 6 matrix with an identity matrix on top and three coloured rows below. Right, a 3 by 5 rectangle cut into squares of sides 3, 2, 1 and 1](figure/matrix.svg)

The matrix of the algorithm for 9 panels and T_P = 6. The lower right part is a 3 × 5 rectangle. It is cut into squares, always the largest that fits, and each square is an identity matrix. This is the Euclidean algorithm for 5 and 3. For K = 8 users this matrix works with L = 3.

**Status.** Draft, 6 pages. The proofs are by hand. **Two other AI sessions have refereed it, one the notes behind the paper and one the text. It is not in Lean, and no human expert has checked it.** Details are [below](#status).

## The result

The question is whether the channel matrix H (size M_P·L × K) can be written as **H = W A X**. Here W has one free L × L block for each panel, A = Ã ⊗ I_L is the fixed module, and X is the work of the central processor. This is the *WAX decomposition*.

1. **A criterion for every Ã.** Almost every H has a decomposition if and only if every nonempty set C of rows of Ã satisfies K · (rank(C) − 1) ≥ (K − L) · (|C| − 1). Otherwise almost every H has none.
2. **No Ã beats the bound.** Take for C the set of all rows.
3. **The matrices of the algorithm reach the bound**, for all M_P and T_P. The first column of the lower part needs a mild condition. We give it exactly in the range where the 2023 paper asks for one.
4. **Separate groups.** If the panels form P groups of equal size that do not cooperate, the bound becomes L ≥ K(M_P − T_P)/(M_P − P). For groups of unequal size this is necessary, but not always enough. This formula is used in a paper of 2026 by J. Vidal Alegría, J. Vieira and O. Edfors. Our proof covers it, for channels with a density.

## The counterexample

Take 4 panels, T_P = 2, L = 2, K = 3, and let Ã have the rows (1,0), (0,1), (1,1), (2,1). Here the bound holds with equality. Let the panels have the channels

| panel 1 | panel 2 | panel 3 | panel 4 |
|---|---|---|---|
| 3 7 4 | 3 4 7 | 5 3 1 | 2 6 7 |
| 1 −5 1 | 1 −2 −2 | −1 −1 4 | 4 6 3 |

All 164 square submatrices of the 8 × 3 matrix have a nonzero determinant. But in each of the panels 1, 2 and 3 the two rows add up to the same vector (4, 2, 5). This hidden relation makes a decomposition impossible. The paper has a proof of half a page that can be followed by hand. It also has an example of the same size where the decomposition exists.

## How the proof works

1. **Turn the question into ranks.** H has a decomposition exactly if certain subspaces, one for each panel, have the same sum when any one panel is left out.
2. **Compute the ranks** for almost every H. This is a known kind of result: the matroid union theorem, or a theorem of L. Lovász (1977) on generic points in subspaces. We have not read the paper of Lovász, so we give a short proof.
3. **Pass to the dual.** This gives the criterion for the rows of Ã.
4. **Check the criterion** for the matrices of the algorithm, by induction along the Euclidean algorithm.

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 6 pages. **Start here.** Section 1 has the statements, Section 2 three points of reading, Section 3 the two examples, Sections 4 and 5 the proofs |
| [wax.py](wax.py) | The matrix of the algorithm, the criterion, and a program that finds W and X for a given H |
| [check/run.sh](check/run.sh) | Runs all checks and compares with the stored output [check/logs/check.log](check/logs/check.log) |
| [check/check.py](check/check.py) | The tests, with planted errors |
| [figure/figure.py](figure/figure.py) | Draws the picture |

## Check it yourself

```sh
sh check/run.sh        # a few seconds, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.9 or later and no packages. The variable `PYTHON` selects the Python program. The script solves H = W A X directly as a system of linear equations, for random H modulo the prime 2⁶¹ − 1, and multiplies out the result. It does not use the formulas of the proof for this. It compares the answer with the theorems for all M_P ≤ 8, L ≤ K ≤ 6, for some larger cases and for 900 random matrices Ã. It checks both examples exactly. If something is wrong, it stops with the line `CHECKS FAILED` and a non-zero exit code. **The proof uses the computer only for the 164 determinants of the counterexample** and for one side remark. The rest of the script is a test, not a proof.

## Credit and prior work

- **The algorithm and the conjecture:** J. Vidal Alegría, F. Rusek, *Trade-offs in decentralized multi-antenna architectures: Sparse combining modules for WAX decomposition*, IEEE Trans. Signal Process. 71 (2023), 2879–2894, [arXiv:2309.04297](https://arxiv.org/abs/2309.04297). Conjecture 1 is on page 8 of the arXiv version. Their Propositions 3 to 5 treat the cases where the Euclidean algorithm stops early.
- **The WAX decomposition:** J. Vidal Alegría, F. Rusek, O. Edfors, 2021, [arXiv:2012.00572](https://arxiv.org/abs/2012.00572).
- **Separate groups of panels:** J. Vidal Alegría, J. Vieira, O. Edfors, 2026, [arXiv:2606.31911](https://arxiv.org/abs/2606.31911), formulas (8) and (16).
- **The tools** are standard: the matroid union theorem of J. Edmonds and C. St. J. A. Nash-Williams, matroid duality, and in essence the theorem of L. Lovász, *Flats in matroids and geometric graphs* (1977).

**Three points of reading.** Some formulas in the 2023 paper contain small slips of notation. The value of Q_tot needs a leading 0 when T_P − 1 < M_P − T_P. In Algorithm 1 the two directions of stacking are exchanged. And the condition on the first column can be read in two ways. The text and the figure of the paper show what is meant. Section 2 of our paper explains how we read them.

**What we have not read:** the journal version of the 2023 paper, the paper of 2021 (we quote it from the 2023 paper), the paper of Lovász, and the book of J. Oxley and the original papers on matroid union. We have not checked the proofs of Propositions 3 to 5, and we do not use them.

**What the searches found.** On 23 December 2026 the web, DataCite and zbMATH were searched with few queries. We found no earlier proof of the conjecture. If you know of one, please open an issue.

**What is not treated here:** channels with a special structure (for example sparse ones), and modules that are not of the form Ã ⊗ I_L.

## Status

- **When the paper was written,** every step of the notes behind it was proved again. No step failed.
- **The notes were refereed by a second AI session** (also a Claude model) on 23 December 2026. It checked every step by hand and tested the statements with its own programs. It found no gap in the proofs. It found the counterexample above and asked for corrections, and all of them were made.
- **The text was refereed by a third AI session** (also a Claude model) on the same day. It checked every statement by hand and with its own programs. It found no gap in the proofs. It found one wrong example in a side remark and asked for other corrections, and all of them were made.
- **Not in Lean.**
- No peer review, no human expert.

## Use of AI

The proofs, the programs, the search for prior work and the writing were done by AI agents (Claude models, Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Vidal Alegría and Rusek for the algorithm and the conjecture.

## Licence

Code, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
