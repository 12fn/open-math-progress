# Another proof that nine or more equal coorbital satellites form a regular polygon

**Krystian Boruszewski claimed the full theorem first**, for every n ≥ 9, in a [preprint of 4 December 2026](https://doi.org/10.5281/zenodo.24808033). **Xiuzhi Yang** also claims the full theorem, and also before us: an archive with a Chinese manuscript has been [public on GitHub](https://github.com/HandsomeSteven666/coorbital-polygon-uniqueness) since 8 December 2026, and an English manuscript since 19 December ([Zenodo, 22 December](https://doi.org/10.5281/zenodo.25525455)). This page is only another proof, by a different method.

**In plain English.** Take one heavy body and n very light bodies of equal mass that share its orbit. For which spacings can the whole pattern turn rigidly, without changing shape? In the limit where the light masses go to zero and the bodies stay apart, this is a system of n equations for n angles. Equal spacing always works. For every n ≥ 9 it is the only answer.

> **Checking status (22 December 2026):** computer-assisted proof, **not in Lean**. Written by AI agents (see below), then checked by two separate AI referees, who both say sound and asked only for changes of wording, which are made here. A separate machine also replayed the certificate twice with its own programs. **No human expert has reviewed it.**

## Exact statement

For distinct angles θ₀, …, θₙ₋₁ on the circle put

```math
h(t)=\frac{\cos(t/2)}{4\sin^2(t/2)}-\sin t\quad(0<t<2\pi),
```

continued with period 2π.

**Theorem.** Let n ≥ 9. If $\sum_{j\ne i}h(\theta_i-\theta_j)=0$ for every i, then the angles form a regular n-gon.

**Consequence.** Take planar central configurations of masses 1, ε, …, ε with n ≥ 9 small bodies, and let ε → 0. If they converge and the small bodies have distinct limits, then these limits form a regular n-gon around the heavy body.

**Source of the problem:** A. Albouy, H. E. Cabral, A. A. Santos, "Some problems on the classical n-body problem", Celestial Mech. Dynam. Astronom. 113 (2012) 369–375 ([arXiv:1305.3191](https://arxiv.org/abs/1305.3191)), Problem 14, the part on N ≥ 9. It is also Conjecture 6 of J. M. Cors, J. Llibre and M. Ollé (2004), and is often credited to G. R. Hall.

## What was already known, and by whom

- **G. R. Hall** (unpublished, 1987 or 1988): very large n. We have not seen this preprint and rely on later accounts.
- **J. Casasayas, J. Llibre, A. Nunes** (1994): n > e^73.
- **X. Huangfu, Z. Meng** ([arXiv:2610.31036](https://arxiv.org/abs/2610.31036)): every solution is symmetric for n = 5 to 8. We use their derivation of the equations and one lemma about the force, and include both proofs.
- **E. Efe** ([Zenodo, 28 October 2026](https://doi.org/10.5281/zenodo.23728572)): claims n = 9 to 13 and n ≥ 873.
- **K. Boruszewski** ([Zenodo, 4 December 2026](https://doi.org/10.5281/zenodo.24808033)): claims every n ≥ 9, and a classification for n ≤ 8.
- **X. Yang** ([GitHub, 8 December 2026](https://github.com/HandsomeSteven666/coorbital-polygon-uniqueness); [Zenodo, 22 December 2026](https://doi.org/10.5281/zenodo.25525455)): claims every n ≥ 9. According to its description, computer covers treat n = 9 to 16, and Fourier moment inequalities, gap bounds and Hessian estimates treat n ≥ 17. It says that 5,518 pieces of the cover for n = 16 were not independently replayed.

We have not checked whether the last three proofs are right, and ours does not depend on them. We learned of Yang's work only after this page was public, and have read only its descriptions, so we have not compared the methods in detail. The other two split the equations as we do, and both contain one of the two identities that we use for n ≥ 120. The paper lists what else is shared. We had read Efe's preprint while working. We learned of Boruszewski's preprint after our proof was complete.

**What this adds, as far as we found:** the theorem is not new. The estimate that finishes n ≥ 120 in one step and the argument for n = 9 to 119 are different from those in the preprints of Efe and Boruszewski. We have not made this comparison with Yang's manuscript.

## Why it works

**For n ≥ 120.** The equations have two parts. One comes from the pull between the light bodies, and on its own it can cancel only for equal spacing. The other comes from the motion of the heavy body, and depends only on how far the pattern is out of balance around the circle. If the pattern is balanced, only the first part is left, and the spacing must be equal. If it is not balanced, two exact identities and one estimate give two bounds for the same quantity: it is more than 1.40 n and less than 1.37 n. That is impossible.

**For n = 9 to 119.** Require every arc that spans k gaps to have at least a certain length, for each k. Start with all these lengths at zero, where every pattern passes, and change them gradually to the values for equal spacing. An uneven pattern has to fail at some point. At the moment when one arc first has exactly the least allowed length, the forces at its two ends differ by a definite positive amount, so the pattern is not in equilibrium. A program checks, with whole-number arithmetic, that this amount stays positive all the way.

The full proof is in [paper/paper.pdf](paper/paper.pdf) (13 pages, [source](paper/paper.tex)).

## Check it yourself

You need Python 3 and GNU C++ (for 128-bit integers and the overflow check). Run in this folder.

```sh
nice check/run.sh        # about 10 seconds; the last line should start with "PASS n=119"
```

The certificate is stored compressed as `check/paths.txt.gz`; `run.sh` unpacks it, and the other scripts need the unpacked file. This runs the two programs that the proof needs: [constants.py](check/constants.py) (exact fractions, for n ≥ 120) and [verify.cpp](check/verify.cpp) (integers only, for n = 9 to 119). The second reads the certificate [paths.txt](check/paths.txt.gz) (6.5 MB), which says how the least lengths change for each n.

The other programs are optional. Those marked with a star need NumPy (we used 1.26).

```sh
nice python3 -B check/independent_check.py    # * second program for the constants and the whole certificate, floating point
cd check
nice python3 -B nonagon_check.py              # second exact check for n = 9
nice python3 -B radial_example.py             # exact, an example from the paper
nice python3 -B random_tests.py               # * tests on random patterns
nice python3 -B make_paths.py > new.txt       # * makes a new certificate, with comparison.py
nice ./run.sh new.txt                         # and checks it
```

All of these were rerun from this folder on 22 December 2026 and passed: 393,058 combinations checked, smallest margin about 0.0055 in both programs. The new certificate was identical to `paths.txt`. With another NumPy version its last digits can differ, but it should still pass.

## Prior-work search, 22 December 2026

The audit found three of the recent preprints above, by Boruszewski, Efe, and Huangfu and Meng. It missed Yang's repository, which a later check on the same day found. **Gaps:** OpenAlex answered one early search, which found Efe's preprint, and refused every later request, so the search of citing papers is incomplete, and there may be other work that we did not find. We make no priority claim. If you know of any, please open an issue.

## What is still open

- A proof for n = 9 to 119 that a person can check without a computer.
- Small positive masses. The theorem is about the limit only, and only for bodies that stay apart in the limit. For positive masses there are always other patterns, for example with all bodies on a line.
- Unequal light masses.
- A Lean proof.

## Use of AI

The proof, the programs and the text were written by AI systems (Anthropic's Claude models and OpenAI's GPT-6.3 Astra) under the direction of Finnegan Norris. Please cite Boruszewski, Yang and Efe, whose claims came first, and Albouy, Cabral and Santos, and Cors, Llibre and Ollé, for the problem.

The paper is licensed under CC BY 4.0. The programs and data are under this repository's Apache 2.0 licence.
