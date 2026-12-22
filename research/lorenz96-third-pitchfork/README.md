# The third Lorenz–96 equilibrium doubling

> **Checking status (22 December 2026):** paper proof with exact arithmetic checks; Lean covers part of the calculation. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no error in the main results and asked for corrections to the credit and the wording, all applied. Re-checked on 22 December on our other machine, by a fresh session of the same AI model family as that referee, which recomputed both coefficients and the list of zero-eigenvalue events with its own exact arithmetic and found no error. **No human expert has reviewed it.**

**Verdict — proved locally in dimension eight.** Van Kekem and Sterk located this step numerically at −6.6, and Pelzer and Sterk list −6.6000000. We prove that the value is exactly **−33/5** and that the event is a nondegenerate pitchfork. The number is not new. The proof is, as far as our search shows. Decreasing the forcing through this value creates two least-period-eight equilibria near each of the four parents. All eight new equilibria belong to one cyclic shift orbit.

## The precise question

Van Kekem and Sterk state [Conjecture 14, pp. 26–27](https://arxiv.org/pdf/1712.05730#page=26) as follows.

> The number of subsequent pitchfork bifurcations in the Lorenz-96 model of dimension $`n=2^q p`$, where $`q\in\mathbb N\cup\{0\}`$ and $`p`$ odd, is exactly equal to $`q`$.

The part settled here is the **third local step for $`q=3,p=1`$** in their [Table 3](https://arxiv.org/pdf/1712.05730#page=24). The model is $`\dot u_i=u_{i-1}(u_{i+1}-u_{i-2})-u_i+F`$ with indices modulo eight. Period refers to the repeating pattern of coordinates. The period-four equilibria born at −3 continue for all $`F<-3`$. The only zero eigenvalue event on them in that range is at $`F_*=-33/5`$, with spacing $`18/5`$ and ratio $`25/36`$. At $`F_*`$ each parent has one simple zero eigenvalue and no other eigenvalue on the imaginary axis. Near the parent and for $`F`$ close to $`F_*`$, the parent persists, with exactly two additional equilibria for $`F<F_*`$ and none for $`F\ge F_*`$. This is a local count. Numerically, dimension eight has 32 other real equilibria of least period eight on both sides of $`-33/5`$, far from the parents.

**Direction and stability.** The published branch side is correct. In the conventional dynamical classification by the critical eigenvalue, this pitchfork is **subcritical**. Put $`\mu=F-F_*`$. With the amplitude normalization of the proof the reduced equation begins with
```math
0=s\left(\frac{13945}{34874}\mu+\frac{380903}{1285356}s^2
+O((|\mu|+s^2)^2)\right).
```
The parent attracts in the critical direction on the more-negative side, where the daughters repel in that direction. All are already unstable in other directions. The [2019 schematic](https://arxiv.org/pdf/1712.05730#page=25) and the [2020 discussion](https://doi.org/10.3390/mca25040078) call the whole cascade supercritical. That fits if the word means only that new branches appear as the forcing decreases past the threshold. It does not fit the third step if the word refers to the critical eigenvalue, as it does for their first two steps. This is a point about terminology. Their reported location, branch side, number of equilibria and instability are all confirmed here.

## Basis for confidence

**High confidence in a complete paper proof with exact independent arithmetic checks.** Opposite-coordinate means and differences parametrize the parents. The two symmetry blocks give factored determinants on the entire branch. Left and right nullvectors and two linear solves give the mixed and cubic coefficients. The analytic implicit function theorem proves local completeness. A Schur complement verifies that the reduced signs describe the small eigenvalue. No floating-point computation, continuation software or unverified elimination is needed.

The proof, independent verifier, rational certificate and mutation test accompany this report. A partial Lean 4 formalization covers real branch construction, the explicit characteristic polynomial calculations, isolation of the zero on the parametrized family, the imaginary-root test and real coefficient identities. The full dynamical theorem has a paper proof. The translation from the vector field to the displayed blocks and the implicit-function arguments have not been formalized end to end. A separate AI referee pass checked the proof, recomputed the coefficients with independent code and recompiled the Lean files. No human expert has reviewed it.

## Reproduction

From this folder, use Python 3.10 or later with only the standard library.

```sh
python3 check.py
python3 mutate.py
```

The first command checks the certificate by sparse rational polynomial reduction and direct differentiation of the eight equations. The second checks the original, rejects a separate corruption of every scalar entry and checks the original again. The optional command `python3 derive.py` reproduces the exploratory interpolation and adjugate calculation. Neither verifier command runs it.

For the formal checks, run `bash run.sh` from the Lean source directory with FC set to the formal-conjectures checkout containing Lean 4.33.1 and built Mathlib. Both files should compile. The integer certificate uses no axioms. The real theorems report only propext, Classical.choice and Quot.sound. The accompanying faithfulness note gives the definitions and scope.

## Scope and attribution

The [original article](https://doi.org/10.1142/S0218127419500081) treats the first two steps analytically. The decimal location, direction, doubling and instability were already reported by van Kekem and Sterk and [Pelzer and Sterk](https://doi.org/10.3390/mca25040078). The [prior-work page](PRIOR_WORK.md) says what was known and where we looked. We found no earlier exact proof of this local step. Coverage is incomplete.

Repetition gives the same theorem in the invariant eight-periodic subspace of each dimension divisible by eight. The transverse spectrum there, global bifurcation counts, the nature of the two imaginary-axis crossings below −3 (near −3.785 and −3.853; an exact Sturm count in the second check shows there are no others, but we did not examine whether they are nondegenerate Hopf bifurcations) and the general conjecture remain outside the result.
