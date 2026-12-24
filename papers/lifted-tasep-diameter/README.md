# How many steps can two states of the lifted TASEP be apart?

## In short

Some particles sit on a ring of sites, at most one on each site. **One particle is active.** In each step the active particle moves one site forward. If the next site is taken, it hands its activity to the particle there instead. At the end of each step the activity may also jump back to the particle behind. This does not count as an extra step. This is the **lifted TASEP**. TASEP stands for "totally asymmetric simple exclusion process".

**How many steps does it take to get from one state to another one, in the worst case?** This number is called the *diameter*.

**Answer for N ≥ 3 particles on L sites: N(L − N) + 2N − 3 steps. Up to rotations of the ring, there is exactly one worst case.** All particles stand in one packed group, the rear one is active, and they have to become the packed group just behind, with the second particle from the front active.

| N \ L | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|
| 3 | 6 | 9 | 12 | 15 | 18 | 21 | 24 |
| 4 | | 9 | 13 | 17 | 21 | 25 | 29 |
| 5 | | | 12 | 17 | 22 | 27 | 32 |

**What the model is for.** Physicists simulate liquids and other systems of many particles on computers by moving particles at random. In *event-chain Monte Carlo* one particle moves until it hits another one, and then this one moves on. The lifted TASEP is a simple one-dimensional model of this method. One wants to know how fast it forgets where it started. Half of the diameter is a lower bound for this time (the mixing time).

**What was known.** X. Zhang and W. Krauth found the formula by computer for 5 to 12 sites and 2 to 6 particles, and conjectured it for all sizes (published in 2024). They proved that the worst case above needs this many steps. Zixuan He settled the boundary cases on 1 December 2026. The printed conjecture includes one and two particles, and there it is **false**: for one particle the formula fails, for two particles it holds, but there are several worst cases. For one free site and at least three particles Zixuan He proved the conjecture, with a formula for every distance. The range in between, 3 ≤ N ≤ L − 2, was left open. **Here we prove the conjecture for all N ≥ 3, and so also in this range.**

![Left: four particles on seven sites go from the first packed group to the second one, with 3 passes, 12 advances and 2 passes. Right: one extra turn, where every particle takes the place of the next one](figure/paths.svg)

The active particle is red. The pale particles on the right are copies, because the ring is drawn unrolled.

**Status.** Draft, 7 pages. The proof is by hand and does not use a computer. It was found and written by AI sessions. The notes behind it were refereed by another AI session, and this text by a third one. **The whole theorem is also proved in Lean 4** ([lean/](lean/)), so a computer has checked every step of that proof. No human expert has checked the work. Details are [below](#status).

## An example that you can follow

**The worst case for three particles on five sites.** The particles are on the sites 1, 2, 3, and the one on 1 is active. They have to get to 3, 4, 5, and the one on 4 has to be active.

1. Only the particle on 3 can move, but the one on 1 is active. So the activity goes up: 1 → 2 → 3. That makes **2 steps**.
2. The front particle moves from 3 to 5. In the same step as its last move, the activity jumps back to the particle on 2. This one moves from 2 to 4, and the activity jumps back again. The last particle moves from 1 to 3. That makes **6 steps**.
3. Now the particle on 3 is active, but it should be the one on 4. One more step.

The sum is 2 + 6 + 1 = **9 = 3 · 2 + 2 · 3 − 3**. It cannot be done faster: the particles need 6 moves, the activity needs 2 steps before the first move is possible, and after the last move it is on the rear particle and needs 1 more step.

**A case where all particles must go around** (right picture). Four particles are on the sites 0, 1, 4, 5 of a ring with nine sites. The one on 1 is active. In the target state the same sites are taken, but the particle on 5 is active. The activity cannot jump over the gap. So every particle takes the place of the next one:

- 1 → 2, then the activity jumps back,
- 0 → 1, 5 → 0 (four moves around the ring), 4 → 5, each time with a jump back,
- 2 → 4, and one step to hand the activity on to the particle on 5.

This makes 1 + 6 + 3 = 10 steps. The formula for the worst case gives 25.

## The result

**Theorem.** Let 3 ≤ N < L. The largest distance between two states of the lifted TASEP with N particles on L sites is N(L − N) + 2N − 3. Up to rotations, only one ordered pair (A, B) has this distance:

- A: particles on 1, …, N, active on site 1.
- B: particles on L − N + 1, …, L, active on site L − 1.

This is Conjecture 1 of Zhang and Krauth for N ≥ 3. As printed it says N < L and so includes N = 1 and N = 2, where it is false (Zixuan He). For N = L − 1 the theorem is a result of Zixuan He. What is added here is 3 ≤ N ≤ L − 2. The conjecture reads, with d for the diameter:

> **Conjecture 1.** For N < L, the diameter of the lifted Tasep of N particles on L sites satisfies d = N(L − N) + 2N − 3. Furthermore, the configurations A and B uniquely realize, up to translations, the diameter, so that d = d(A, B).

## How the proof works

1. **Particles only move forward.** So the number of moves is known as soon as we know which particle ends where. There are two good choices. Either each particle goes to the nearest possible place, or each one goes one place further (*one extra turn*). The second choice costs L more moves.
2. **Count the hand-overs.** The activity goes down for free, in the same step as a move. It costs a step to go up. So we need paths in which it seldom goes up.
3. **Paths.** Go up to the front of a group, then come down while all particles move, then go up to the right particle. If a particle would be in the way, do this in pieces.
4. **Gaps.** Sometimes the activity cannot get to a particle in front, because there is a gap that stays open. Then one extra turn is cheap. The bookkeeping shows that such a gap saves at least N − 1 moves elsewhere.
5. **Compare.** One of the two choices is always shorter than the formula, except for (A, B). For three particles a few small cases are written out.

**What this says about the mixing time.** Half of the largest distance is a lower bound, although the way there and the way back have different lengths. The paper has a short proof, with a symmetry that turns the time around. But this bound follows already from the lower bound of Zhang and Krauth. The theorem adds only that this argument cannot give more. It gives no upper bound for the mixing time.

**What stays open.** (1) The proof gives a short path for each pair, not always a shortest one. For 3 ≤ N ≤ L − 2 we have no formula for all distances. (2) Zhang and Krauth also ask for other quantities, such as the conductance. The paths here say nothing about them.

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 7 pages. **Start here.** Section 1 has the statement, Section 2 the counting, Section 3 the paths, Section 4 the proof, Section 5 remarks and open points, Section 6 searches and status |
| [check/run.sh](check/run.sh) | Runs all tests and compares with the stored output [check/logs/check.log](check/logs/check.log) |
| [check/check.py](check/check.py) | The tests, with planted errors |
| [check/tasep.py](check/tasep.py) | The model, breadth-first search, and the paths of the proof |
| [lean/LiftedTasep.lean](lean/LiftedTasep.lean) | The proof in Lean 4 with Mathlib. [lean/README.md](lean/README.md) explains the statement |
| [figure/figure.py](figure/figure.py) | Draws the pictures |

## Check it yourself

```sh
sh check/run.sh        # less than a minute, should end with ALL CHECKS PASS
FC=/path/to/project sh lean/check.sh   # Lean 4.33.1 with a built Mathlib, should end with LEAN CHECK PASSED
cd paper && tectonic -X compile paper.tex
```

The first line needs Python 3.9 or later and no packages. The variable `PYTHON` selects the Python program. The script

- computes the diameter and all worst cases for L ≤ 11 with a breadth-first search that uses only the rules of the model;
- builds the path of the proof for each of about 255,000 pairs on small rings and for 40,000 random pairs with up to 16 particles and 32 sites. Each path is executed step by step. It has to end in the right state and to be shorter than the formula, or equal for (A, B);
- tests the time reversal for all pairs with L ≤ 7;
- plants wrong rules and wrong lemmas, which have to be noticed.

If something is wrong, the script stops with the line `CHECKS FAILED` and a non-zero exit code. **These are tests, not a proof.**

## Credit and prior work

- **The question, the formula, the pair (A, B), the lower bound, and an upper bound N(2L − N) + O(L):** X. Zhang and W. Krauth, *Diameters of symmetric and lifted simple exclusion models*, J. Stat. Phys. 191 (2024), 103, [doi:10.1007/s10955-024-03312-w](https://doi.org/10.1007/s10955-024-03312-w), [arXiv:2311.17346](https://arxiv.org/abs/2311.17346).
- **The cases N = 1 and N = 2, where the printed conjecture fails, and N = L − 1, with a formula for every distance and both parts of the conjecture for N ≥ 3:** Zixuan He, *Boundary distances and nonuniqueness in lifted TASEP*, [doi:10.5281/zenodo.24701785](https://doi.org/10.5281/zenodo.24701785), 1 December 2026. The abstract says: "The interior range 3 ≤ N ≤ L−2 remains undecided." We have read the abstract only.
- **The model, and an estimate of the diameter from computations:** F. H. L. Essler and W. Krauth, Phys. Rev. X 14 (2024), 041035, [arXiv:2306.13059](https://arxiv.org/abs/2306.13059). We searched the text for the diameter. It has a numerical plot.

**What the searches found.** On 24 December 2026 we searched DataCite, OpenCitations, the web, and public lists of recent proofs made with AI. We found no proof for 3 ≤ N ≤ L − 2 in these places. In zbMATH only the words "lifted TASEP" were searched, with nothing on this range. GitHub, Crossref and Google Scholar were not searched. If you know of earlier work, please open an issue.

## Status

- **The proof was found by one AI session.**
- **The notes were refereed by another AI session** (also a Claude model) on 24 December 2026. It found no gap. It asked for corrections in three places where the notes said less than they used, and for more credit to Zixuan He. All this is included. It also proposed the remarks on time reversal and the mixing time. It used its own programs: all pairs for L up to 9 to 12, depending on N, 4.2 million random pairs, and a breadth-first search for all 3 ≤ N < L ≤ 15.
- **When the paper was written,** every step was proved again, and the proof was made shorter. Section 6 of the paper says what changed.
- **This text was refereed by a third AI session** (also a Claude model) on 24 December 2026. It proved every step again and found no gap. It asked for corrections of the wording, which are included. Its own program executed the paths for all pairs with N = 3, L ≤ 14, with N = 4, L ≤ 12, and with N ≥ 5, L ≤ 11, and for 3.9 million random pairs with up to 60 particles.
- **In Lean:** the whole theorem for all 3 ≤ N < L, that is, the largest distance, the lower bound, and the uniqueness of the pair (A, B) up to translations. There is no `sorry`, and only the three standard axioms are used. A second AI session compiled the file and compared the definitions with the rules of the model. **Not in Lean:** the results of Zixuan He for N = 1, N = 2 and the distance formula for N = L − 1; the time reversal; the mixing time.
- No peer review, no human expert.

## Use of AI

The proof, the programs, the search for prior work and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Zhang and Krauth for the question and the lower bound, and Zixuan He for the boundary cases.

This work is at [github.com/12fn/open-math-progress](https://github.com/12fn/open-math-progress/tree/main/papers/lifted-tasep-diameter).

## Licence

Code, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
