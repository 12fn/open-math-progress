# Does a stable rest state rule out lasting oscillations in a phosphorylation model?

> **Checking status (22 December 2026): AI-generated, no human review.** The parts have been checked to different degrees. **Theorems A and B** were written by an AI agent (OpenAI GPT-6.3 Astra, via Codex) and read by one AI referee from another vendor (Anthropic Claude), who redid the calculations, found no mathematical error and asked for small additions, all applied since. **The explicit orbits** were first proved by that referee and then proved again by a second Claude session with a different method and separate code. The oscillations that attract nearby trajectories are proved by the second session's program alone. **Re-checked on our other machine by a separate AI session** (also Claude): it read that program line by line, tested it with deliberate errors, reran all seven proofs and reproduced the orbits of the main example with separate non-rigorous high-precision code. **Theorem D** (large kinase totals) is the referee's argument, reworked by the second session. **Lean checks only the steady-state part of Theorem B.** Nobody has re-read the final text.

**No.** Conradi, Mincheva and Shiu asked in 2019 whether, in their nine-species model, a locally stable steady state always attracts every trajectory. We give explicit rates, all within a factor of two of the ones in their paper, for which it does not. The steady state is stable, and with the same total amounts of all substances there is also a self-sustaining oscillation that attracts nearby trajectories. Where the system ends up depends on where it starts. We also prove the first part of their Conjecture 6.2 and part of the second. **On Conjecture 6.2 we were not first:** a [public repository](https://github.com/ArtificialZeng/AI-Biology-Lab/tree/main/projects/mixed-phosphorylation) had both kinds of result two months earlier, at other totals (see [Credit](#credit)).

**Links:** [Theorems A and B with proofs](proof.md) · [explicit orbits and Theorem D](orbits.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [scope of the Lean proof](lean/faithfulness.md) · [referee report](audit-opus/AUDIT.md)

*This concerns a simplified mathematical model. It is not a statement about real cells.*

## In plain words

Cells switch many proteins on and off by attaching phosphate groups (*phosphorylation*) and removing them again. An enzyme called a *kinase* attaches them, and a *phosphatase* removes them. The model here has a protein with two places for a phosphate. The kinase fills both in one visit. The phosphatase removes one per visit. This is why the network is called a *mixed-mechanism* network.

The model tracks nine concentrations. Three totals never change: all kinase, all phosphatase and all substrate protein. For given totals there is exactly one steady state, in which nothing changes any more.

Suppose this steady state is *locally stable*: after a small disturbance the system returns to it. Does it return after a large one too? The authors' simulations suggested that it does, and they asked whether this is always true.

It is not. A small push dies out, and a larger one can start an oscillation that never stops.

## The clearest example

Reaction rates, in the order of the paper:

| | $`k_1`$ | $`k_2`$ | $`k_3`$ | $`k_4`$ | $`k_5`$ | $`k_6`$ | $`k_7`$ | $`k_8`$ | $`k_9`$ | $`k_{10}`$ |
|---|---|---|---|---|---|---|---|---|---|---|
| paper, Table 1 | 1 | 1 | 1 | 1 | 100 | 1 | 0.9 | 3 | 1 | 100 |
| here | 1 | 1 | 0.9 | 0.6 | 180 | 0.6 | 1.5 | 2 | 0.6 | 180 |

The totals are $`121/15`$ (kinase), $`611/375`$ (phosphatase) and $`61821/700`$ (substrate), about 8.07, 1.63 and 88.3. With these same totals the system has all of the following. Here $`x_5`$ is the concentration of the doubly phosphorylated protein.

| | $`x_5`$ | period | nearby trajectories |
|---|---|---|---|
| steady state | 7/6, about 1.17 | none | approach it |
| smaller oscillation | from 0.621 to 1.942 | 15.9586 | move away |
| larger oscillation | from 0.189 to 3.741 | 20.1595 | approach it |

**All three rows are proved.** The first uses exact fractions. The other two are computer-assisted proofs with rigorous error bounds. The smaller oscillation was proved by two separate programs, and it alone answers the question: a trajectory on it never reaches the steady state. That the smaller one repels and the larger one exists and attracts rests on one rigorous program, which a third AI session has read line by line and rerun.

**What a simulation shows** (illustration only). Start at the steady state and move an amount $`d`$ of substrate from the form $`x_8`$ to the form $`x_1`$. With $`d=2`$ the system returns to rest. With $`d=5`$ it settles on the larger oscillation.

## Exact statements

The source is Carsten Conradi, Maya Mincheva and Anne Shiu, [*Emergence of oscillations in a mixed-mechanism phosphorylation system*](https://doi.org/10.1007/s11538-019-00580-6), *Bulletin of Mathematical Biology* 81 (2019), 1829–1852, [arXiv:1809.02886](https://arxiv.org/abs/1809.02886). The equations are (2) there. Page numbers refer to arXiv version 2. $`\mathcal P`$ is the set of nonnegative states with given totals. Stability is always meant within $`\mathcal P`$.

### Local and global stability

The last question of §6 ([p. 20](https://arxiv.org/pdf/1809.02886#page=20)) reads

> "Consider the mixed-mechanism network, and any choice of rate constants and total amounts. If the unique steady state x* in P is locally stable, does it always follow that x* is globally stable?"

**How we read it.** The paper does not define "globally stable" formally. We read it as convergence to $`x^*`$ of every trajectory that starts in the positive part of $`\mathcal P`$. Any weaker reading that still excludes a second periodic orbit in $`\mathcal P`$ is refuted as well. The paper adds that the answer is yes in the Michaelis–Menten limit. That is a smaller, simplified system, so there is no contradiction.

**Answer.** No. There are rate constants and total amounts for which the unique steady state $`x^*`$ in $`\mathcal P`$ is locally exponentially stable within $`\mathcal P`$ but not globally stable: the positive part of $`\mathcal P`$ also contains a nonconstant periodic orbit. In Example 1 the steady state and both orbits are hyperbolic within $`\mathcal P`$, so the same holds for all rates and totals close enough to these. We do not determine for which rates and totals local stability implies global stability.

**Theorem A.** There is a one-parameter family of rates and totals, given explicitly in [proof.md](proof.md), with a critical value $`u_*`$ between $`0.07273570772295`$ and $`0.07273570772296`$. The steady state is stable for every $`u>u_*`$ and unstable for every $`u<u_*`$. For all $`u>u_*`$ close enough to $`u_*`$, an unstable periodic orbit lies in the positive part of the same class.

This is a *subcritical Hopf bifurcation*: the oscillation is born on the side where the steady state is still stable. The theorem does not say how close is close enough. The next one gives definite points.

**Theorem C.** The example above has the properties in the table. A stable steady state, an unstable oscillation and an attracting one also exist together in two more cases: at the paper's own Table 1 rates, with totals $`(700,\ 1009274599/4500000,\ 164592310/91533)`$, and at the member $`u=37/500`$ of the family in Theorem A. Periods, ranges and proofs are in [orbits.md](orbits.md).

At the Table 1 rates the effect is thin. In the referee's numerical scan it occurs only at large totals and in a very narrow range (about 0.01% in one concentration). Simulations at moderate totals would not show it.

### Large kinase totals

Conjecture 6.2, part 1 ([p. 19](https://arxiv.org/pdf/1809.02886#page=19)) reads

> "Consider the mixed-mechanism network with rate constants as in Table 1. Then there exist values of Ptot and Stot such that for Ktot arbitrarily large, the unique steady state in P is unstable."

**Theorem B. This is true** (first shown in [ArtificialZeng's repository](https://github.com/ArtificialZeng/AI-Biology-Lab/tree/main/projects/mixed-phosphorylation), at other totals). With the Table 1 rates, $`P_{\rm tot}=2063/450`$ and $`S_{\rm tot}=6029/225`$, the steady state is unstable for every $`K_{\rm tot}\ge11.7`$. It changes from stable to unstable exactly once, at $`K_{\rm tot}=11.69663268941954\ldots`$

Part 2 of the conjecture says that for such totals and large $`K_{\rm tot}`$ there is a periodic orbit whose $`x_5`$ curve does not depend on $`K_{\rm tot}`$.

**Theorem D (partial answer to part 2).** At the totals of Theorem B there is an attracting periodic orbit for every sufficiently large $`K_{\rm tot}`$. After a suitable shift in time, its $`x_5`$ curve converges, uniformly over one period, to a fixed curve of period $`4.858439\ldots`$, with error of order $`1/K_{\rm tot}`$. But two different large values of $`K_{\rm tot}`$ never give exactly the same curve in this family.

So the oscillation exists and becomes independent of the kinase total in the limit, but not exactly. We do not exclude some other orbit that is exactly independent.

## What is new, what is partial, what is open

| Question in the paper | Answer here |
|---|---|
| Does local stability imply global stability? (p. 20) | No, with explicit examples |
| Conjecture 6.2, part 1 (p. 19) | True. Not new: shown earlier by ArtificialZeng at other totals. Ours adds a second choice of totals, the exact threshold there (about 11.7), and Lean |
| Conjecture 6.2, part 2 (pp. 19–20) | Partial: true in the limit for one choice of totals, and not exactly true for the family of orbits we found. ArtificialZeng had a similar result earlier at other totals |
| Conjecture 6.1: an unstable steady state forces a stable oscillation (p. 18) | Open. We found no counterexample |

For the global-stability question we found no earlier public answer. See the next section.

## Credit

* **The question, the model and its basic theory** are from Conradi, Mincheva and Shiu. The network and its first oscillations are from [Suwanmajo and Krishnan](https://doi.org/10.1098/rsif.2014.1405) (2015).
* **Conjecture 6.2 was treated first in the public repository [AI-Biology-Lab](https://github.com/ArtificialZeng/AI-Biology-Lab/tree/main/projects/mixed-phosphorylation) by Shawn Zeng (Zijian Zeng), GitHub user ArtificialZeng** (dated 25 and 26 October 2026, AI-assisted). At the Table 1 rates and totals $`P=8`$, $`S=40`$ it gives a proof of part 1 for every $`K\ge 4660166/209569`$ (about 22.2). It also gives a computer-assisted proof that an attracting periodic orbit exists for every sufficiently large $`K`$, with a period that still depends on $`K`$. We found it only on 23 December 2026, after this page was public. We have read its statements and not checked its proofs. Our Theorems B and D were obtained separately and use other totals.
* **Kim-Joao Grasse, partly with Carsten Conradi, has presented work on how these oscillations respond to changes in the total kinase** (Berlin 2023, Göttingen 2025, and a related abstract in Sofia 2025). This overlaps with Theorems B and D. We found no public theorem, only titles and an abstract, so we cannot say how far that work goes. The links are in [PRIOR_WORK.md](PRIOR_WORK.md).
* [Joshi and Nguyen](https://arxiv.org/abs/2611.02523) (2026) prove uniqueness of the steady state and persistence for this network. [Rao](https://doi.org/10.1016/j.mbs.2018.05.001) and [Tung](https://arxiv.org/abs/1712.03594) treat the Michaelis–Menten reduction.
* Subcritical Hopf bifurcations were already certified in other phosphorylation networks, by [Park](https://doi.org/10.5281/zenodo.25010689) and [Mislan](https://doi.org/10.5281/zenodo.23438810).

**The search was incomplete.** One index lists 36 works that cite the source, and we could not get the full list. We do not claim to be first.

## What Lean proves and what it does not

Lean 4 with Mathlib checks this for the numbers of Theorem B: for every kinase total above some bound there is a positive steady state, it is the only nonnegative one, and the linearised system has a growing mode. It does not check the value 11.7, the step from the linearised to the full system, or anything about Theorems A, C and D. See [lean/faithfulness.md](lean/faithfulness.md).

## Limits

* We do not describe how common such examples are, or the full set of starting points that lead to the oscillation.
* Theorem D covers one choice of totals and gives no explicit bound for "sufficiently large".
* The orbit proofs rely on compiled programs and computer arithmetic, not on a formal proof system.
* We compared with the arXiv version of the paper, not with the journal version or its supplementary files.

## Running the checks

From this folder, run `bash verify.sh`. It takes about a minute and a half. It needs Python 3.10 or newer, and more for some steps: sympy for the exact stability tests, a recent GCC (`g++`) with 128-bit arithmetic for the orbits, numpy and scipy for the simulation. A step whose tools are missing is reported as skipped. `PYTHON=/path/to/python bash verify.sh` uses another Python.

The `lean` executable must be on the path for the Lean step, for example `PATH=$HOME/.elan/bin:$PATH bash verify.sh`. It also needs a checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) with a built Mathlib. Its place is read from the variable `FC`, and the default is `~/lean/formal-conjectures`. We used Lean 4.33.1.

| Command | What it checks |
|---|---|
| `python3 checks/check.py` | Theorems A and B in exact and interval arithmetic: the Hopf crossing, its direction, and the limiting polynomial. |
| `python3 checks/mutate.py` | That eleven damaged certificates are rejected. |
| `python3 checks/steady_states.py` | All steady states: positive, right totals, stable. The thresholds of Theorems A and B, by Sturm counts. |
| `checks/orbit.cpp` with a file from `checks/orbits/` | One orbit of Theorem C, with period, ranges, positivity and multipliers. |
| `python3 checks/simulate.py` | Nothing rigorous. It repeats the simulations quoted here. |
| `bash lean/check.sh` | Compiles the Lean files and compares the axioms used. |
| `bash verify.sh` | All of the above, with the three short orbit proofs. |
| `bash verify.sh --long` | Also the four long orbit proofs, about 25 minutes. |

The programs in `audit-opus/` are the referee's. They are not part of `verify.sh`. They need numpy, scipy, sympy and mpmath, and must be run from that folder. Files starting with `a`, `b` and `c` are exact or interval checks, `p` are the referee's orbit proofs, and `n` and `u` are numerical experiments. `kin.py` and `cyc.py` are helpers. `p3_roundrates.py` proves the smaller oscillation of the example and reports "NOT PROVED" for the larger one. Comments that mention `EXTENSION.md` refer to the referee's notes, whose proved results are now in [orbits.md](orbits.md).
