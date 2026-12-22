# Eight vortices on a sphere can settle into two different stable patterns

> **Checking status (22 December 2026):** computer-assisted proof. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no mathematical error, asked for corrections to wording and credit (all applied), and wrote a second rigorous check of most of the interval. A second AI referee (also Anthropic Claude) then repeated the whole computation on another machine with a third program that uses neither the certificate nor the first two programs. It confirmed both paths, the fold $`F`$, the pitchfork $`P`$, the join of the two paths, the single energy crossing and every printed number. Very close to $`F`$ and $`P`$, and in the step from energy to stability, the result still relies on the written proof, which both referees checked by hand. **No human expert has reviewed it.** Nothing is in Lean.

**Result.** Place eight equal point vortices, idealised storms, on a sphere. Some arrangements keep their shape for ever and only turn steadily about an axis. Such a pattern is stable if every small disturbance stays small. Constantineau, García-Azpeitia, García-Naranjo and Lessard proved a stretch of patterns with twofold symmetry stable (a half-turn leaves such a pattern unchanged), saw in numerical work that this stability is lost near vertical momentum $`\mu=3.12`$, and conjectured that an asymmetric pattern gains stability around there. We prove that a stable asymmetric pattern does exist near those values, and that the two do not simply swap roles at one point. For every momentum $`\mu`$ in an interval from about 3.0514 to 3.1252, a stable twofold pattern and a stable asymmetric pattern exist at the same time. Inside the interval, at $`\mu_\star\approx3.07355`$, the one with the lower energy changes: the twofold pattern below, the asymmetric pattern above.

**Links:** [proof](proof.md) · [prior work and credit](PRIOR_WORK.md) · [unproved patterns](CONJECTURES.md) · [checker](check.py) · [certificate](cert.json) · [referee report](audit-opus/AUDIT.md)

![Top views of the two stable patterns at momentum 3.12](patterns.svg)

## In plain words

**Point vortices.** Think of a storm as a single spinning point on a planet covered by a thin layer of fluid. Each vortex carries every other one around it, faster when they are closer together. Here all eight have the same strength and spin the same way. This is the classical idealised model. The sphere itself does not rotate in it, there is no friction and no weather, so it does not predict real storms.

**Patterns that only turn.** In a *relative equilibrium* (RE) all vortices circle the vertical axis at one common angular velocity $`\omega`$, and the shape never changes. Two quantities stay constant in any motion. The *momentum* $`\mu`$ is the sum of the heights of the eight vortices on a sphere of radius 1, so a larger $`\mu`$ means that the vortices sit closer to the north pole. The *energy* $`H`$ is low when the vortices are far apart from each other.

**Stable.** If every vortex is moved a little, in any direction, the later motion stays close to the turning pattern for ever. It may drift ahead or fall behind along the turn. The disturbance may break every symmetry and may change the momentum. The patterns are stable because each is a strict local minimum of energy among arrangements with the same momentum, apart from turning.

**What was conjectured.** In [§6.2, p. 45](https://arxiv.org/pdf/2309.04320#page=45) of the manuscript of their [paper](https://doi.org/10.1007/s00220-024-05220-2), the authors write about the twofold pattern:

> This branch loses stability at around ω = 1.94 and µ = 3.12 and we conjecture that an asymmetric RE gains stability around these values since we do not observe a bifurcation in the corresponding map F (3.15) with m = 2 and no other apparent symmetries are visible.

The paper does not assert that two stable patterns coexist. "Asymmetric" there and here means that no rotation except the full turn leaves the pattern unchanged. Our asymmetric pattern still has a mirror plane.

**What we find.** The result supports the conjecture and refines it. A stable asymmetric relative equilibrium does exist near these values, and it lies on a path that splits off from the twofold path certified here exactly where that path loses stability. But the asymmetric path is unstable at the split. It first runs back to lower momentum, turns at a fold at $`\mu\approx3.0514`$, $`\omega\approx1.8786`$, and gains stability there. So the two stable patterns overlap instead of exchanging stability at one point. Two copies of the same system with the same momentum can keep turning in different shapes and at different speeds.

![Momentum against imbalance for the twofold and asymmetric paths](diagram.svg)

The vertical axis of the diagram measures how far a pattern is from twofold symmetry. It uses half the difference between the distances from the origin, in stereographic projection from the south pole, of the two vortices lying in the mirror plane.

## Exact statements

The vortices are unit vectors $`v_1,\dots,v_8`$, and

```math
H=-\tfrac12\sum_{i<j}\log(1-v_i\cdot v_j),\qquad \sum_i v_i=(0,0,\mu),\qquad
\dot v_j=\sum_{i\ne j}\frac{v_i\times v_j}{\|v_i-v_j\|^2}.
```

Patterns are counted up to rotation and relabelling. Stability is orbital (Lyapunov) stability: closeness is measured up to rotation about the vertical axis, and all small perturbations are allowed.

**Theorem.** There is a path $`S`$ of patterns with twofold symmetry for $`3.04\le\mu\le3.15`$, and a path $`A`$ of asymmetric patterns with a mirror plane, which starts at $`S`$ at momentum $`P`$, goes down to a fold at momentum $`F`$ and returns up to a momentum between 3.13318 and 3.13319. For **every** $`F<\mu<P`$ these paths contain a stable twofold pattern, a stable asymmetric pattern, and an unstable asymmetric one.

| Path | Momentum range | Stability |
|---|---|---|
| $`S`$, twofold | 3.04 up to $`P`$ | stable |
| $`S`$, twofold | $`P`$ up to 3.15 | unstable, $`P`$ included |
| $`A`$, first arm | from $`P`$ down to $`F`$ | unstable, $`F`$ included |
| $`A`$, returning arm | from $`F`$ up to 3.1331… | stable |

The certified numbers are these. Every enclosure is an open interval with exact decimal ends.

| Event | Momentum $`\mu`$ | Angular velocity $`\omega`$ |
|---|---|---|
| Fold $`F`$ of the asymmetric path | (3.05135154, 3.05135155) | (1.87855144, 1.87855145) |
| Twofold path loses stability at $`P`$ (subcritical pitchfork) | (3.12520429, 3.12520430) | (1.93997232, 1.93997233) |
| Smallest speed on the asymmetric path, on its stable arm | (3.05192197, 3.05192198) | (1.87814811, 1.87814812) |
| Equal energies, $`\mu_\star`$ | (3.0735530, 3.0735535) | two different speeds |

| At the same time | Stable twofold | Stable asymmetric |
|---|---|---|
| $`\omega`$ at $`\mu=3.06`$ | (1.89633085, 1.89633086) | (1.88154132, 1.88154133) |
| $`\omega`$ at $`\mu=3.12`$ | (1.93646712, 1.93646713) | (1.91901170, 1.91901171) |
| $`\mu`$ at common speed $`\omega=1.9`$ | (3.065, 3.066) | (3.0906, 3.0909) |

**Energy.** Within $`F<\mu<P`$ the two stable energies are equal exactly once, at $`\mu_\star`$. The twofold energy is lower below this value and the asymmetric energy is lower above it. So for $`\mu_\star<\mu<P`$ the twofold pattern is stable although it does not have the lowest energy.

## What is not proved

* **Global optimality.** We compare only the two patterns with each other. We do not prove that the lower one has the lowest energy of all arrangements with that momentum. The numerical evidence is in [CONJECTURES.md](CONJECTURES.md).
* **The link to the authors' branch.** The proof fixes its own twofold path by enclosures. We do not claim or prove that it is the branch the authors certified, although the numbers fit.
* **Completeness.** We do not list all relative equilibria of eight vortices, and there may be more stable ones.
* **Beyond the stated ranges.** Nothing is claimed for the twofold path below 3.04 or above 3.15, or for the asymmetric path beyond 3.1332.

## What was checked, and how

This is a computer-assisted proof with an integer checker that shares no code with the search and treats its output as untrusted. The [written proof](proof.md) derives the equations, the behaviour at the fold and the pitchfork, and the step from energy to stability and instability. The [checker](check.py) then verifies 200 overlapping pieces of the two paths in exact integer arithmetic with rounding errors bounded. It uses only the Python standard library. The [certificate](cert.json) contains approximate polynomials for the paths, found by ordinary numerical computation.

The first AI referee read the proof and the checker line by line and wrote a second program with a different formulation and different arithmetic (Arb balls). It does not use the certificate, and it imposes no symmetry when testing stability.

| Part | `check.py` | Referee's rigorous program | Written proof only |
|---|---|---|---|
| Both stable patterns exist for $`3.051352\le\mu\le3.125`$ | yes | yes | |
| Coexistence in the rest of $`F<\mu<P`$ | yes | no | |
| Fold $`F`$ | yes | derivative signs at two points | that stability changes exactly there |
| Pitchfork $`P`$, join of the two paths | yes | change of stability of $`S`$ only | type of the bifurcation, from checked signs |
| Unstable asymmetric arm | yes | 3.051353 to 3.12437 | |
| Twofold path past $`P`$ | yes | 3.1254 to 3.15 | |
| Asymmetric path above 3.12836 | yes | no | |
| Smallest speed, and the pair at $`\omega=1.9`$ | yes | no (the smallest speed was recomputed numerically) | |
| Energy order | yes | signs at 3.0735530 and 3.0735535 | only one crossing, from checked slopes |
| Local minimum implies stable, unstable otherwise | | | yes, both |

The table describes the first referee's program. The second referee's program covers every row of it except the last, and it leaves to the written proof the sign of one direction for momentum within about $`10^{-7}`$ of $`F`$ and, on the asymmetric path, within about $`10^{-4}`$ of $`P`$.

There is no Lean formalization. Trust rests on the written mathematics, the checkers and the arithmetic of Python and Arb.

## Two notes for readers of the paper

* **Speed 1.9.** The paper's text pairs ω = 1.9 with µ = 3.05. The enclosure here gives $`3.065<\mu<3.066`$ at that speed. The paper's values are approximate and nothing here depends on the difference.
* **A factor of two.** Angular velocities here follow the explicit velocity sum in equation (2.8) of the paper. With the standard area form on each sphere, that sum is generated by −½ times the sum over unordered pairs of $`\log(1-v_i\cdot v_j)`$. The Hamiltonian as displayed in (2.7) of arXiv version 2 lacks this factor ½, so read literally it would double all speeds. The paper's formula (3.9) includes the factor and agrees with (2.8), so this looks like a typographical slip that does not affect the paper's results.

## Credit

The question and the model come from [Constantineau, García-Azpeitia, García-Naranjo and Lessard](https://doi.org/10.1007/s00220-024-05220-2), and part of this picture is theirs:

* a rigorous stability proof for a twofold branch on $`1.62\le\omega\le1.9`$. If that branch is the twofold path certified here, as the numbers suggest, their stable segment already reaches a little way into the coexistence interval;
* the numerical observation that the branch loses stability near $`(\mu,\omega)=(3.12,1.94)`$;
* the conjecture that an asymmetric pattern gains stability nearby;
* public code whose [first N8.m file](https://github.com/BaronNashville/vortices_code/blob/ac534ff2e53684f8141d7acf8f3958d5d9c99398/Continuation%20Parameters/N8.m#L35-L69) contains disabled blocks for switching from the twofold to the asymmetric branch.

We found no earlier proof, computation or claim of two stable symmetry types at the same momentum, of the full coexistence interval, or of the energy crossing. The search was limited. Two records that cite the paper, and the journal's typeset text of §6.2, could not be read. We do not claim to be first. See [PRIOR_WORK.md](PRIOR_WORK.md).

[Tobias Dirksen's 2012 master's thesis](https://ross.aoe.vt.edu/papers/dirksen-2012-thesis.pdf) (chapter 6 and appendix D.7) lists 43 numerically computed relative equilibria of eight identical vortices on the sphere, four of them with no symmetry, at the single angular velocity ω = 1/2 in the units used here. It leaves their stability open. The solutions studied here have ω between about 1.88 and 1.96.

## Check it yourself

In the folder containing these files, with Python 3.10 or newer:

| Command | What it does | Needs |
|---|---|---|
| `bash verify.sh` | runs the checker, then the mutation test | Python only |
| `python3 -I -S check.py cert.json` | the checker alone; must print `PASS` | Python only |
| `python3 -I -S mutation.py` | the checker must reject three altered polynomial coefficients, one near the pitchfork, one near the fold and one on the twofold path. This tests the existence step only | Python only |
| `bash verify.sh referee` | the two commands above, then all the referee's programs. This takes much longer | python-flint 0.9.0, NumPy, SciPy, mpmath |

Set `PYTHON` to use another interpreter, for example `PYTHON=/path/to/venv/bin/python bash verify.sh referee`. `verify.sh` stops if one of these programs fails. The numbers they print are to be compared with the `.log` files in [audit-opus](audit-opus). The displayed error radii can differ from run to run.

Not part of the proof:

* `generate.py` rebuilds `cert.json`. Run it with `explore.py` in an empty folder, with NumPy 2.5.5 and SciPy 1.18.1, as `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 generate.py`. Other library versions may give slightly different coefficients, which the same checker can test.
* `diagram.py` and `patterns.py` redraw the two pictures from the certificate.
* `survey.py` and `wider_search.py` are the numerical searches behind [CONJECTURES.md](CONJECTURES.md).
