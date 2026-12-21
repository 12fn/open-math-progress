# Exact optima for Werner–Wolf 22, 279p, 319 and 360

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee from a different vendor (Anthropic Claude) with its own code, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by an AI agent with its own code. Not checked by any human.

**Prior work and verification (21 December 2026).** The inequalities and their numerical quantum values (1.932, 2.556, 2.139, 2.326) are [Werner and Wolf's](https://arxiv.org/abs/quant-ph/0102024), and so is the reduction of the quantum maximum to the maximum of a trigonometric polynomial. For **279p**, [a later paper on nonlocality depth](https://arxiv.org/abs/2205.04250) reports a numerical strategy and a matching numerical upper bound (≈ 2.555772417). **New here are the exact algebraic values of all four maxima, with proofs.** An independent [Opus referee](audit-opus/AUDIT.md) rebuilt the coefficients and orbit data from the inequality numbers. It confirmed that the upper-bound argument holds in any dimension, matched the closed forms by a branch-and-bound over the whole 4-torus (floating point) and by an NPA level-1+AB SDP (to 10⁻⁹–10⁻¹²), and verified GHZ strategies attaining them to 40–50 digits. It also checked with SymPy that each minimal polynomial is irreducible and that the stated root is the largest. Unpublished.

**Verdict — DONE for item 6.** All four numerical entries round correctly. The upper bounds hold for any local dimension and even for commuting sites. Four-qubit GHZ strategies attain them. The argument covers the full optimization with independently chosen measurements at each site.

## Exact statement settled

[Werner and Wolf, Appendix 2, p. 10](https://arxiv.org/pdf/quant-ph/0102024#page=10) give the four rows, transcribed in the order inequality number, orbit size, quantum violation.

> 22 2048 1.932  
> 279p 512 2.556  
> 319 2048 2.139  
> 360 1024 2.326

[Note 28, p. 11](https://arxiv.org/pdf/quant-ph/0102024#page=11) ends with “we have no proof that these are the absolute maxima.” The paper reports numerical maxima. The exact-algebraic evaluation is the shortlist's question. Only 279 carries the p flag. The proof uses three-site symmetry, after relabeling for 319.

In each row the positive maximum $M$ is specified by $g(M^2)=0$ and the open interval of radius $5\cdot10^{-13}$ centered at the decimal below. There is exactly one such number in that interval. Each $g(X^2)$ is primitive and irreducible over the rationals.

| Row | Center | $g(T)$ |
|---|---|---|
| 22 | 1.932428587168 | $10125T^3-74133T^2+167528T-119072$ |
| 279p | 2.555772416985 | $3T^2-128$ |
| 319 | 2.138892862171 | $125T^4-1847T^3+28586T^2-156144T+238144$ |
| 360 | 2.325660809285 | $5T^3-38T^2+60T-4$ |

In particular $M_{279}=\sqrt[4]{128/3}$. The [proof](proof.md) gives an alternative exact form using a polynomial root $r$ in a small rational interval, and explicit algebraic local matrices and GHZ phases in §§1–3. For 319 the supporting cubic alone fails near the right endpoint. A second set of weights resolves that interval.

## Trust and scope

* **High confidence, with a kernel-checked extremum theorem and separate exact rational certificates.** [Bell.allFour](lean/Main.lean) proves existence of the real parameters and, for every such root in each box, both the operator norm bound for commuting self-adjoint contractions and attainment via the GHZ matrix-element formula. The Lean proof includes the bit tables, phase reduction, global real inequalities and qubit observables. It reports only propext, Classical.choice and Quot.sound.
* The [standalone checker](check.py) verifies the [certificates](certificates.json) from the row numbers, including orbit sizes, relabeling, cubics, root isolation, the rational dual identities, minimal polynomials, degree tests and rounding. The SDPs in [proof §4](proof.md) have rational dual bound zero on a scaled comparison with the algebraic witness. They do not represent an irrational optimum by a rational scalar. No floating-point optimizer or unverified positivity oracle is needed.
* The [faithfulness map](lean/faithfulness.md) details the division of labor. The identification of the GHZ contraction with the tensor-product expectation and the state bound by the operator norm are in the paper proof. Polynomial elimination, uniqueness, degrees and decimal intervals are checked in Python. Lean uses direct inequalities for the same optimum in root form.
* Prior-work audit (unpublished note) found no previous exact evaluation of these four rows, with stated access limits including a subscription-only article. Priority is unproved. Credit for the phase prescription and GHZ realization belongs to [Werner and Wolf](https://arxiv.org/abs/quant-ph/0102024). [Ambainis, Kravchenko, Nahimovs and Rivosh](https://www.lu.lv/fileadmin/user_upload/lu_portal/projekti/datorzinatnes_pielietojumi/publikacijas/publ-1.pdf) give the common-phase precedent. The shortlist (unpublished note) suggested the symmetry blocks and the 319 relabeling. No verdict on row 857 or on the paired-orbit question of item 7 is intended.

## Reproduction

From this directory run the following offline checks. Python 3.12.3 with its standard library was used. Keep assertions enabled.

~~~bash
python -B check.py
python -B mutate.py
python -B generate.py --check
export FC="$HOME/lean/formal-conjectures"
lean/check.sh
lean/mutate.sh
~~~

The first command needs only check.py and certificates.json and takes an optional alternative JSON path. The second first accepts the originals, then requires rejection of positive perturbations to individual coefficient and interval entries, a composite test modulus, corrupted square rows and dual coefficients, and negative Bernstein weights. It imports the standalone checker, never the generator. The third regenerates the frozen JSON in memory and compares it byte for byte. Optional discovery commands are **python -B explore.py** for the derivative factors and **python -B generate.py** to rewrite the certificate from scratch.

Lean needs the supplied prebuilt Mathlib dependencies, elan toolchain leanprover/lean4:v4.33.1, a working user systemd manager and Linux taskset. The build script recompiles every local dependency, leaves oleans under lean/ and checks the combined theorem's axiom report. The last command requires that build. It should print a deliberate Lean error stating that the mutated table is false, then confirm rejection and exit successfully. All Lean runs use the requested 6 GB systemd scope with affinity limited to cores 0–3. All five commands passed in a clean replay.

See [NOTES.md](NOTES.md), [CONJECTURES.md](CONJECTURES.md) and [ESCALATION.md](ESCALATION.md) for the log and assessment.
