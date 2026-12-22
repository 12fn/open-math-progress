# Conjecture 1 for system (11) is true for every positive integer

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee from a different vendor (Anthropic Claude), plus a web prior-work audit. **Re-checked on our other machine** by a separate AI session. Its own exact mixed-cell code reproduces the formula for n = 1–6 and finds exactly the four cell families and weights, and the Lean proof was rebuilt clean. That session could not compare against the printed system (11) itself. Not checked by any human.

**Prior work and verification (20 December 2026).** The authors had computed the formula for n = 1–50 with PHCpack. We found no proof for general n. OpenAlex lists seven citing works, and one of them could not be identified, so priority is not fully certain. An independent [Opus referee](audit-opus/AUDIT.md) recomputed n = 1–4 (12, 80, 344, 1200) with two methods of its own. It confirmed that the Lean theorem states the general-n identity, and it rebuilt the proof (standard axioms only). The second (Bézout-style) proof is a sketch. The corollary on the count of real equilibria is a paper argument only and has not been refereed separately. Unpublished.

**Verdict — DONE.** The mixed-volume identity is proved on paper (Part I), with an independent Bézout–Bernshtein sketch in Part II, and checked in Lean 4.33.1 from explicit exponent sets and Lebesgue volume.

Arustamyan, Cox, Lundberg, Perry and Rosen, [On the Number of Equilibria Balancing Newtonian Point Masses with a Central Force, arXiv:2106.11416v1, §3.2, p. 10](https://arxiv.org/pdf/2106.11416#page=10), Conjecture 1, first sentence, with the formula typeset here

> The sequence of polynomial systems defined by (11) has mixed volume $\widetilde{MV}_n = (9n^2+n+2)2^{n-1}$.

This is the BKK-normalized mixed volume of the $3n$ Newton polytopes with the formal supports of (11). The constant monomials are included. The result holds for all $n\ge1$, with no assumption that the physical mass parameters can realize independent generic coefficients. Specializations that remove terms may have smaller polytopes.

## Why the formula holds

The [direct proof](proof.md) divides each distance triangle by 2. A choice of heights forces every fully mixed cell to fall into four families. The key restriction is that two active distance comparisons determine both planar slope coordinates and thereby determine the two indices. The scaled volume is therefore
```math
1+3n+2n+9\binom n2 .
```
Restoring the factor $2^n$ gives the conjectured formula. [Part II](proof.md#ii-independent-computation-in-projective-space) sketches an independent count of generic complex torus roots via Bézout and Bernshtein. The three types of excess intersections have lengths $2,9,9$.

**Real-count consequence (paper only, not yet separately refereed).** The [last section](proof.md#the-real-count-consequence) gives $N(n)\le (9n^2+n+2)2^{n-1}$, improving the proposed consequence by one. A rotation can keep all difference coordinates nonzero, even for an equilibrium at the origin. This bound applies to positive masses with at least one center away from the origin, with coincidences combined. If every center is at the origin, a circle of equilibria falls outside the finite-count scope. Sharpness, a linear real bound, the exact physical complex count and the different support family (8) are outside this result.

## Trust and verification

* **Kernel-checked mixed volume.** [Cel.conjecture_one](lean/Statement.lean) has only $n\ne0$ as a condition. The left side uses [polarization of coordinate volumes](lean/Volume.lean). The [faithfulness note](lean/faithfulness.md) maps every support to (11) and describes the proof. A clean build reported only `propext`, `Classical.choice` and `Quot.sound`. The remaining interpretive check is reading the paper's formal supports and normalization. The build uses the installed Lean toolchain and Mathlib libraries.
* **Paper proofs.** The projective calculation and the physical corollary are mathematical arguments independent of the auxiliary finite certificates. They use standard algebraic geometry and Bernshtein's theorem. Lean covers the first proof of the mixed-volume identity only.
* **Independent finite audit.** [The checker](checks/check.py) verified [the certificate](checks/cells.json) by exhaustive integer elimination for $n=1,2,3$, obtaining $12,80,344$. The [mutation test](checks/mutate.py) rejected a deletion, a duplicate, a changed edge and an extra cell. [Verification details](checks/README.md) explain the integer-height bound and why enumeration is exhaustive. No extrapolation from these values enters either proof.

### Reproduce

From this directory with Python 3, Bash, systemd user scopes, taskset and the specified prebuilt FC installation, run

```bash
FC=~/lean/formal-conjectures ./verify.sh
```

This runs the standalone checker, the four mutations and a clean Lean build under a 6 GiB scope with affinity to CPUs 0–3. It checks the axiom reports. To reproduce individual steps, including optional regeneration of the certificate, use

```bash
systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 python3 -B checks/generate.py
systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 python3 -B checks/check.py
systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 python3 -B checks/mutate.py
FC=~/lean/formal-conjectures systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 bash lean/verify.sh
```

The generator uses symbolic lexicographic substitution and is unnecessary for verification. Regeneration gave byte-identical JSON. The Lean build removes its previous local module objects and rebuilds from the sources. No network access is needed for these checks.

## Prior work and limitations

The [refreshed audit](PRIOR_WORK.md) found no earlier settlement of the general formula. The source already reports agreement through $50$, and [OEIS A006137](https://oeis.org/A006137) records the polynomial factor. Neither is claimed as new. [Zhou](https://arxiv.org/abs/2611.33570) proves finiteness, and the [Left to Solve entry](https://lefttosolve.com/p/arxiv-2106.11416) concerns linear growth of real counts. Coverage is incomplete. In particular, six citing texts were identified while OpenAlex showed seven citations and rate-limited reverse lookup.

**Resource exception.** An optional `leanchecker --help` invocation unexpectedly ran a multithreaded job outside the scope. Its CPU usage indicates it exceeded the four-core limit. I stopped it when identified. No result depends on that process. The successful complete check ran under the requested limits. See [NOTES.md](NOTES.md) for details.

[Conjecture inventory](CONJECTURES.md) · [Assessment and follow-up](ESCALATION.md)
