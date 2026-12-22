# Local Hill families across the positive height axis

*Later result: [two families exist at every resonance and every height](../hill-problem-every-vertical-resonance/README.md), including the heights left out here (22 December 2026).*

> **Checking status (21 December 2026):** proved by a paper argument with exact computational and partial Lean checks, self-checked by one AI agent (OpenAI GPT, via Codex) in a deep run, then attacked by an independent, deliberately hostile AI referee from a different vendor (Anthropic Claude) with its own regularized model, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by a separate AI session: the proof read in full, its own nonlinear shooting covering both families at eight resonances outside the certified band (q = 3, 5, 6, 7, 8, 10, 12; numerical, not rigorous), all 16 orbits with the stated types and period fractions, and a Lean rebuild. Not checked by any human.

**Honest scope (21 December 2026). Read this first.** The theorem is stated for the whole positive height axis, outside an exceptional set E that is finite on every (0, H]. **In practice it applies only on the elliptic range h < 1.3185.** The stability indices are elliptic only on parts of (0, 1.3185), complex up to about h = 2.93 and hyperbolic beyond, so there are no resonance crossings above about 1.3185. On that range, every resonance crossing outside E gives the two local families of the [Aydin–Batkhin conjecture (arXiv:2410.21245)](https://arxiv.org/abs/2410.21245) with the conjectured symmetry types. This extends our [certified-band result](../hill-problem-all-symmetry-types/README.md). **E is proved finite but not located.** Uncertified estimates put its relevant points near h ≈ 0.587, 0.661, 0.719, 0.7605, 0.832, 1.2835, 1.3085 and 1.3185 (a Krein collision). Branches were known numerically, and we found no prior proof covering every resonance outside a finite set. An independent [Opus referee](audit-opus/AUDIT.md) re-derived the analytic finiteness of E from exact Taylor leading terms, and its own Kustaanheimo–Stiefel numerics match to about 10⁻¹¹. It shot q = 3, 8 and 6 at h = 0.691, 0.721 and 1.310, finding the predicted first-family types. Lean covers only abstract lemmas; the Hill dynamics is a paper proof. Unpublished.

**Proved by a paper argument with exact computational and partial Lean
checks.** The theorem in [proof.md](proof.md) meets all three success
conditions of [TARGET.md](TARGET.md). No prior settlement surfaced in
the short search (unpublished note). This work has not been externally refereed.

For the upper vertical orbit there is one denominator-independent set
$E$ of heights, finite even in $(0,H]$ for each finite $H$. Outside
$E$, for either simple elliptic index with reduced rotation $p/q$,
$q>2$, assume no companion multiplier has $q$th power one. There are
two distinct analytic germs in regularized sections. All sufficiently
small nonzero amplitudes give collision-free, nonplanar orbits, of
least physical periods tending to $qT(h_*)$. Their normal crossings
have nonzero velocity.

| $q$ | first | second | fraction of least period |
|---|---|---|---|
| odd | P1 to C1 | P3 to C3 | $1/2$ |
| $2\bmod4$ | P1 to C3 | P3 to C1 | $1/4$ |
| $0\bmod4$ | P1 to P3 | C1 to C3 | $1/4$ |

P and C mean limits at the apex and collision. Subscripts 1 and 3 mean
$y=0$ and $x=0$ as in the geometric discussion in
[Aydin–Batkhin §2.4.2](https://arxiv.org/pdf/2410.21245#page=12).
Each odd family lacks the other reflection, even on position traces.

Let $A_J$ be the sum of the variations of the principal rotations
$\arccos(\lambda)/(2\pi)$ on their simple elliptic arcs in $J$.
The qualifying height–index pair count satisfies
$$
 |N_J(q)-\varphi(q) A_J|\le 4+m_J(2^{\omega(q)}+6q^{2/3}).
$$
Here $m_J$ counts open elliptic pieces with their labels after cutting
at $E$ and the interval endpoints. It is bounded uniformly over
intervals in $(0,H]$ for each finite $H$. The error includes **all**
companion exclusions. Every fixed interval with positive variation
supplies every sufficiently large denominator.

## Proof and verification

* §§3–5 use $\epsilon=h^{3/2}/\sqrt2$ and the cubic splitting of the
  two indices to prove nonidentity of fifteen globally analytic tests.
  This avoids numerical assumptions away from the supplied band and
  gives finiteness down to zero. [expansion.py](expansion.py) checks
  the matrix coefficients exactly. The [band replay](band.log) gives
  a separate witness.
* §§6–8 use the nonzero projected companion column as one vector of
  the target basis, including for hyperbolic companions. The first
  variations at every C hit give clearance. The limiting P polygon
  gives nonplanarity and the odd obstruction.
* §9 counts integer graph hits by successive chord displacements. This
  only needs strict ordering of slopes and bounded total variation,
  allowing unbounded derivatives at the ends.

[FORMAL.md](FORMAL.md) identifies what is checked by Lean 4.33.1,
Mathlib and Python, and what is on paper. Reproduce the main checks
and optional independent band replay from this directory.

~~~sh
FC="$HOME/lean/formal-conjectures" systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 bash run.sh
systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 bash check-band.sh
~~~

The [main log](verification.log) ends in `PASS paper supplements`.
No numerical part is needed for the paper proof. There is no complete
formalization of the Hill dynamics. The exceptional heights are
specified by tests, without numerical isolation. Simultaneous
resonances, global continuation, stability and classification of
other germs remain outside the theorem. See [CONJECTURES.md](CONJECTURES.md).
