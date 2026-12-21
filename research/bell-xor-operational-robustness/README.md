# Operational robustness of binary XOR self-tests

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex) in a deep run, then attacked by an independent, deliberately hostile AI referee from a different vendor (Anthropic Claude) with its own code, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by a separate AI session: the proof read in full (Miller–Shi Proposition 2 taken as cited), all 15 orbits confirmed with two maximisers and the stated Hessian ranks, and the orbit-383 radius formula and §5 estimates holding numerically. Not checked by any human.

**Scope, prior work and significance (21 December 2026).** For every real binary XOR game satisfying conditions A and B of [Miller and Shi (arXiv:1207.1819)](https://arxiv.org/abs/1207.1819), the operational self-testing error behaves like c·ε^α as the score loss ε → 0, with α rational in (0, 1/2]. That error is measured on the state and all single-observable actions, after one product isometry and with a common junk state, and the constants are uniform in the device dimension. A nonsingular score Hessian gives α = 1/2, and singularity forces α ≤ 1/4.

**Prior work.** Miller and Shi already characterise when square-root (α = 1/2) control holds, and the general theorem here combines their block structure with standard semialgebraic asymptotics. **The new part is modest:** the sharp law at singular maxima. For the singular four-party orbit 383 from our [self-testing classification](../four-party-bell-self-testing-classification/README.md), the rate is exactly ε^{1/4}, with constant ½(4/3)^{1/4} ≈ 0.53728. The "exact algorithm" for α is decidability by quantifier elimination, not an implemented procedure.

**Verification.** An independent [Opus referee](audit-opus/AUDIT.md) checked the operator lift and the dimension-uniformity. Its own optimiser over isometries and entangled junk gives exponent 0.502 for CHSH and 0.2504 for orbit 383, and reproduces the constant to within 0.05%. It did not re-derive Miller–Shi's Proposition 2, and the local estimates in §5 are sketched. Unpublished.

**Proved for every real game satisfying Miller–Shi A and B, for every $n\ge2$.** As score loss $\epsilon\downarrow0$,
$$
 D_f(\epsilon)\asymp_f r_f(\epsilon),\qquad
 r_f(\epsilon)\sim c_f\epsilon^{\alpha_f},\qquad
 c_f>0,\quad \alpha_f\in\mathbb Q\cap(0,1/2].
$$
The constants are uniform over finite device dimensions. One product isometry and one common unit junk state work simultaneously on the state and all $2n$ single-observable actions. The lower bound holds against every allowed extraction of the witnessing strategy.

The [proof](proof.md) gives an exact algorithm for $\alpha_f$ and $c_f$ on algebraic input, via real quantifier elimination. At fixed $n$ only finitely many exponents occur, with effectively semialgebraic level sets. A nonsingular full score Hessian gives exponent $1/2$. Singularity forces $\alpha_f\le1/4$.

## Four-party Werner–Wolf games

These are all 15 exact orbits from the [base classification](base/README.md), in the classical-value-one normalization.

| Exponent | Sign words | Original orbit minima |
|---|---:|---|
| 1/2 | 24,352 | 1, 7, 22, 23, 278, 279, 280, 283, 286, 287, 318, 319, 360, 6014 |
| 1/4 | 256 | 383 |

For orbit 383 the [direct calculation](proof.md#5-orbit-383-in-the-original-physical-settings) gives more. For all sufficiently small $\epsilon>0$, with Euclidean chords,
$$
 \begin{aligned}
 r_{383}(\epsilon)^2&=8\left(1-\sqrt{1-\sqrt{(4\epsilon-\epsilon^2)/3}}\right),\\
 D_{383}(\epsilon)&=\tfrac12(4/3)^{1/4}\epsilon^{1/4}+O(\epsilon^{3/4}).
 \end{aligned}
$$
In particular $D_{383}(\epsilon)/r_{383}(\epsilon)\to1/4$.

## Verification and scope

Run `sh verify.sh` here. The [new checker](check_rates.py) verifies identities in both 383 charts, including the action phases, and checks the table against the inherited data. The script also runs both inherited classification and Walsh verifiers. This is a paper proof with exact finite checks. The general elimination algorithm is proved to terminate and is not implemented as a generic solver. There is no Lean formalization.

PRIOR.md (unpublished note) records the limited prior-work check and the overlap with Miller–Shi. [CONJECTURES.md](CONJECTURES.md) lists the proved patterns and scope limits.
