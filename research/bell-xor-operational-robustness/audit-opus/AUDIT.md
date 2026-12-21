# Hostile audit: operational robustness of binary XOR self-tests

Auditor: Opus (line-by-line proof check plus an independent numerical extraction optimizer). Date: 2026-12-21.

## Verdict: **SOUND WITH GAPS** (minor gaps; no mathematical error found)

The fast finish is explained by the fact that the general theorem is mostly standard machinery. It combines the Miller–Shi Jordan-block argument with the fact that a one-variable semialgebraic function has a Puiseux-type power asymptotic. Both directions of D_f ≍ r_f are correct and dimension-uniform. The sharp orbit-383 statement, D_383 ≈ ½(4/3)^{1/4} ε^{1/4}, is confirmed numerically to four digits, including in qutrit-embedded and two-block (C⁴) strategies. The remaining gaps are dependencies I didn't re-audit and local O(·) estimates in §5 that are sketched but numerically corroborated.

## 1. The lift from angle exponent to operational robustness

| Step | Status | Note |
|---|---|---|
| Jordan blocks: v ↦ (v, A⁰v) gives X(1), X(z_i) with z_i chosen in T_i; real eigenvalues are padded into qubits | OK | I checked A¹(A⁰v) = U*v = z̄v. Padded lines are fine because only intertwining on the image is used. |
| Bell matrix acts on \|u⟩ as P(z^{[u]})\|1-u⟩; eigenvalues ±\|P(z^{[u]})\| | OK | Rederived. Reality of f pairs the off-diagonals. |
| Gap γ > 0 uniformly over all blocks (eq. 4) | OK | For mixed u, z^{[u]} stays in a compact set that misses a and ā, because a flipped coordinate leaves T_i and Im a_i ≠ 0. This is the key to dimension-uniformity and it is correct. |
| Score decomposition (5) | OK | Cross terms vanish since g(z_b) is an eigenvector. |
| One junk ξ = p^{-1/2}Σc_b\|b⟩, Lipschitz bounds, Jensen on x^{2α} | OK | All constants (C, K, γ) depend only on f. **Dimension-uniformity is genuinely proved.** |
| Lower bound (8): Re⟨A⁰ψ, A¹ψ⟩ = Re z_i is invariant under isometries and junk; \|Re z - Re a\| = ½\|z-a\|\|z-ā\| | OK | Identity verified. "Against every allowed extraction" is correct because the witness inner product is isometry-invariant. The bound is on the sup over strategies via one qubit witness. |

Caveat (not an error): the inner-product witness alone is not a universal lower bound. For my two-block strategies with opposite displacements it gives 0, while the true extraction error is about h/2. That doesn't matter, because D_f is a sup and the qubit witness suffices.

## 2. Rationality and finiteness of exponents

| Step | Status | Note |
|---|---|---|
| r_f has a semialgebraic graph (first-order formula given) | OK | |
| A single polynomial Q(t,r) vanishes on the graph near 0, and the dominant-pair argument gives r ≍ t^{(k-i)/(j-l)} | OK | The ratio bound [1, N-1] and eventual constancy of the ordering are correct. Rationality also follows directly from the standard Puiseux theorem for semialgebraic germs. |
| 0 < α ≤ 1/2 and the existence of c_f = lim r/t^α | OK | |
| "Finitely many exponents at fixed n": slopes of monomial pairs of the QE output with f kept free, since specialization only deletes monomials | OK, but weak | The statement is correct, but the set is an inexplicit, astronomically large finite set. It's a formal consequence of Tarski–Seidenberg, not a usable classification. |
| Nonsingular Hessian ⇒ 1/2; singular ⇒ ≤ 1/4 (the cubic term vanishes along the null line) | OK | The congruence diag(M, -∇²F) is correct. |

## 3. Independent numerics (`robust.py`, `run_tests.py`; logs `chsh.log`, `383*.log`, `slopes.txt`)

My optimizer, written from scratch in JAX with L-BFGS, minimizes over local isometries V_i: C^k → C²⊗C^K (polar-parametrized) and an arbitrary entangled junk ξ ∈ (C^K)^{⊗n}. It minimizes the true max of the 2n+1 errors via p-norm continuation (p = 16 up to 4096). Strategies get random local unitaries applied so the optimizer must find the frame itself.

| Game / strategy | Fitted exponent of E vs ε | Comment |
|---|---:|---|
| CHSH, qubit, settings displaced along (1,1) and (1,-1), best state | 0.502 (lower bound 0.500) | E/√ε → 0.596 |
| CHSH, ideal settings, state perturbed | ≈ 0.52 | random φ per point, so the fit is noisy |
| CHSH, qutrit (k=3), settings plus leakage into level 3 | ≈ 0.47 | noisy, same reason |
| CHSH, two-block C⁴, opposite displacements | 0.500 | |
| **383, qubit, flat direction (1,1,1,-1), best state** | **0.2504** (lower bound 0.2500) | E/ε^{1/4} = 0.5504, 0.5438, 0.5406, 0.5389, 0.5381, 0.5377, 0.5375 → κ/2 = 0.53728 |
| 383, qutrit-embedded flat direction | 0.2508 | identical values |
| 383, two-block C⁴ (±h blocks, entangled labels) | 0.2517 | identical to single block, consistent with the Jensen step |
| 383, random directions | E/√ε bounded | generic directions are quadratic, as expected |

The optimum found for the 383 witness equals 2 sin(h/4) to 6 digits. That is exactly the paper's construction (a fourth-party rotation by h_4/2). The isometry-invariant lower bound gives lb/ε^{1/4} → 0.537284. So the claimed sharp constant ½(4/3)^{1/4} holds, with upper and lower agreeing to < 0.05% at ε ≈ 5e-6. No strategy I tried exceeded it. Two runs (k=3 at h=0.2 and C⁴ at h=0.07) returned E ≈ 0.65–1.03. Those are optimizer failures (upper estimates, all restarts stuck) and don't count against the claim. I also recomputed f_383 from the Walsh formula and it matches the polynomial in §5 exactly. The grind's `verify.sh` passes in 3 s.

## 4. Does RESULT overclaim relative to proof.md?

| Sev | Issue |
|---|---|
| Minor | "Exact algorithm for α_f and c_f" means only that Tarski QE terminates. It's unimplemented and infeasible in practice. RESULT does admit "not implemented", but the headline reads stronger than it is. |
| Minor | "Only finitely many exponents occur" is true but vacuous in practice (see §2). |
| Minor (gap) | Equivalence of Miller–Shi A+B with S = {a, ā} and all Im a_i ≠ 0 is taken from MS Prop. 2. I didn't re-derive it. The whole theorem rests on it. |
| Minor (gap) | §5's upper constant uses unquantified local smoothness claims ("phase is smooth with bounded derivative", the O(‖v‖ + \|H\|³) bound). They're plausible and numerically confirmed, but sketched. |
| Minor (dependency) | The 15-orbit table (14 at 1/2, 383 at 1/4) depends on the inherited base classification and Hessian-rank certificates. I ran but didn't re-audit them. |
| Scope | The metric covers pure states and single-observable actions only, matching TARGET. No mixed states, and no products of observables. |
| Info | No example with α < 1/4 is exhibited. "Singularity forces ≤ 1/4" is an upper bound only. |

## Verified / unverified

**Verified:** the upper bound (block decomposition, uniform gap, junk construction, Jensen). The lower bound and its isometry invariance. The rationality argument. The Hessian dichotomy. The 383 polynomial and the exponent 1/4. The 383 sharp leading constant (numerically, in qubit, qutrit and C⁴ strategies). The CHSH exponent 1/2 (numerically, several strategy families). verify.sh passes.

**Unverified:** the MS Prop. 2 equivalence. The base classification of the 15 orbits. The exact closed form for r_383(ε). I checked its consistency along the flat line, but its global maximality rests on the paper's Φ-monotonicity argument, which I read and didn't test numerically. The rigorous O(t^{3/4}) remainder.

## Significance

The general theorem is correct but mostly a careful assembly of known tools: the Miller–Shi block argument plus o-minimal and semialgebraic asymptotics. The supplement of Miller–Shi already has the second-order case. The genuinely new content is modest but real: a uniform two-sided operational modulus in the singular case, and the exact sharp rate D_383 ~ ½(4/3)^{1/4} ε^{1/4}. That shows a true ε^{1/4} self-testing robustness for a natural 4-party XOR game, with a matching constant. It's publishable as a short note if the novelty check against the robust-self-testing literature (e.g. arXiv 2411.03259) holds up.
