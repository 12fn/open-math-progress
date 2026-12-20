# Referee audit: upb-local-readable (Opus, 2026-12-20)

**Verdict: SOUND** for the headline claim. For every faithful realization of the cyclic one-factorizations of K6 (5 qubits, 6 states) and K8 (7 qubits, 8 states), no orthonormal basis of the UPB span is perfectly LOCC-distinguishable by fully separated parties. The proof uses no genericity assumption. I checked the short exact proof (§2 plus "Short exact-discrimination proof" in §4) line by line and found no gap. I also tested its algebraic steps numerically on random complex realizations.

## Definitions

* **"Locally readable" basis.** This is the SHORTLIST's term. It means an orthonormal basis of span{w_r}, entangled vectors allowed, that one copy can perfectly distinguish by LOCC among n separate qubit holders with no shared entanglement. This matches the Duan–Xin–Ying notion of a locally distinguishable subspace as the authors use it. I could not re-read arXiv:0708.3559 Definition 3 offline, so the source match is the authors' (LOW).
* **Faithful realization.** At each column, matched rows get orthogonal rays and all n+1 rays in a column are distinct. For qubits this forces non-partner rays to be non-orthogonal: if u_a ⊥ u_b and u_a ⊥ u_{m(a)}, then u_b = u_{m(a)}. The proof uses this fact repeatedly, and it is correct. Complex rays are allowed.

## Coverage: every realization, no genericity

The exact proof needs only condition (*), which the long-cycle lemma establishes for **all** faithful rays, **all** traceless unit Hermitian X and Y, and **all** t ∈ [0,1]. Genericity enters only in part 3 of the theorem (arbitrary one-factorizations with only four-cycles), which is not the K6/K8 claim. For the cyclic family, the union of any two columns is one Hamiltonian cycle: a 6-cycle for n=5 and an 8-cycle for n=7. My code confirms this on all ordered pairs, and so does the authors' `check.py`. Section 1 proves it for every odd n.

I checked each step of the lemma by hand.
* **Support claims.** A is supported on m, and B on m ∪ J.
* **At most one zero m-block of A.** A zero block would put both eigenrays of X on one edge, so a second zero block would repeat a ray.
* **The single-entry (mr,s) and (r,ms) commutator equations.** These use J(mr) ≠ m(s) and r, mr, Jr distinct. On a long cycle mJ ≠ Jm at every vertex, so both conditions hold.
* **The eigenray case.** Row r of D = B − λH vanishes because Y u_rj = λ u_rj, and [A,D] = 0 because [A,H] = t[A,A]. That leaves D_{mr,mr} ≠ 0 or e_{mr} = 0, and both branches force A_{r,mr} = 0. The partner Jr carries the opposite eigenray, which zeroes a second block.
* **The trace identity.** PQ + QP = P + Q − (1−|⟨u,v⟩|²)I. Multiplying by E and taking the trace gives e_r + e_s = 2(1−|⟨u,v⟩|²) < 2 on every killed J-edge. On m-edges the sum is 2. Equal edge counts on the cycle then give a contradiction.
* **Reduction from perfect LOCC.** The refined leaves are diagonal in the reading basis, and so are their ancestors, by summing over children. Take the first node with two nonscalar normalized factors. Its parent's compression is I + tA, and its own is I + tA + vB. Both are diagonal, so tv[A,B] = 0, which contradicts (*). This is correct. It is independent of protocol order and allows weak measurements and early guesses.

## Numerical verification (`audit_b.py`, `adversary_b.py`, my own code)

| Test | Result |
|---|---|
| Cyclic construction from the definition | one-factorization verified. All ordered column pairs give a single 6-cycle (n=5) or 8-cycle (n=7). |
| Random realizations (real and complex), n = 5, 7 | rows orthonormal. The product-formula compression agrees with explicit 2^n-dim tensors. A is supported on m and B on m∪J. |
| Trace identity | when ⟨u,Ev⟩ = 0, e_u + e_v = 2(1−\|⟨u,v⟩\|²), checked to 1e-10 |
| (*) by minimization of ‖[A,B]‖_F over X, Y, t (incl. t=0,1), 4 column pairs × 3 realizations × 2 sizes | minima range from 3.6e-3 to 1.3e-1. They are never ~0 and they shrink as the faithfulness margin shrinks, as the lemma predicts. |
| Joint adversary (realization + X,Y,t), n=5, faithfulness margin ≥ 0.1 / 0.05 | best found 0.47 / 0.38. This is weak evidence, since L-BFGS was under-converged. The margin ≥ 0.2 run never reached a feasible point and tells us nothing. |
| Control: §7 boundary UPB (F₂³ translations, `boundary.json`) with the stated X, Y | min ‖[A,B]‖ = 1.6e-15. My minimizer detects a genuine zero when one exists. |

The authors' `check.py` (20 and 42 Hamiltonian ordered pairs) and `check_boundary.py` both pass.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | proof.md §4 (quantitative bound), §6 (explicit floor) | LOW | These are long analytic estimates with many constants. I followed the martingale, stopping-time and compactness argument and found it valid. I did not audit every constant in §6. The headline "no basis is readable" needs only the short exact proof, so an error in §6 would weaken only the "explicit error floor" claim. |
| 2 | proof.md §3 (generic extension to arbitrary factorizations) | LOW | The four-cycle analysis checks out (L diagonal invertible; A₁L = LA₂ gives \|A₁₂\|² = \|A₃₄\|² and A₁₁ = A₃₃, hence R₁₂ = R₃₄). The non-vanishing of R₁₂ − R₃₄ is a short paper argument that I did not verify numerically. This matters only for part 3, not for K6/K8. |
| 3 | RESULT.md scope | INFO | The claim says nothing about joined parties, shared entanglement or multiple copies, and the result is stated accurately. The "every one-factorization when n ≡ 1 mod 4" corollary follows because n+1 ≡ 2 mod 4 rules out all-four-cycle unions. |
| 4 | Source definitions / priority | LOW | Offline, I could not confirm the DXY Definition 3 wording or rule out prior work. The authors' prior-work log admits rate limits. |
| 5 | Lean | INFO | I did not rebuild Lean. My verdict rests on my own reading of the paper proof and on my numerics. |

## Bottom line

The proof is correct and covers every faithful realization of both cyclic K6 and K8 UPBs, with no genericity loophole. That is a stronger statement than the generic one the SHORTLIST asked for.

## Re-running

Run the scripts from this `audit-opus/` folder with Python 3.12 plus numpy, scipy and networkx. The venv used here was deleted after the audit, so recreate one in this folder first: `python3 -m venv venv && ./venv/bin/pip install numpy scipy networkx`. The pass/fail claims use exact integer or Fraction arithmetic; numpy is used only for the POVM simulation and the random-realization tests.
