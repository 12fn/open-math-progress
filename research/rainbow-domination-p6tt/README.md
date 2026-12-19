# Singleton rainbow 2- and 3-domination of P(6t,t): Lange's Conjectures 25 and 26

**Source.** P. Lange, "Complexity, Bounds, and Exact Algorithms for Rainbow k-Domination in Regular Graphs", arXiv:2610.06906v1 (Oct 2026): Conjecture 25 (k = 2) and Conjecture 26 (k = 3). Conjecture 26 extends Erveš and Žerovnik, Symmetry 13 (2021) 1860, Conjecture 1.

**Result: we prove Conjecture 25 and independently confirm Conjecture 26 for every t ≥ 2, kernel-checked in Lean 4** (`lean/`, theorems `Rainbow.conjecture25` and `Rainbow.conjecture26`).
- γ̃₂(P(6t,t)) = 18 if t = 3, and 5t + 1 + ⌊t/8⌋ + ⌊(t+5)/8⌋ otherwise.
- γ̃₃(P(6t,t)) = 22 if t = 3; 6t if t ≡ 1, 5 (mod 6); 6t + 3 if t ≡ 0, 2, 4 (mod 6); **6t + 6 if t ≡ 3 (mod 6), t ≥ 9**.

**Prior work (audited 19 December 2026).**

**Conjecture 25.** [Lange’s Table 1](https://arxiv.org/pdf/2610.06906v1#page=29) (October 2026) gives the two-colour values for 2 ≤ t ≤ 20. The equality cases in [Brezovnik, Rupnik Poklukar and Žerovnik’s Theorem 4](https://mdpi-res.com/d_attachment/mathematics/mathematics-11-02271/article_deploy/mathematics-11-02271.pdf#page=5) exclude c = 6. The audit found no earlier proof of our two-colour formula for all t ≥ 2.

**Conjecture 26.** Our result is an independent confirmation; priority belongs to [InfinitySpeed, 13 December 2026](https://github.com/InfinitySpeed/mathematical-results/tree/cba1606cbf89e8f7548d9c44ffa4b8834b315a11/graph-theory/domination/petersen-singleton-rainbow-domination) for completing the three-colour formula. Their proof claims the missing lower bound 6t+6 for t ≡ 3 modulo 6, t ≥ 9. [Erveš and Žerovnik](https://mdpi-res.com/d_attachment/symmetry/symmetry-13-01860/article_deploy/symmetry-13-01860.pdf) (2021) had proved the other classes and the upper bound 6t+6 in this class. [Lange’s Table 2](https://arxiv.org/pdf/2610.06906v1#page=30) covers t = 2 through 51. [Armchair Mathematics](https://github.com/incrediblecrab/armchair-mathematics/tree/85ea11fcd2ddb486d06655fa7efac7b6554e79bb/results/rainbow-domination-petersen) (11 December 2026) proved the weaker lower bound 6t+3 in Lean and [reported SAT values](https://github.com/incrediblecrab/armchair-mathematics/tree/main/results/rainbow-domination-petersen#computations) of 22 and 60 at t = 3 and 9.

**Method.**
- **The transfer matrix.** Cutting P(6t,t) into t columns of 12 vertices gives an exact min-plus transfer matrix T, with γ̃_k(P(6t,t)) read off a twisted trace of T^t. This is Lemma 1, a paper argument.
- **The finite certificate.** T^{K+p} = c + T^K is checked entrywise: K = 22, p = 8, c = 42 for k = 2, and K = 8, p = 6, c = 36 for k = 3. By Lemma 2 this periodicity propagates to all t, and the conjectured formulas satisfy the same recurrence.

**Trust level.** The whole proof is kernel-checked in Lean 4 (Mathlib; axioms `propext`, `Classical.choice`, `Quot.sound`; no `sorry`, `native_decide` or new axioms). The Lean development proves Lemmas 1 and 2 in general and replaces the large entrywise periodicity identities with a smaller kernel-checked certificate (98 potential tables plus explicit repeating walks, `lean/certificate.md`); the generators are untrusted and every table entry is checked by the kernel. Definitions are mapped to the paper in `lean/faithfulness.md`. A clean rebuild (`lean/rebuild`, 96 modules) takes about 6 minutes on one core with 5.3 GB peak memory and was repeated independently from a fresh copy. The computer-assisted evidence below is kept as an independent cross-check.
- **Two programs per k:** the certificate was found by two independently written transfer-matrix programs (the original and the referee's).
- **Direct solves:** direct CP-SAT solves on the graph match the formulas for small t. That includes the case t = 9, γ̃₃(P(54,9)) = 60, and a third, separately written model in my own check.
- **Referee:** an independent adversarial referee checked Lemmas 1 and 2 by hand (`audit/AUDIT.md`). Its verdict is SOUND WITH GAPS; the gaps concern trust level, not the mathematics.

Unpublished and not peer reviewed. Details, proofs and re-run commands are in [REPORT.md](REPORT.md).
