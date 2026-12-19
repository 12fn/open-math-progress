# Singleton rainbow 2- and 3-domination of P(6t,t): Lange's Conjectures 25 and 26

**Source.** P. Lange, "Complexity, Bounds, and Exact Algorithms for Rainbow k-Domination in Regular Graphs", arXiv:2610.06906v1 (Oct 2026): Conjecture 25 (k = 2) and Conjecture 26 (k = 3). Conjecture 26 extends Erveš and Žerovnik, Symmetry 13 (2021) 1860, Conjecture 1.

**Result: both conjectures hold for every t ≥ 2, kernel-checked in Lean 4** (`lean/`, theorems `Rainbow.conjecture25` and `Rainbow.conjecture26`).
- γ̃₂(P(6t,t)) = 18 if t = 3, and 5t + 1 + ⌊t/8⌋ + ⌊(t+5)/8⌋ otherwise.
- γ̃₃(P(6t,t)) = 22 if t = 3; 6t if t ≡ 1, 5 (mod 6); 6t + 3 if t ≡ 0, 2, 4 (mod 6); **6t + 6 if t ≡ 3 (mod 6), t ≥ 9**.

For k = 3, the only previously open part was the lower bound in the class t ≡ 3 (mod 6). Erveš and Žerovnik proved the other classes and 6t < γ̃₃ ≤ 6t + 6. A Lean proof of the weaker bound ≥ 6t + 3 is public in incrediblecrab/armchair-mathematics (results/rainbow-domination-petersen), which states that Conjecture 26 remains open. This folder settles it, with the exact value 6t + 6.

**Method.**
- **The transfer matrix.** Cutting P(6t,t) into t columns of 12 vertices gives an exact min-plus transfer matrix T, with γ̃_k(P(6t,t)) read off a twisted trace of T^t. This is Lemma 1, a paper argument.
- **The finite certificate.** T^{K+p} = c + T^K is checked entrywise: K = 22, p = 8, c = 42 for k = 2, and K = 8, p = 6, c = 36 for k = 3. By Lemma 2 this periodicity propagates to all t, and the conjectured formulas satisfy the same recurrence.

**Trust level.** The whole proof is kernel-checked in Lean 4 (Mathlib; axioms `propext`, `Classical.choice`, `Quot.sound`; no `sorry`, `native_decide` or new axioms). The Lean development proves Lemmas 1 and 2 in general and replaces the large entrywise periodicity identities with a smaller kernel-checked certificate (98 potential tables plus explicit repeating walks, `lean/certificate.md`); the generators are untrusted and every table entry is checked by the kernel. Definitions are mapped to the paper in `lean/faithfulness.md`. A clean rebuild (`lean/rebuild`, 96 modules) takes about 6 minutes on one core with 5.3 GB peak memory and was repeated independently from a fresh copy. The computer-assisted evidence below is kept as an independent cross-check.
- **Two programs per k:** the certificate was found by two independently written transfer-matrix programs (the original and the referee's).
- **Direct solves:** direct CP-SAT solves on the graph match the formulas for small t. That includes the first new case, γ̃₃(P(54,9)) = 60, and a third, separately written model in my own check.
- **Referee:** an independent adversarial referee checked Lemmas 1 and 2 by hand (`audit/AUDIT.md`). Its verdict is SOUND WITH GAPS; the gaps concern trust level, not the mathematics.

Unpublished and not peer reviewed. Details, proofs and re-run commands are in [REPORT.md](REPORT.md).
