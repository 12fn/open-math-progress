# S2 notes: Cup.StepArith (arithmetic of the Step Theorem, proof.md Theorem 7.2)

Files: gen/gen_asym.py -> Cup/AsymData.lean; Cup/StepArithDefs.lean (constants, (N1)-(N7), WF, the four data sets);
Cup/StepArithNum.lean (kernel checks); Cup/StepArithA.lean (2x2 perturbation bound, inequality (7.1));
Cup/StepArithB.lean (Steps 2-3 for arbitrary data); Cup/StepArith.lean (Steps 1, 4, 6; `Cup.stepArith`).

Re-check (from lean/):
    python3 gen/gen_asym.py
    ./mk.sh Cup/StepIface.lean Cup/RoundingProof.lean Cup/Rounding.lean Cup/AsymData.lean Cup/StepArithDefs.lean \
            Cup/StepArithNum.lean Cup/StepArithA.lean Cup/StepArithB.lean Cup/StepArith.lean
(StepArithNum takes about 2.5 min: (N1)-(N7) for r = 0..3 by `decide +kernel` over exact rationals.)

## Differences from proof.md (none changes a constant or a claim)

1. No step of the paper's proof was found wrong.  eps = 1/5000, V = 1000, N = 20, gamma, eta, M0, dM, mu, astar,
   zeta, kM, lo, lam are defined literally as in Section 7; (N1)-(N7) are stated literally (N1 as C R = I with C
   indexed by nodes (c,k) at column 4c+k and the row B_0 at column 4m).
2. `WF` (extra, trivial, kernel-checked): m <= 6, the edges of the pair graph are distinct, their ends are nodes
   (c,k) with c < m, k < 4, and theta0_c >= 0.  The paper uses these silently (table / definition of E).
3. (7.1) is proved by a slightly different chain of inequalities than the paper's (directly
   |4 n_k v0 - Mass| <= S (4 eps v0 + 7/2 + 6 eps) <= 4 eta Mass, using g = n v0 / Mass), with the same eta.
   It is tight-ish at v0 = 1002 (4.3028 <= 4.3132) but true for all v0 >= 1002.
4. "Mg invertible with ||Mg^-1|| <= mu" (Neumann) is proved in the elementary form
   ||v|| (1 - ||M0^-1|| dM) <= ||M0^-1|| ||Mg v||, then Cramer for 2 x 2 (`solve2_key`, `solve2`).
5. delta_1 + delta_2 + delta_3 = 0 is derived as in the paper (column sums of A are 2, of B are 1), not from the
   checker's extra assertion Dm_1 + Dm_2 + Dm_3 = 0.
6. (N7) is kernel-checked but not used by `stepArith` (it concerns the levels of the mix certificate, i.e. the
   coordinator's wrapper); neither is the hypothesis `Even v0` of `StepArith`.
7. Step 6 uses |delta_j| <= 2 kM 2^-N for all j (the paper: kM 2^-N for j = 2, 3 and 2 kM 2^-N for j = 1), which is
   exactly what (N6) is written for.
