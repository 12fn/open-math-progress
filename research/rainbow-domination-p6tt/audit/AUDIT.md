# Referee audit: rainbow (Lange, arXiv:2610.06906, Conjectures 25 and 26)

Referee: adversarial audit, 2026-12-19. Result folder (read-only): `rainbow/`.
My own code and logs are in this folder: `rtm.c`/`rtmb.c` (the transfer matrix, written from scratch; rtmb is the
blocked, fast version), `direct.py` (CP-SAT on the graph), and the files `rtmb_k*.out`, `direct_k*.out`.

## Verdict: SOUND WITH GAPS (the gaps are about reporting and trust level, not the mathematics)

What is established:

| Statement | Trust level |
|---|---|
| Conj. 25: γ̃₂(P(6t,t)) = 18 if t = 3, else 5t+1+⌊t/8⌋+⌊(t+5)/8⌋, for all t ≥ 2 | Computer-assisted. Two independent codebases (theirs, and mine below) agree on T^30 = 42 + T^22 entrywise and on γ̃₂ for t = 2..40. The human Lemmas 1–2 have been checked by me. No Lean. |
| Conj. 26: γ̃₃(P(6t,t)) by residue class, incl. 6t+6 for t ≡ 3 (mod 6), t ≥ 9, and 22 at t = 3 | Computer-assisted. Same structure, with T^14 = 36 + T^8. My recomputation confirms T^14 = 36 + T^8 (first such m) and γ̃₃ = formula for t = 2..22. No Lean. |
| The only genuinely new content of Conj. 26 is the class t ≡ 3 (mod 6) (lower bound 6t+6 for t ≥ 9, plus γ̃₃(P(18,3)) = 22). Erveš–Žerovnik (Symmetry 2021) already proved the other classes. | Literature |

## (a) Faithfulness

- I checked the TeX (`paper/main_6_.tex`, lines 1877–1921) against REPORT §1. Both conjecture statements are
  reproduced exactly: the range "for every integer t ≥ 2", the t = 3 exceptions, and the residue classes.
- Definition (TeX lines 88–102): f : V → {∅, {1}, …, {k}}, and every ∅-vertex sees all k colours in N(v). Weight is
  the number of coloured vertices. The transfer matrix uses exactly this. Coloured vertices impose no constraint on
  their neighbours (no properness), and the model does not add one.
- Graph (TeX lines 1461–1475): u_i u_{i+1}, u_i v_i, v_i v_{i+t}, indices mod 6t. The column decomposition is
  correct: column j = {u_{j+rt}, v_{j+rt}}. Inner vertices form a 6-cycle inside the column. Outer edges go
  u_j^r ~ u_{j+1}^r, plus the wrap u_{t−1}^r ~ u_0^{r+1}.
- arXiv shows only v1 of 2610.06906, so there is no revised statement.

## (b) Human part, line by line

- **State.** An uncoloured outer vertex has three neighbours: left, v, and right. Once its column and the previous
  column are fixed, only the right neighbour is open. So the missing set must have size ≤ 1. For k = 3 it is
  exactly 1, because two neighbours cannot supply 3 colours. Q = 5 (k = 2) and Q = 6 (k = 3) are right.
  Inner-vertex constraints are local to the column, so they are checked inside a single transition. Correct.
- **Lemma 1** (closed walk of length t with s_t = ρ(s₀)). Column 0's outer colours and needs are guessed in s₀ and
  verified by the closing condition. That works because the state of "column t" (= column 0 with rows shifted
  r → r+1) is a deterministic function of column t−1's outer colours and column 0's colouring. Each column is
  counted once, with column 0 counted in the last step. ρ(s)[r] = s[r+1] matches u_{t−1}^r ~ u_0^{r+1}. For t = 2,
  the left and right neighbours of a column-1 vertex are distinct vertices (u_0^r and u_0^{r+1}), so the model is
  valid from t = 2. Correct.
- **Lemma 2.** T^{m+p} = T^{m−K} ⊗ T^{K+p} = c + T^m follows from min-plus associativity and from adding a constant
  through ⊗. Then γ(t+p) = γ(t) + c for t ≥ K. The induction needs base values t = 2..K+p−1, all computed, and the
  formula must satisfy the same recurrence. I checked by hand: f₂(t+8) = f₂(t) + 42 for t ≥ 4, and
  f₃(t+6) = f₃(t) + 36 for t ≥ 4 (the t = 3 exception lies below K in both cases). Correct.
- **Symmetry reduction** (orbit representatives). This is valid only if rotation and colour permutations are
  automorphisms of T that commute with ρ. Rotation commutes with ρ; reflection would not, and is correctly not used.
  I verified T-invariance **computationally** for every generator: 0 mismatches over all nonzeros, for k = 2 and
  k = 3. Their full-matrix run (tmA k = 2; tmsq k = 3) does not depend on this.

No mathematical error found.

## (c) Independent recomputation

- `rtm.c` / `rtmb.c`: written from scratch. They build T by enumerating the inner colourings τ (620 valid for k = 2,
  2037 for k = 3). Given τ, the rows decouple, so each row gets an option table for σ_r, and T is the min over τ.
  The code checks T's symmetry, takes orbit representatives (1329 for k = 2, 1334 for k = 3, same as theirs), forms
  rep rows of T^m with exact min-plus arithmetic, and tests T^m = c + T^{m−p} on every rep-row entry with a full
  comparison, not a hash.
  - nnz(T) = 7,529,536 (k = 2) and 34,012,224 (k = 3), identical to theirs.
  - **k = 2:** γ̃₂ for t = 2..40 equals the formula at every t (0 mismatches). The **first** periodicity is
    T^30 = 42 + T^22, then it holds at every later m up to 40, with T^38 = 84 + T^22 as well. No ∞ entries from t = 3
    on. This matches C1 exactly.
  - **k = 3:** γ̃₃ for t = 2..22 equals the formula at every t (0 mismatches; e.g. t = 3 → 22, t = 9 → 60,
    t = 15 → 96, t = 21 → 132). The **first** periodicity is T^14 = 36 + T^8, holding at every later m up to 22
    (also T^20 = 72 + T^8). No ∞ entries from t = 3. Matches C2 exactly.
- `direct.py`: CP-SAT on the raw graph definition, my own encoding, 1 worker, LP relaxation on. Every value below
  was solved to OPTIMAL (bound = objective) and equals the formula:
  k = 2: t = 2, 3, 4, 5 → 11, 18, 22, 27. k = 3: t = 2..9 → 15, 22, 27, 30, 39, 42, 51, **60** (`direct_k2.out`,
  `direct_k3.out`, `direct_k3b.out`).
  t = 9 is the first new case of Conj. 26 (6t+6). It is proved optimal directly on the 108-vertex graph in 299 s,
  with no reliance on any transfer matrix. Without the LP relaxation, CP-SAT returned only FEASIBLE 18 at k = 2,
  t = 3 (`direct_k2_nolp.out`); that run is superseded.
- Their `verify.py` checks the logs against the paper's tables. Their mutation test (`mutation_k2.out`) shows that
  each of three deliberately broken encodings changes the values. That is good practice.

## (d) Literature (what I searched)

- arXiv: listing search "rainbow domination Petersen", "singleton rainbow domination", "rainbow domination P(6t",
  "rainbow domination", "dual-server domination", "Zerovnik", "rainbow k-domination regular". The API endpoint was
  rate-limited (429), so I used the HTML search. The only P(6t,t) hit is 2610.06906 itself.
  - 2612.10822, 2611.41548 and 2608.14690 (dual-server domination, which is singleton rainbow 2-domination) and
    2609.39682 (shelter camps, Gözüpek–Lange–Raczek) were downloaded and grepped for "Petersen", "P(6" and
    "2610.06906". The only hit is a bibliography entry for Erveš–Žerovnik in 2609.39682. No result on P(6t,t).
- zbMATH Open: "rainbow domination Petersen", "singleton rainbow", "dual-server domination", "2-rainbow domination
  generalized Petersen". Žerovnik, "On rainbow domination of cubic graphs" (arXiv:2403.07538, DAM 2024) treats t ≥ 4
  colours (4- and 5-rainbow), so it does not overlap. Other hits are older (2-rainbow P(n,2), P(n,3); Kuzman 2025).
- Semantic Scholar citations of 2610.06906: rate-limited (429), not obtained.
- REPORT §4 notes a public GitHub repository (incrediblecrab/armchair-mathematics) with a Lean proof of
  γ̃₃ ≥ 6t+3 for t ≡ 3 (mod 6). I did not open it (GitHub is the coordinator's job). **The coordinator must check
  whether that repository also has the 6t+6 bound or Conj. 25; it is the main novelty risk.**
- Conclusion: no prior full proof of Conj. 25 or of the t ≡ 3 (mod 6) case of Conj. 26 found outside that repo.

## Gaps

1. **The report is unfinished.** REPORT.md still contains `STATUS_PLACEHOLDER`, `CHECKERS_PLACEHOLDER` and
   `RERUN_PLACEHOLDER`. At audit time (00:30 UTC) their full dense k = 3 check (`tmsq 3`) and `implB.py 3` were
   still running; `out/implB_k3.out` was empty and `out/tmsq_k3.out` had reached T^4 only. So C2 rested on one
   program (`tms`, symmetry-reduced) when I looked. My independent run (above) now supplies the second program for
   k = 3.
2. **No certificate and no Lean.** The finite statement (T^{K+p} = c + T^K over 2.4·10⁸ or 2.2·10⁹ entries) is
   trusted because two independent programs agree. That is reasonable for a computer-assisted combinatorics paper,
   but it should be called that and not "proved". Lemma 1 (the model) is a paper argument. I checked it, and it is
   backed by agreement with Lange's DP/Gurobi tables (k = 2, t ≤ 20; k = 3, t ≤ 51) and with direct CP-SAT for small t.
3. The novelty of Conj. 26 is limited to t ≡ 3 (mod 6). Any write-up must credit Erveš–Žerovnik for the rest and
   must not claim the 6t+3 bound (the report already says so).
4. Minor: implementation independence. My code and theirs use the same natural state space, so a conceptual error
   in the state definition would be shared. The direct CP-SAT values and Lange's independent ILP/DP tables guard
   against that.
