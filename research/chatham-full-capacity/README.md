# Full capacity of the m×n chessboard (Chatham's open problem)

**Source.**
- D. Chatham, "How many mutually non-attacking, non-knight pieces can we place on an m × n chessboard?", *Recreational Mathematics Magazine* 13(22) (2026) 21–30, DOI 10.2478/rmm-2026-0002. Open problem 1.
- The underlying problem was posed in D. Chatham, Recreational Mathematics Magazine (2024), as "still open".

**Problem.** Place as many chess pieces as possible on an m×n board (m rows, n columns) so that no piece attacks another.
- Pieces: K, Q, R, B, N and white and black pawns.
- Attacks are colour-blind and ignore blocking.
- The *knight-free capacity* kf(m,n) was found by Chatham. The *full capacity* (knights allowed) was open.
- Chatham's MiniZinc experiments suggested that full − kf ≤ 1 for n ≥ 3. He asks: "How much difference is there between the knight-free capacity and the full capacity?"

**Prior work.** The question is Open question 1 of D. Chatham, "Arrangements of mutually non-attacking chess pieces of mixed type", *Recreational Mathematics Magazine* (2024), DOI 10.2478/rmm-2024-0001. That paper gives MiniZinc maxima for boards up to 8×8 (its Table 2) and conditional asymptotic bounds. Our formula agrees with all 36 entries of that table (m, n = 3..8), so the theorem proves the table optimal. Its Proposition 5 already contains a period-4 knight-and-pawn block closely related to the strip used in our lower bound.

**Result (computer-assisted, independently refereed; not Lean-checked).** For all m ≥ 3 and n ≥ 3,

    full(m,n) = kf(m,n) + [3 | m and n ≡ 2 (mod 4) and n ≥ 6] + [m = 3 and n ≡ 3 (mod 4)].

So the difference is at most 1, as Chatham observed. It equals 1 exactly on 3a×(4b+2) boards (a, b ≥ 1) and on 3×(4b+3) boards, and is 0 on every other board. Together with Chatham's n = 2 value and the trivial cases m ≤ 2 and n = 1, this gives the full capacity of every rectangular board.

**Proof outline** (details in [REPORT.md](REPORT.md)):
- **Lower bound.** Chatham's pawn patterns, plus a 3-row, period-4 strip (`W.W.` / `WNW.` / `PPP.`; compare [Chatham 2024, Prop. 5]). This part is a human proof, and it is also machine-checked for 3 ≤ m, n ≤ 40.
- **Upper bound.** Cut the board into column blocks of width 4, plus one block of width 4–7. Restrictions of legal arrangements are legal, and full(m,4) = 4⌈2m/3⌉. This reduces the bound to widths 3–7 for all m.
  - Kings, bishops and queens can be replaced by white pawns.
  - Rooks are handled by a relaxation over the 2^w possible sets of rook columns.
  - Each width is then a row transfer-matrix computation. A max-plus domination step v_k ≤ v_{k−3} + 2w, which holds by k ≤ 12, propagates the bound to all m.

**Verification.**
| Check | Result |
|---|---|
| `rowdp.cpp` (C++) and `java/Check.java` (Java): independent transfer-matrix programs | agree on all 3,968 table entries (`verify.py`: ALL CHECKS PASS) |
| `audit/mydp.cpp`: a third transfer-matrix program, written from scratch by an independent referee | matches on all 3,968 maxima and all domination flags |
| Original-rules exhaustive search (`brute.cpp`), all boards up to 30 cells | equals the formula; formula + 1 impossible |
| Original-rules CP-SAT (two independent models), boards up to 15×10, 3×23, 18×6 | every board OPTIMAL and equal to the formula |
| Mutation tests (`mutation_tests.sh`) | 24/24 corrupted certificates and rules rejected |
| Referee audit ([audit/AUDIT.md](audit/AUDIT.md)) | **SOUND WITH GAPS**. No flaw found. Gaps: one lemma needs an explicit sentence; no stored certificate; no Lean |

**Open / next steps.**
- A Lean 4 formalisation. The width-7 tables have about 415k states per rook-column set, so this is feasible but not small.
- A stored certificate with a tiny standalone checker.

**Re-run.** About 5 minutes on 6 cores; the commands are in [REPORT.md §5](REPORT.md).
