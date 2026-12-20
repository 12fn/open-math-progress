# Adversarial audit: NoGo realises every dyadic p/2^e (Nowakowski B12)

Auditor: Opus (referee pass), 2026-12-20. Scope: RESULT.md, proof.md, generate.py (used only to *print*
boards), cert/*.json boards. The folder's check.py, graph_check.py and Lean were not run or reused. The
engine and CGT code here are my own.

## Verdict: SOUND (minor gaps of exposition only)

I could not break it. Every board I computed has exactly the claimed canonical value, every intermediate
position of the alternating Black-first history is legal, and the stone counts are equal. The auxiliary
induction hypotheses (3) of proof.md hold exactly for n <= 4 on the abstract graph game, and I found no false
step in the paper induction.

## What I implemented

* `nogo.py`: NoGo on the literal grid. A move is legal iff, after placing it, the mover's group has a
  liberty and every adjacent enemy group still has one. Normal play, no passes.
  The **full canonical form** comes from both players' options, with no number-only shortcut.
* `cgt.py`: my own short-game CGT. It does order by recursion, canonicalisation (dominated + reversible
  options), sums, negation and dyadic numbers. It is sanity-tested in `test_cgt.py` (1/2+1/2=1, *+*=0, ^ facts).
* `decomp.py`: my own decomposition argument, independent of the folder's graph abstraction.
  * A vacancy v is *frozen* if all its neighbours are stones and, for each colour, playing v always kills
    something. Either an enemy neighbour group has v as its only adjacent vacancy, or the mover's merged
    group would have no other vacancy. These conditions are static, so frozen points stay empty forever.
  * Groups touching a frozen point are permanently live.
  * Vacancies are merged when they are adjacent or share a non-permanently-live initial group.
  * Then no group whose liberty status can change spans two regions. So the board is a disjunctive sum of the
    regions, and I sum my canonical forms.
  * `reach_check` replays the history X1,O1,X2,O2,... from the empty board and asserts that every
    placement is a legal NoGo move. It also asserts |X| = |O|.

## Results (exact canonical forms)

**Whole board, no decomposition.** These are the strongest checks.

| Board | Vacancies | States | Value | Claim |
|---|---|---|---|---|
| scout 4x4 (`cert/small`) | 7 | 273 | 15/16 | 15/16 |
| 18x18 single 3-block panel (`cert/chain`) | 16 | 1,964 | 7/16 | 7/16 |
| **33x33 `dyadic(1,4)`** | 27 | 326,024 | **1/16** | 1/16 |

**Single panels P_n** (chain(n), whole board): 1/4, 3/8, 7/16, 15/32, 31/64 for n = 1..5. This is exactly
x_n = 1/2 − 2^−(n+1). I tried P_6, about 3.2M states in Python. It hit my 20-minute timeout and was not completed.

**`dyadic(p,e)` boards**, with my decomposition, the reachability replay and the balance check (`dec*.log`). All of
these are OK:

* 0 (26x26, and the `0/5` call)
* ±1 (174x174)
* 1/2 (86x86)
* 1/4 (42x42)
* 1/8 (21x21)
* 3/8 (65x65)
* ±1/16 (33x33; also cross-checked against the whole-board value)
* 5/16 (169x169)
* 7/16 (237x237)
* 1/32 (45x45)
* −7/32 (321x321)

I also queued 13/32, 3/64 and 1/64. I stopped them for time: the O(N^2) replay on the 400-wide 13/32 board is slow. They are not claimed here.

In each case the region values are ±x_n and ±x_m, as Section 4 says.

**Abstract graph lemmas** (`lemmas.py`, exact, n = 1..4): all of the following hold.

* P_n = x_n exactly.
* G_n(f,g) ≈ a_f + a_g for f,g ∈ {F,M}.
* U_n is not ≤ 0.
* Z_n = 0.
* H_f(n) ⪰ a_f for f ∈ {F,M,D}.

These are precisely the simultaneous induction hypotheses (3). They are tested with eps = 2^-12 on each side.

## Line-by-line review of the proof

* **§1 (order facts, ⪰/⪯ calculus).** Correct. I re-derived the "sufficient test for G ⪰ r" from (1).
  A Left option G^L ⪰ r > t > t^L excludes both G ≤ t and t^L ≥ G. The dyadic canonical-form and addition
  facts are standard.
* **§2 (graph induction).** I checked the "what a move leaves" table against the deletion rule, and the
  E/D/B/A cases for G_n(f,g), Z_n, P_n and H_f(n). For example:
  * B gives I_f(k)+I_g(j), with I_M(k) = Z_k = 0 and I_F(k) = P_k.
  * An A move followed by Right's reply in H_g(j) gives ⪯ r − 1/2.
  * In Z_n the B option has an exact Right reply to 0, so it is not ≥ 0.
  * P_n contains the exact canonical options x_{n−1} (Left at C of the first block) and 1/2 (Right at the first D).

  The order of the simultaneous induction is well-founded. Each step uses only strictly smaller chains, or same-n
  statements proved earlier in the stated order. I found no false step. The text is very dense, and some
  orientation conventions ("reflection handles C") are left to the reader.
* **§3 (lattice realisation).** The liberty bookkeeping is right:
  * isolated bottom gates fix the colours;
  * vertical O pairs forbid A–B and B–C;
  * X at B needs E;
  * C and the next A need D;
  * the frozen corner keeps the X background alive.

  Generator boards match the printed 2-block example, and the counts 19n / 12n−1 / 5n+1 hold for n = 1..6.
  My engine confirms the physical panel equals the graph value for n ≤ 5.
* **§4 (joins, caps, padding, balancing, heredity).**
  * Two-column gaps and caps keep the regions independent. My decomposition finds exactly one frozen point
    per panel and regions = panels.
  * The parity column and the column-major padding give equal counts on every tested board.
  * The heredity lemma (deleting a stone keeps a position legal) is correct, so any interleaving of the final
    stones is a legal history. My replay confirms this directly.
  * The parameter choice k = p, n = e−1, m = e−2 gives k(x_n − x_m) = p/2^e. Correct.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | proof.md §2 | Low | The induction is correct but extremely compressed. Several cases are "by reflection", and the H_f fragments have only one paragraph. The authors flag this themselves (ESCALATION.md). It needs a careful rewrite before external submission, not a fix. My exact checks of all hypotheses for n ≤ 4 support the argument. |
| 2 | proof.md §3–4 | Low | The lattice correspondence and the panel joins are argued in prose for all n. I verified them computationally on 15 constructed boards, up to 7 panel pairs and up to 5-block panels. There is no general mechanical proof (the Lean covers only the 4x4). The argument is local and uniform in n, so I consider it adequate. |
| 3 | RESULT.md table | Info | The scout 4x4 (15/16) has 6 O vs 5 X, so it is not balanced and needs O first. This is disclosed. The balanced witnesses are the 18x18 (7/16) and 33x33 (1/16) boards. |
| 4 | Scope | Low | "Answers B12" depends on reading "found on the two-dimensional board" as "some legal, reachable position on some finite square board". That is the natural reading, and the construction satisfies it. The positions are engineered, though, and not typical of play from the empty board. Worth one sentence in any write-up. |
| 5 | RESULT.md "Trust" | Info | I did not rebuild the Lean 4x4 proof. It is not load-bearing for the general theorem. |
| 6 | Size | Info | The boards are huge: side 12e−15 for 1/2^e and linear in |p|. That is irrelevant to the claim, and the authors give no minimality claim. |

Prior-work and priority claims were not audited.
