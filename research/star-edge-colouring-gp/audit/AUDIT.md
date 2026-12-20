# Referee audit: starpetersen (Zhu–Shao conjecture, star 5-edge-colourings of GP(n,k) for fixed k)

Referee run 2026-12-19. Audited folder (read-only): the parent folder. Referee code and outputs are in
this folder. Compute: 1 core, niced, no Lean builds.

**Verdict: SOUND WITH GAPS.** The gaps are about provenance, presentation and novelty only. No mathematical error was
found. The construction survives an independent recomputation.

## 0. A notation trap (read first)

χ′_s here is the **star** chromatic index (Zhu–Shao and Omoomi–Vahid Dastjerdi use this notation). It is not the strong
chromatic index, which has its own GP(n,k) conjectures (Yang–Wu, ≤ 7). The referee brief I was given said "strong edge
colouring / edges at distance ≤ 1 get different colours". That is the wrong notion for this conjecture, and I did not
check against it. The definition used, by the result and by me, is the one in the source papers: a proper edge colouring
in which no path with four edges and no 4-cycle is bicoloured.

## (a) Faithfulness

**The conjecture, verbatim, from Zhu & Shao, DMGT 41 (2021) 427–439.** I read the full text from the DMGT open-access
PDF, which the result's author had not done. P(n,k) is defined for "n ≥ 2k + 1 and n ≥ 3". The conjecture reads: "we
conjecture that P(n,k) has a star 5-edge-coloring for any n ≥ 4". Omoomi–Vahid Dastjerdi (arXiv:2410.15024) restate it
as Conjecture 2: "If GP(n,k) ≠ GP(3,1), then χ′_s ≤ 5", with n > 2k in the abstract. The two statements are the same.

**The result's statements against the conjecture.**

- *Domain.* For each fixed k in 1..30 the theorem covers every n ≥ 2k+1, and n ≥ 4 for k = 1. That is exactly the
  conjecture's domain restricted to that k. Nothing is missing at small n: certificate words exist for every n from 2k+1
  up to N0+a−1 (checked by me, section c).
- *Using k ↔ n−k.* GP(n,k) and GP(n,n−k) are literally the same graph. So covering k ≤ 30 settles every P(n,k) with
  k ≤ 30, which is all of the conjecture's admissible k ≤ (n−1)/2 when k ≤ 30. The result uses no other isomorphism,
  such as kk′ ≡ ±1. That is a possible free extension the authors did not take.
- *n = 2k.* This case is outside Zhu–Shao's domain. The REPORT defers it to arXiv:2410.15024, which is correct but not
  needed.
- *Lean statement.* `IsStarEdgeColoring` is faithful:
  - `proper` covers every pair of adjacent edges.
  - `star` ranges over v0..v4 with v0≠v2, v0≠v3, v1≠v3, v1≠v4 and v2≠v4. Adjacency gives the consecutive
    inequalities. v0 = v4 is allowed, which covers exactly the 4-paths and the 4-cycles.
  - The `GP` relation is the standard rim/spoke/inner edge set on Bool × ZMod n.
  - `Sanity.lean` checks 3-regularity and that the definition is not vacuous.
  - The final theorems read `∀ n ≥ 2k+1, ∃ c : Sym2 _ → Fin 5, IsStarEdgeColoring (GP n k) c`, for k = 1..12 (n ≥ 4
    when k = 1). I read every statement in `CertK1..12.lean`.
- *Scope.* The REPORT is honest that the full conjecture (all k) is **not** proved.

**What the result actually is.** It proves the conjecture for k ≤ 12 (in Lean) and for k ≤ 30 (computer-checked). It does
not prove the conjecture itself.

## (b) The human proofs (Lemmas 1–3 and the assembling theorem), line by line

- **Lemma 1 (descent).** The reduction π: G_∞ → GP(n,k) is a local bijection on neighbourhoods. This needs
  u_{i±1} distinct (n ≥ 3) and v_{i±k} distinct (n ∤ 2k, which holds since 0 < 2k < n). Lifting walks keeps the colour
  sequence and keeps them non-backtracking. Case (ii) correctly reduces "4-path or 4-cycle with ≤ 2 colours" to a
  non-backtracking x,y,x,y walk. The converse, needed for the finite checkers, is also correct: x0 = x3 or x1 = x4
  would force two equal-coloured edges at one vertex. **OK.**
- **Lemma 2 (window radius 4k).** Each step moves the index by at most k. An edge's label is the index of one of its
  ends: C_i is labelled by its lower end v_i, whose index lies within tk of j. So 4-walks starting at index j only read
  labels in [j−4k, j+4k]. The radius is right. Seams cannot be "missed": an inner chord crossing a seam is just a label
  inside the window. **OK.**
- **Lemma 3 (gluing).**
  - Facts (a), (b) and (c) are correct, including the wrap-around: z − n < 8k ≤ b, and n − b = ax ≡ 0 mod a.
  - The x = 0 case (n = b) works.
  - The case split J < b+4k / J ≥ b+4k covers all centres in [4k, n+4k).
  - In the first case the window lies in [0, b+8k), where Φ = B^∞. In the second it lies in [b, n+8k), where Φ is a
    translate of A^∞. Goodness of a window does not change under translation, because G_∞ is translation-invariant.
  - b ≥ 8k guarantees b ≤ n+8k − 8k, so the ranges fit. **OK.**
- **Assembling theorem.**
  - b = N0 + ((n−N0) mod a) lies in [N0, N0+a), so W_b exists and satisfies the prefix condition.
  - A = W_a is in the certificate, since a = 2k+1 (or 4 for k = 1) lies in the range.
  - N0 ≥ 8k holds in every certificate: N0 = 4a or 5a ≥ 8k+4; for k = 1, N0 = 8 = 8k.
  - For n < N0 + a, the word W_n is used directly. **OK.**
- **Lean mirror.** `glue_ok` and `star_of_good` are stated generically in k. Their hypotheses match the human lemmas.
  `checkPrefix` compares the first 8k letters of B with A^∞, and `checkWord` checks every cyclic window with the
  executable `good0B`, which enumerates 2 start sides × 3⁴ move sequences and enforces non-backtracking.

**No errors found.** One small gap: the REPORT's claim that "the only non-Lean step for k = 13..30 is the certificate
check" is slightly generous. The generated assembly theorem (`interval_cases` + `glue_ok`) for those k was not
elaborated either. It is mechanical, and my independent check (section c) covers it.

## (c) Independent recomputation (referee code, written from scratch)

`refcheck.py` shares no code with `starpetersen/comp`.

**What it does.**
- Builds GP(n,k) explicitly and asserts it is a simple cubic graph.
- Colours it from the certificate letters (rim, spoke, inner).
- Checks the star condition two ways:
  - **M1:** properness, then every two-colour subgraph must be a union of paths with ≤ 3 edges.
  - **M2:** DFS enumeration of every 4-edge path and 4-cycle.
- Reconstructs the glued word W_b·A^x for every n exactly as the theorem prescribes.
- Asserts the structure of each certificate: words for every n in [2k+1, N0+a), lengths, N0 ≥ 8k, and the 8k-letter
  prefix condition.

**Results** (`runall.out`, `controls.out`, `mutcheck.out`):

| Check | Result |
|---|---|
| All 30 certificates, k = 1..30, every n from 2k+1 (4 for k = 1) to max(600, N0 + a(⌈8k/a⌉+5)), i.e. up to n = 854 for k = 30. M1 for all n, M2 for n ≤ 6k+40. | **All OK, 0 failures.** |
| Definition sanity (CP-SAT, 1 worker): GP(3,1) with 5 colours | **UNSAT** (6 colours: SAT), matching χ′_s(P(3,1)) = 6 |
| GP(n,k) for k = 1,2,3 and n up to 2k+11: 4-colourable iff n ≡ 0 (mod 4) and k odd | Matches Zhu–Shao Thm 2 in all 33 cases |
| Same graphs, 5 colours | SAT in every case |
| Negative controls: 3000 random colourings | All rejected |
| All 2556 single-colour mutants of certificate words (k = 1, 2, 3, 5) | 6 accepted (valid alternatives), **0 disagreements between M1 and M2** |

**This check also proves the "all n" claim by a second route, independent of Lemma 3's case analysis.**
1. Fix a residue, so B = W_b is fixed, and let x vary.
2. Once ax ≥ 8k + a, every cyclic window of 8k+1 letters of B·A^x is one of two kinds:
   - a factor of A^∞ that already occurs in the A-run of B·A^X, or
   - a window meeting B, whose content depends only on B and the first and last ≤ 8k letters of the A-run. Those
     letters are the same for all such x.
3. So the set of window contents is constant for x ≥ ⌈8k/a⌉ + 2.
4. My run goes at least to x = ⌈8k/a⌉ + 4 for every residue.
5. With the covering equivalence (Lemma 1 and its converse: "GP(n,k) star ⇔ all windows good" for n > 2k), the finite
   check settles every n.

The Lean-checked statements for k ≤ 12 and the computer-checked ones for 13 ≤ k ≤ 30 are therefore confirmed by an
independent implementation.

## Provenance notes (gaps to fix before anyone cites "Lean-checked")

1. **`logs/lean.log` holds only k ≤ 7, not "every Lean theorem" as the REPORT says.** A `run_all.sh` re-run was in
   progress during this audit: CertK8 was being elaborated at 00:29 on 12-19, and the log is overwritten on each run.
   The evidence for k = 8..12 is in `lean/k5_8.log`, `lean/k9_12.log` and `lean/k11_12.log`:
   - each shows `#print axioms` = [propext, Classical.choice, Quot.sound] for star_GP_8..12;
   - `k9_12.log` also shows an earlier **failed** CertK11 run ("maximum recursion depth"). It was later fixed by
     adding `maxRecDepth` (gen_lean.py and CertK11/12 were regenerated at 23:30, and `k11_12.log` at 23:54 is clean);
   - `StarGP.lean` was last modified at 23:02, before all the k = 8..12 runs, so they used the current lemma file.

   The coordinator's own Lean build should be treated as the authority for k = 8..12.
2. The certificate search (`make_cert.py`) is untrusted. That is fine, since every certificate is independently
   checked.
3. `lean4checker` was not run.

## (d) Literature and novelty

**Searched** (2026-12-19):
- arXiv API: "star edge" AND petersen; "star chromatic index"; "star edge coloring" AND cubic; "star edge-coloring";
  ti:"generalized Petersen" AND ti:star.
- zbMATH Open API: "star chromatic index generalized Petersen"; "star edge coloring Petersen"; "star edge coloring
  cubic"; "star chromatic index subcubic". zbMATH record 1459.05096 (Zhu–Shao) and its review.
- Web search: star edge colouring of GP(n,2); 2025–26 follow-ups.
- The DMGT full text of Zhu–Shao (doi:10.7151/dmgt.2195).

**Prior results relevant to the claimed range:**
- **Zhu–Shao 2021**:
  - Thm 2: χ′_s = 4 iff n ≡ 0 (mod 4) and k odd.
  - Thm 5: gcd ≥ 3, except gcd = 3, k ≠ 3, n/3 ≡ 1 (mod 3).
  - Lemma 6: gcd = 1, n even, k odd.
  - **Thm 7: P(n,1) for all n ≥ 5. So the result's T1 (k = 1) is already known and is not new.**
  - Thm 9: P(6m,2).
- **Omoomi–Vahid Dastjerdi, arXiv:2410.15024 (2024)**: gcd ≥ 3 completely; gcd = 2 for n ≡ 0 (mod 6), n ≡ 2 (mod 6)
  with t ≡ 2 (mod 3), and n ≡ 4 (mod 6) with t ≡ 1 (mod 3).
- **arXiv:2010.14349** (Star edge-coloring of some special graphs): χ′_st(P(3n,n)) = 5, which is a gcd ≥ 3 family.

**No hit** proves χ′_s(GP(n,2)) ≤ 5 for n odd or n ≡ 2 (mod 6), or settles gcd = 1 with n odd or k even, for any
fixed k. Newest topical hits:
- arXiv:2511.13140 (2025): cubic Halin graphs.
- Deng–Liu–Feng, Bull. Malays. Math. Sci. Soc. 48 (2025) no. 93, "Star edge coloring of outerplanar and cubic graphs:
  bounds and constructions". Its zbMATH keywords concern outerplanar, fan, list colouring and subcubic graphs. **Not
  read in full (paywalled).** It is the one residual novelty risk; someone should check whether it contains a GP(n,k)
  construction.
- A Bohrium aggregator page that a web search titled "star edge coloring of generalized Petersen graphs" points to
  arXiv:2305.05981, which is actually Sedlar–Škrekovski on normal 5-edge-colourings. It is irrelevant.

GitHub was not checked (the coordinator does that).

**Likely-new content:**
- k = 2: n odd, and n ≡ 2 (mod 6).
- For 3 ≤ k ≤ 30: every n with gcd(n,k) = 1 and (n odd or k even), plus the gcd = 2 cases outside 2410.15024 Thm 2.
- For each k ≤ 30, a uniform statement for all n.

**Already known:** k = 1 (Zhu–Shao Thm 7 + Lemma 6), and all gcd ≥ 3.

## (e) Verdict: SOUND WITH GAPS

**What is established:**

| Trust level | Statement |
|---|---|
| **Lean** (per the author's logs; pending the coordinator's rebuild; axioms standard) | For each k ∈ {1,…,12} and every n ≥ 2k+1 (n ≥ 4 for k = 1), GP(n,k) has a star 5-edge-colouring. Includes **χ′_s(GP(n,2)) ≤ 5 for all n ≥ 5.** |
| **Computer-assisted + human proof** (Lemmas 1–3 human-proved and Lean-checked generically; certificates checked by the author's two checkers and by my independent checker, which also gives the separate window-stabilisation argument) | The same for each k ∈ {13,…,30}. |
| **Combined with the literature** | The Zhu–Shao conjecture holds for every P(n,k) with min(k, n−k) ≤ 30 (k ≤ 12 Lean-backed). |

**Gaps:**
1. `logs/lean.log` does not on its own document k = 8..12 (see Provenance). A failed CertK11 attempt is in the logs.
   The Lean claim for k = 8..12 rests on `lean/k*_*.log` until rebuilt.
2. The k = 1 case is not new (Zhu–Shao Thm 7). The REPORT does not claim it as new but lists it in the theorem table;
   the write-up should credit Zhu–Shao.
3. The novelty of the k = 2 and gcd = 1/2 cases rests on the two papers above plus searches. Deng–Liu–Feng (2025) has
   not been read.
4. The full conjecture (all k) remains open. No uniform construction exists, so any headline must say "for each fixed
   k ≤ 30", not "the conjecture".
