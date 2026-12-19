# Referee audit: antimagic (Lau–Shiu, arXiv:2410.17674, Conjecture 4.1)

Referee: adversarial audit, 2026-12-19. Result folder (read-only): the parent folder.
My own code: this folder (`mycheck.py`, `my3col.py`, `split_232.out`).

## Verdict: SOUND (with minor presentation gaps)

What is established, by trust level:

| Claim | Trust level after audit |
|---|---|
| R1: 2(3P₂ ∨ O₂) has no local antimagic labelling with ≤ 3 distinct vertex sums | Lean statement read and faithful (kernel build is the coordinator's job; I did not build). Human proof re-derived line by line: correct. Independent CP-SAT (my own generic model, no structural assumption, exhaustive case split on the colour index of x₀ in each copy): see §3. |
| R2: χ_la(2(3P₂ ∨ O₂)) = 4 | Lower bound R1. Upper bound: `lab/k4_2_3_2.json` re-verified by my own checker (4 sums: 41, 49, 73, 106). |
| R3 (Thm B): a even, b odd, m = b ⇒ no ≤3-colouring | Human proof, checked line by line: correct. Refutes Conj. 4.1 for **every** r, s ≥ 1 at m = 2s+1. |
| R4 (Thm C) and R5 (a = 2, 1 ≤ m ≤ b) | Human proof, checked line by line: correct, including the inequality for a = 2. |
| R6 ((4,3,2),(6,3,2),(8,3,2),(4,5,4)) | Computer only, uncertified (their filter + CP-SAT INFEASIBLE without proof log). Not re-run by me. Treat as evidence. |
| R7 (3-colourings for (2,3,4), (2,3,5), (2,2,2), (3,3,2)) | Re-verified by my checker. So the conjecture is true in some cases (m > b); the refutation is partial, as the report says. |
| R8 | A guess. Correctly labelled open. |

## (a) Faithfulness

- Paper text (arXiv v1, §4): "Conjecture 4.1. For r, s ≥ 1 and m ≥ 2, χla(2r((2s+1)P2 ∨ Om)) = 3." I also pulled
  the published version (Utilitas Math. 124 (2025) 189–206, DOI 10.61091/um124-12, publisher HTML): Conjecture 4.1
  is word-for-word the same, so the refutation targets the current published statement.
- Graph: the paper's §1 defines V(aP₂ ∨ O_m), E = {u_i x_j, v_i x_j, u_i v_i}; mG is m disjoint copies. The Lean
  `adjB` + `p.1 = q.1` encodes exactly 2 disjoint copies of 3P₂ ∨ O₂; 30 edges (decide). Correct.
- Definition: bijection E → {1..q}, adjacent vertices have different sums, χ_la = min number of distinct sums. The
  Lean `IsLocalAntimagic` (BijOn onto Icc 1 |E| + adjacent sums differ) and `(univ.image vsum).card ≤ 3` match.
  The paper's definition says "connected graph", but the paper itself applies χ_la to disconnected a(bP₂ ∨ O_m),
  so using the same definition for the disjoint union is the faithful reading.
- "≤ 3 colours impossible" plus an explicit 4-colouring gives χ_la = 4 ≠ 3, a genuine counterexample.
- Parameter range: r = s = 1, m = 2 is inside "r, s ≥ 1, m ≥ 2". Thm B gives m = 2s+1 ≥ 3, also inside.
  R5 gives r = 1 and 2 ≤ m ≤ 2s+1 for every s.

## (b) Human proofs, line by line

- Setup: the triangle u₁v₁x₁ forces exactly 3 colours in every copy; every x_j gets the third colour t ("type");
  {f⁺(u_i), f⁺(v_i)} = {t', t''}. Correct (x_j ~ u₁, v₁; u_i ~ x₁, v_i).
- (E1) Sp = m·t: each spoke meets exactly one x_j and the x_j are independent. Correct.
- (E2) b·t' = P + (spokes at t'-vertices): exactly one endpoint of every path edge has colour t'. Correct.
  Hence 2P = bT − (b+m)t and S = (bT + (m−b)t)/2. Algebra checked.
- Lemma 0: all copies the same type ⇒ aS = Q, S = b(2m+1)(q+1)/2 with q = ab(2m+1) even ⇒ S not an integer. Correct.
- Thm B (m = b): b(T − 2t) even and b odd ⇒ T even; abT/2 = Q ⇒ T = (2b+1)(q+1), odd. Correct. Needs only a even,
  b odd; no type case split. This one argument already kills Conj. 4.1 for every r, s (at m = 2s+1).
- Thm C: (★) P₁ + P₂ = (b−m)(A+B) + C₁ + C₂ re-derived. Bounds: 4bm spokes ⇒ m(A+B) ≥ 2bm(4bm+1);
  2bm C-spokes ⇒ C₁+C₂ ≥ bm(2bm+1); 2b path edges ⇒ P₁+P₂ ≤ b(2q−2b+1). With b − m > 0 the contradiction follows.
  Correct. Cor. (a = 2): LHS ≥ 8bm + 2 + 2bm² + m > 8bm + 2b + 1 for m ≥ 1. Correct.
- Hand proof of the smallest case (used for Lean): re-derived; correct.
- No gap found in the human mathematics.

## (c) Independent recomputation

- `mycheck.py`: fresh checker that rebuilds a(bP₂ ∨ O_m) from the definition and checks the bijection, edge-set
  equality and adjacent-sum distinctness. All six labelling files pass:
  k4_2_3_2 → sums {41, 49, 73, 106} (4 colours); k4_2_3_3 → 4 colours; c_2_3_4, c_2_3_5, v_2_2_2, v_3_3_2 → 3 colours.
- `my3col.py`: my own CP-SAT model with **no structural assumption** (AllDifferent labels, vertex-sum variables, three
  ordered colour values c₀ ≤ c₁ ≤ c₂, each vertex's sum equals one of them, adjacent sums differ, plus the redundant
  identity Σ sums = 2Q). Sanity: it finds 3-colourings of 2(2P₂ ∨ O₂) and 3P₂ ∨ O₂ instantly.
  For 2(3P₂ ∨ O₂) I split exhaustively on the colour index (0, 1, 2) of x₀ in each copy; by swapping the two copies
  only 00, 01, 02, 11, 12, 22 are needed. Results (`split_232.out`, 1 worker each):
  00, 01, 02, 11, 12 INFEASIBLE in 0.2–4.9 s (10 and 20 too, as a symmetry sanity check). Case 22 (x₀ of
  both copies carries the largest colour value) was **UNKNOWN after 600 s** with the purely generic model. That is the
  same-type case, which dies only by a global parity argument, as the report says. Re-run with two implied
  constraints, each a one-line consequence of adjacency: (i) all x_j of a copy share x₀'s colour index, and (ii)
  s(u_i) + s(v_i) = the sum of the other two colour values. Result: INFEASIBLE in 0.2 s
  (`split_232_case22_implied.out`). The same implied mode is not over-constrained: it finds 3-colourings of
  3P₂ ∨ O₂ and of 2(2P₂ ∨ O₂) under every admissible split.
  So the computation independently confirms R1, with one caveat: the hardest case leans on two trivially valid
  implied identities rather than on the bare model. The parity step itself is found by the solver.
- Not re-run: R6 (their filter / CP-SAT). It stays computer-only, uncertified.

## (d) Literature and novelty (what I searched)

- arXiv API: `abs:"local antimagic"` and `ti:"local antimagic"` (37 hits, newest 2612.16288, 2026-12-10). Downloaded
  and grepped every 2026 hit (2612.16288, 2612.15117, 2610.22808, 2610.22783, 2610.14486, 2608.12817, 2602.01562)
  plus 2408.06703 and 2608.17334 for "2410.17674", "special families … II", "P2 ∨ O", "Conjecture 4.1",
  "(2s+1)P". Nothing addresses a(bP₂ ∨ O_m) with a even, b odd; the citing papers only list the paper among works
  on χ_la = 3.
- zbMATH Open API `ti:"local antimagic"` (55 records), including "Complete solutions on local antimagic chromatic
  number of three families of disconnected graphs" (Chan–Lau–Shiu 2025: stars, paths, cycles; not this family) and
  "three disjoint cycles" (JCMCC 2026). No hit.
- Semantic Scholar citations of arXiv:2410.17674: 2610.22808, 2608.17334, 2608.12817, 2408.06703. None touches the
  conjecture.
- Published version (Util. Math. 124, 2025): conjecture unchanged; no erratum found.
- Not searched: Google Scholar directly (no scraping), GitHub (coordinator's job).
- Conclusion: no prior proof or disproof found. Likely new.

## Gaps and nits (none affects soundness)

1. REPORT.md §6 still contains the literal `CPSAT_RESULTS_PLACEHOLDER`: the labellings are not printed in the
   report as §2 promises. The JSON files exist and verify, but fill §6 before any write-up.
2. R6 rests on an uncertified program; it should be labelled "computational evidence" in any paper, or backed by
   a proof-logged solver / a Lean `decide` on the atom filter.
3. The Lean file proves only the instance (2,3,2). Thms B and C are short enough to formalise generically; worth
   doing because Thm B alone gives the infinite refutation and is the headline.
4. The report says the literature check was not redone; I have now done it (above), with no hits.
5. Presentation: say explicitly that the paper's definition is stated for connected graphs but the paper applies it
   to disjoint unions, so the counterexample uses the authors' own convention.
