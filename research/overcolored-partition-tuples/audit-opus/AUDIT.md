# Adversarial audit (Opus): Thejitha–Fathima Conjecture 7.1 proof

**Verdict: SOUND.** I found no fatal or fixable mathematical error. The remaining issues are about exposition and scope. The proof is a genuine all-n argument, because the finite checks are exact polynomial identities and not prefix checks of the sequence. I re-derived every step by hand and re-verified each one in my own code, which imports nothing from the authors' files. The Lean development also builds and checks.

## 1. Statement transcription
I read the paper from the arXiv PDF of v4 (audit-opus/paper.pdf, paper.txt). Conjecture 7.1 is on printed page 29. It reads: for (r,s,k) ∈ {(5,2,2),(4,4,5),(1,2,2),(3,1,6),(4,1,5)}, b̄^k_{r,s}(25n+10) ≡ 0 (mod 5), and for {(5,3,2),(4,5,5),(1,3,2),(4,1,9)}, b̄^k_{r,s}(25n+20) ≡ 0 (mod 5), for all n ≥ 0. README.md matches this exactly, including the tuple order. Equation (1.2) is Σ b̄^k_{r,s}(n) q^n = f2^{(3s−2r)k} / (f1^{2sk} f4^{(s−r)k}), where r counts the even-part colours and s the odd-part colours. Equation (1) in proof.md and `B` in Series.lean are the same series once the exponents are rearranged.

## 2. Independent numerics (combin.py, congr.py, ser.py)
- **Combinatorial model.** I enumerated the objects explicitly: partitions, a colour for each part (s colours for odd parts, r for even), and an optional overline on the first occurrence of each distinct coloured part. I then took k-fold tuples.
  - This reproduces the paper's example b̄_{1,2}(2) = 10. Note that the paper's printed list shows only 9 objects; 1₁+1₂ is missing, which is a typo in the paper.
  - It equals (1.2) exactly for n ≤ 11 for all nine triples.
  - A fully explicit tuple enumeration also agrees for n ≤ 4 on three triples.
  - At n = 10 every group-1 count is ≡ 0 and every group-2 count is nonzero mod 5, which is a natural control.
- **Mod-5 engine.** The fast engine uses Frobenius splitting of eta powers and Kronecker-packed products. I validated it against exact integer expansion through q^300 for all nine triples.
- **Congruences up to N = 500000** (log in congr_500000.log). There are 20000 values of n per progression:
  - All nine conjectured progressions: 9 × 20000 = 180000 coefficients, **0 nonzero**.
  - Both extra progressions (25n+15 and 25n+5): another 180000 coefficients, **0 nonzero**.
  - **Controls are nonzero.** For example, in group 1 the 25n+0 / 25n+5 / 25n+20 classes have 2988 / 5173 / 5173 nonzero coefficients for (5,2,2). In group 2 the 25n+10 class has 6603 nonzero for (5,3,2). For each non-k=5 triple, the zero classes mod 25 are exactly the claimed pair and nothing else.
  - For the k=5 rows (2, 5, 7) the series is supported on multiples of 5, as Frobenius predicts. Even so, the classes 25n+5 / 25n+20 (rows 2, 5) and 25n+10 / 25n+15 (row 7) are nonzero, so those tests are not vacuous either.

## 3. Line-by-line check of proof.md
All of these I verified by hand, and numerically mod 5 through q^2000 in proofcheck.py unless stated otherwise.
- **§1, equation (2).** a = f1²/f2 and Ea = f2²/f4 give B = a^{−sk}(Ea)^{(s−r)k} = a^{−rk}u^{(s−r)k}. Correct.
- **§1, extraction identity.** H − D⁴H = (U₅H)⁵ holds because i⁴ ≡ 1 mod 5 exactly when 5 ∤ i, and H⁵ = H(q⁵) in characteristic 5. Correct.
  - Since F − D⁴F = (U₅F)⁵ always, the equation F − D⁴F = G⁵ alone already forces G = U₅F, through injectivity of q ↦ q⁵. The hypothesis D³G = cDG is not needed for that step; it is used afterwards.
  - The shift by V²⁵ is valid because D is a derivation and D(V^{5j}) = 0.
  - The support conclusion follows from (i³ − ci)k_i = 0. For c = 1, i³ − i is nonzero at i ≡ 2, 3, giving 25n+10 and 25n+15. For c = −1, i³ + i = i(i²+1) is nonzero at i ≡ 1, 4, giving 25n+5 and 25n+20. Correct.
- **§2.** The lattice proof of aC = (Ea)² and a² + C² = 2(EC)² is correct (odd i+j cancels; the (x+y, x−y) bijection handles the rest). From these, C = au², and (EC)² = a²u²E(u⁴) gives (4). Correct.
- **§3, equation (5).** With v² = (1+x)²/(4x), using 1/4 ≡ 4 and 1/16 ≡ 1, I get u⁸P(v²) = 1 − x² + x⁴. I expanded this by hand. The argument that a series fixed by E is constant is correct.
- **§3, equation (6).** The logarithmic derivative gives 2L + 8EL = 4xL/(1+x), which is ⇔ 4(1+x)EL = (x−1)L mod 5. M = 2a⁴(z−1) satisfies (6) through 4xEz = (1+x)². The order argument 2h = h+1 is valid because 1+x has unit constant term (2) and x−1 has linear coefficient 8 ≡ 3 ≠ 0. Correct.
- **§3, equation (7).** Dz = 8zM = a⁴z(z−1). Differentiating (5) gives Da = 2a¹³z(z−1)(1−2z), and Du = 2a¹²u(z−1)P(z). Correct.
- **§4, the operator T.** I re-derived T_{i,h} from scratch, writing Dz = a¹²P(z)z(z−1) by (5) and using the identity 2·8 ≡ 1. My T matches theirs.
  - The reduction of F − D⁴F = G⁵ to (8a) uses a^{−48} = P⁶, a^{5t−m−48} = P^v and u^{5d−b} = z^w. The reduction of D³G = cDG to (8b) uses a^{−24} = P³. Both are correct.
  - v and w are nonnegative integers in every row. All shift equations m + rk = 25j and b + rk = sk + 25ℓ hold.
- **§4, identities (8).** My own polynomial code verifies both identities for all nine rows, with degrees ≤ 12 and ≤ 10. Separately, at the series level, B = FV²⁵, F − D⁴F = G⁵, D³G = cDG and U₅B = GV⁵ all hold through q^2000.
  - Negative controls: changing the witness α in row 1 or row 9, or flipping c in row 6, is rejected.
- **Appendix (finite Gauss telescoping).** The recurrences and the endpoint J_{N+1} = 0 check out. The limiting argument with N ≥ 2n is valid, since k > n gives q^{k²} beyond degree n. I checked H_N E(W_N) = W_N² exactly over Z for N = 0…8.
- **Coverage.** All nine cases are covered for every n ≥ 0, including n = 0. Nothing in the argument is checked only finitely while being claimed for all n.

## 4. What the tooling verifies
- **check.py.** Checks the same identities in F₅[a,u] modulo the invariant a⁸u¹⁶ → 1 − a⁸ + a⁸u⁸, using (7) as the derivative rule. Rerun: PASS.
- **paper_check.py.** Checks the univariate identities (8). Rerun: PASS.
- **Shared assumption of the two checkers.** Both take (5) and (7) as given, so neither one independently establishes the theta facts.
- **mutate.py.** I did not run it, because it writes a temporary directory outside audit-opus. I only reviewed it: it is a reasonable corruption test.
- **Lean.** I copied the sources to audit-opus/leancopy and built them with `-j1 -M 5000` to stay inside the RAM limit. All 8 modules build in about 66 seconds.
  - `OC.conjecture71` and `OC.reflected` depend only on [propext, Classical.choice, Quot.sound].
  - The corrupted row-1 witness is rejected.
  - I found no `sorry`, `native_decide`, `axiom` or `extern`.
  - The definitions are faithful to the paper: `euler` = f1, `B` is (1.2) with nonnegative exponents, `bbar` takes integer coefficients, and the congruence is taken in ℤ mod 5. `A` is the signed theta series and `U` = EA·A⁻¹.
  - Lean proves the theta facts, Gauss's identity, the invariant and the derivative laws itself; it does not assume them.

## 5. Issues
| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | lean/faithfulness.md, README.md | exposition | Lean formalizes (1.2), not the combinatorial count. That bridge rests on the short argument in proof.md §1, which I re-derived, and on my enumeration through n ≤ 11. The authors acknowledge this. |
| 2 | proof.md §1 | exposition | The text says "(3) ⇒ G = U₅F", but only the first equation of (3) is used for that step. Correct, just slightly misleading. |
| 3 | lean/run, check.sh | exposition/repro | `-M 7500` exceeds a 6 GB budget; it builds fine at 5000. check.sh and mutate.py write inside the project tree (lean/.build, a tempdir). |
| 4 | proof.md §4 | exposition | The phrase "constant g has degree 0" in the degree-bound sentence is terse. The degree bounds themselves are verified. |

I did not audit PRIOR_WORK.md's novelty claims. I only note that rows 2, 5 and 7 (k = 5) do reduce via Frobenius to statements about b̄¹ at 5n+2 / 5n+4, as stated.

Scripts: ser.py, combin.py, congr.py, proofcheck.py. Logs: congr_500000.log, proofcheck.log, leancopy/check.out.
