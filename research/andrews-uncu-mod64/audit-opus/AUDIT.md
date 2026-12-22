# Adversarial audit (Opus): Andrews–Uncu EO_u, Conjectures 6.1–6.3

Target: `../proof.md`, `../README.md`, `../checks/`, `../lean/`, `../verify.sh`, `../PRIOR.md`.
Source: Baruah, Das, Saikia and Sarma, arXiv:2609.37920v1 (I read pp. 1–3 and 15–16 and the
bibliography), and Andrews, "Integer partitions with even parts below odd parts and the mock
theta functions" (georgeandrews1.github.io/pdf/323.pdf, pp. 1–4 and refs). I did not read `audit-astra/`.

## Verdict: **SOUND** for the generating-function definition (1.3), with small exposition gaps only

I found no fatal or fixable mathematical error. The identification EO_u(2t) = [x^t] ∏(1+x^s)^2 is
correct for the object the paper actually studies. I checked every step of §§1–5 by hand,
and §6 at the level of the cited standard theorems. Numerics found zero failures in about
1.9 M instances, and controls with p ≡ 1 (mod 4) fail heavily, so the test is not vacuous. An exact
integer test of the analytic input (the Lean hypothesis `ExactBound`) passes for 17 values of m,
composites included, out to column 768. That is 16× the 48-column bound the proof relies on.

The caveat is about definitions, not the proof. The prose definition in the paper (abstract and
the sentence after (1.3)) gives a different function. Under that reading, all three conjectures
are false. The prover already says so, and I confirm it.

## 1. The definition (the critical point)

* **Where the definition comes from.** The paper cites [Unc18] = "Ali Kemal Uncu, *Counting on
  4-decorated Ferrers diagrams*, privately communicated, 2018". The original combinatorial definition
  was **never published**. The only published anchor is Andrews (2018), p. 3: "Ali Uncu [18] has
  treated a different subset of the partitions enumerated by EO(n). For those partitions, the generating
  function is (q^2;q^4)_∞^{-2}." That equals f4^2/f2^2 = (−q^2;q^2)^2_∞, which is the paper's (1.3).
* **Series check** (`defs.py`). I computed the series as 1/∏(1−q^{4s−2})^2, a different product from
  the prover's. It agrees with [x^t]∏(1+x^s)^2 at q^{2t} for every t ≤ 4000, and it vanishes at every odd n < 8000.
  So EO_u(odd) = 0 under (1.3). This is irrelevant to the conjectures anyway, since every argument in them is even:
  (p^{2k+2}−1)/6 = 2·(p^{2k+2}−1)/12.
* **Literal prose** L(n): partitions with each even part below each odd part and no repeated even part.
  I enumerated these by brute force over all partitions. Sanity check: brute-force EO(n) matches
  Andrews' 1/((1−q)(q^2;q^2)) for n ≤ 30, and EO(8) = 12 as Andrews states.
  L ≠ series already at n = 1, since L(odd) ≠ 0. At even n they first differ at n = 12 (21 vs 22).
  I also get L(20) = 87, L(22) = 118 and L(42) = 1768, matching the prover's counterexamples.
* **What the paper actually means.** The paper's own *proved* theorems hold for the series and fail for L.
  Thm 5.2 says EO_u(98n+22) ≡ 0 (mod 64), but L(22) ≡ 54 and L(36) ≡ 11. For (1.5) mod 2, L fails
  at 3 of 8 tested points. For Cor 3.1 mod 16 at p = 5, L gives residues 15, 1, 10, 2. The proofs in the paper also
  start from (3.2), which is the series. So the series is the operative definition, and the prose
  "no repeated even parts" is a mis-description in the source paper. The audited proof uses the right object.

## 2. Numerical tests (own code: `conj.c` → `conj.out`)

I computed A(t) mod 2^32 for t ≤ 4·10^6 from A(x)·φ(−x) = E(x^2), and cross-checked it exactly against a direct
product DP for t ≤ 4000.

| p | 6.2 k=0 (all r) | 6.2 k=1 | 6.3 k=1 | 6.3 k=2 | failures |
|---|---|---|---|---|---|
| 7  | 489,796 | 9,996 | 81,633 | 1,666 | 0 |
| 11 | 330,578 | 2,731 | 33,058 | 274 | 0 |
| 19 | 199,444 | 551 | 11,081 | 31 | 0 |
| 23 | 166,350 | 312 | 7,562 | 15 | 0 |
| 31 | 124,867 | 127 | 4,163 | 5 | 0 |
| 43 | 90,856 | 45 | 2,164 | 2 | 0 |

* 6.1 (p = 11, mod 16, k = 0 and 1): 333,309 instances tested, 0 failures.
* Total for 6.2 and 6.3: **1,557,307 instances tested, 0 failures.**
* Controls with p ≡ 1 (mod 4) (5, 13, 17, 29): thousands to hundreds of thousands of failures each, so the
  test has teeth. Mod 128 the statement fails (p = 7: 2,153 of 12,000 entries are nonzero), so mod 64 is the right modulus.
* `exact_expansion.py` (outputs `exact_expansion.out` and `exact_expansion_768.out`) works exactly over ℤ with no modulus.
  For m ∈ {7, 11, 19, 23, 31, 35, 43, 47, 59, 71, 83, 95, 107, 119, 131, 143, 155}, fitting G_m = Σ c_j P_j
  from the four columns j ≤ 48 reproduces D(m,n) **exactly for every n ≤ 768**. Every c_j ≡ 0 (mod 64),
  every row has C(m,n) ≡ 0 (mod 64), and b ≡ a (mod 64) holds on 9,900+ coefficients. Control: replacing d^15 with d^13 breaks
  the identity at 60 columns. This is an independent numerical confirmation of the unformalized step (§§2–3, `ExactBound`).

## 3. Line-by-line review of proof.md

| § | Claim | Checked |
|---|---|---|
| 1 | H = η^62/η(2z)^30 = q^{1/12} f1^62/f2^30. The weight is 16. H/(q^{1/12}f2^2/f1^2) = φ(−q)^32, and since φ(−q) ≡ 1 (mod 2), five squarings give ≡ 1 (mod 64). So b ≡ a (mod 64). | Correct (2→4→8→16→32→64). |
| 1 | Support: for m prime to 6, C(m,n) = 0 unless n ≡ m (mod 12). | Correct (d^2 ≡ 1 and m^{-1} ≡ m mod 12). |
| 2 | H^12 = Δ^31/Δ(2z)^15 has weight 192, is on Γ0(2) with trivial character, and has orders 1 and 47. So H\|γ = ν(γ)H with ν a character and ν^12 = 1. | Correct. |
| 2 | ν is trivial on K (12\|b, 24\|c), using F = H(12z) at level 288. The criterion sums are 24 and 1128, the product 2^34·3^32 is a square, and the weight is 16. The conjugation (a, b/12; 12c, d) is right. | Correct. |
| 2 | G_m with representatives (a, 12b; 0, d) and normalization m^7 gives coefficients D(m,n) = Σ t^15 b(mn/t^2). | Recomputed: m^15 d^{−15} = a^15. Correct. |
| 2 | G_m\|γ = ν(γ)^m G_m. For T: γ′ = T^x with x ≡ a·d^{−1} ≡ m (mod 12). For U: a′ is odd (the first column contains a+24b, which is odd), c′a′ = 2d, c′/2 ≡ m e′ (mod 12), and 12 \| β. So γ′U^{−m} ∈ K. Γ0(2) = ⟨T, U, −I⟩. | Every congruence redone by hand. Correct. |
| 3 | P_j = η^{64−2j}η(2z)^{2j−32} has weight 16, q-order j/12, and P_j^12 has orders j and 48−j. P_j/H^m has criterion sums 2(j−m) and 96(1−m)−2(j−m), both ≡ 0 (mod 24), an even 2-exponent, and weight 16(1−m), which is even. So P_j has multiplier ν^m. | Correct. See gap E1. |
| 3 | R = G_m − Σc_jP_j. Then R^12 has order ≥ 49 (in fact ≥ 55). B = η(2z)^16/η^8 has weight 4, orders (1, 0) and no zeros. R^12/B^48 is weight 0, holomorphic on X_0(2) and zero at ∞, so R = 0. | Correct. Consistent with dim M_192(Γ0(2)) = 49. |
| 3 | 64 \| the four leading D values ⇒ 64 \| c_j ⇒ 64 \| D everywhere ⇒ 64 \| C everywhere. | Correct (leading coefficients are 1, P_j is integral). |
| 4 | The 8 rows m ≤ 48 (7, 11, 19, 23, 31, 35, 43, 47) vanish through column 48. Then symmetry plus (4) twice gives every m ≡ 7, 11 (mod 12). | Correct, and not circular. I spot-checked the diagonal table (e.g. 7^15 ≡ 55, a(49) = A(4) = 9, a(121) = 93 ≡ 29). |
| 5 | a(pt) ≡ 0 for p∤t. a(p^2t) ≡ −p^15 a(t) ≡ λ_p a(t), using (p+1)^3 = pλ_p + 1 and 4 \| p+1. | Correct. |
| 5 | 6.3: t = 12n+1. 6.2: u = p(12n+1)+12r is prime to p, and the index identity holds. 6.1 is the case p = 11, reduced mod 16. | Index algebra checked. Every p ≡ 3 (mod 4), p > 3 is ≡ 7 or 11 (mod 12), so all p, all k ≥ 0, all n ≥ 0 and all 1 ≤ r ≤ p−1 are covered. |
| 6 | Alternative proof: F is a cusp form of weight 16 on Γ0(288). T_m with (m, 6) = 1 gives coefficients D(m,n). Sturm bound (16/12)·576 = 768, applied iteratively mod 2, six times. | Correct use of standard theorems. The bound is right. |
| 7 | Literal counterexamples. | Independently reproduced (`defs.py`). |
| 8 | Derivation from Tang (2025) and prior-art claims. | **Not verified.** I did not read Tang. This section is optional: neither proof route uses it. |

There is no unjustified mod-2^k lifting. The lift is a single exact congruence of series, and the
Hecke/vanishing argument is carried out over ℤ (route 1) or by iterating Sturm mod 2 (route 2).

## 4. Issues

| ID | Location | Severity | Issue |
|---|---|---|---|
| D1 | Source paper, abstract and p. 2 after (1.3); README.md "Definition conflict" | exposition (source paper) | The prose definition is not (1.3), and Uncu's actual definition is unpublished. The results are theorems about the series (1.3) = Andrews' (q^2;q^4)^{-2}. README.md handles this correctly. A reader must not take "all three fail for the literal description" as a disproof: the paper's own proved Thm 5.2 fails under that reading too, which shows the prose reading is not the intended one. README.md could add this one-line argument; it is stronger than "earlier literature supports". |
| E1 | proof.md §2–3, eta-quotient criterion | exposition | The criterion is invoked for P_j/H^m, which has negative weight 16(1−m) and is non-holomorphic in the sense of having poles at cusps. Source Lemma 2.2 is stated for forms. The transformation law for eta quotients holds for any integer exponents and weight (it is a multiplier computation), so the step is valid. It should cite the transformation law itself, e.g. Gordon–Hughes–Newman as a multiplier statement, rather than "the criterion for modular forms". |
| E2 | proof.md §3, "order at ∞ at least 49" | exposition | It is actually ≥ 55 because of the support. Harmless. |
| E3 | proof.md §6, "prime-modulus Sturm theorem … permits primes dividing the level" | exposition | Correct, but the exact statement used should be quoted: Sturm for M_k(Γ0(N)) with ℤ-coefficients, modulo a prime p, with p allowed to divide N. |
| V1 | verify.sh / checks/ | exposition (scope) | The checks verify only the finite data. check_small verifies the 8×48 square from a direct product with 193 exact coefficients. check_large verifies 49,153 residues via the theta identity, which uniquely determines them, and the 128×768 rows. check_literal covers the counterexamples. Nothing in verify.sh verifies §2–3 or §6 (the modular input). Lean proves 6.1–6.3 **conditional on `ExactBound`**, which is exactly the analytic step. This is disclosed honestly in README.md and lean/faithfulness.md. The Lean statements of 6.1–6.3 match the paper (I read them). The mutation tests are shallow (they only test certificate tampering), but that is not a soundness issue. |
| V2 | checks/check_small.py, Tang triples | exposition | This only checks c_p ≡ A((p^2−1)/12) and c_p ≡ −p^15 (mod 64) for the quoted triples. It does not verify the content of Tang's theorem. The quoted claim that 6.1 is "already known mod 1024" rests on the prover's reading of Tang, which I did not check. |
| P1 | PRIOR.md | n/a | The novelty and prior-art claims were not audited. |

No fatal or fixable issues were found.

## 5. Re-runs

* The prover's `check_small.py`, `check_large.py` and `check_literal.py` all PASS (`their_checkers.out`). I did not re-run Lean.
* Scripts and outputs in this directory: `defs.py`/`defs.out`, `conj.c`/`conj.out`/`A_prefix.txt`,
  `exact_expansion.py`/`exact_expansion*.out`. Note that in `defs.out` the label "(5.x) p=7" on the
  last test should read "Cor 3.1, p=5, EO_u(50n+10r+4) mod 16".
