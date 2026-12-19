# Referee audit (Opus): proof of Alanazi–Saikia Conjecture 7.2

**Verdict: SOUND.** I found no fatal or substantive gap. The remaining issues are exposition, plus
places where `check.py` labels a check wrongly or leaves a step to the paper argument. I checked
each of those steps independently (exact or 7-adic computation below), and none of them fails.
"Sound" means a referee could accept it, not that it is formally verified: the modular-forms part
(eta-quotient transformation laws, cusp expansions of U_4/U_7, Riemann–Roch) is still a paper
argument, as README.md says.

Scripts in this directory are mine and import nothing from the audited files. (`solve.py` reads
`../certificate.json` read-only, only to assert that I typed the witness correctly.)

| file | what it does | output |
|---|---|---|
| `counts.py` | P(N) three ways: brute-force enumeration of overpartitions (N<=22), the combinatorial product exactly (N<=8242), and my own eta-product derivation mod 7^12 via Kronecker substitution (N<=115248), all cross-checked | `counts.txt`, `counts.log` |
| `modular.py` | Newman/Ligozat checks of every eta quotient, all order tables, the level-8 identities and (6), (7) and (8), all exact over Z | `modular.txt` |
| `solve.py` | (16) at infinity, an independent 7-adic re-solve of the witness, transition matrices for a=0,1,2, mod-7 rank of the J principal-part matrices up to h=88, and the U^2G basis expansion | `solve.txt`, `solve.log` |

## 1. Statement and generating function

- The statement matches the arXiv v1 PDF, p. 24, verbatim. The paper's own remark there also
  checks out: P(1371) ≡ 196 (mod 343), so 7^k fails at k=3. I reproduce this value.
- I derived the generating function myself. The restriction "7-regular" gives the factor
  prod_{7∤j} 1/(1-q^j) = f7/f1. The rule "overlined parts are 4-regular" gives the factor
  prod_{7∤j, 4∤j}(1+q^j) = (f2 f4/(f1 f8)) / (f14 f28/(f7 f56)). Together:
  sum P(n) q^n = f2 f4 f7^2 f56 / (f1^2 f8 f14 f28), so F = q·(that) = [-2,1,1,-1,2,-1,-1,1].
  This is exactly proof.md line 24. I checked it against the brute-force enumeration (N<=22) and
  the factor-by-factor product (N<=300 exactly).

## 2. Numerical results (own code)

Each line gives the exponent claimed by the conjecture (`mod 7^e`), the range of n tested, the
number of failures, and the smallest 7-adic valuation found (`min v7`).

| k | claimed 7^e | n tested | failures | min v7 over tested n | sharp? |
|---|---|---|---|---|---|
| 1 | 7^1 | 0..4115 | 0 | 1 (at n=0; 214 of the first 294 n have v7 = 1) | yes |
| 2 | 7^2 | 0..587 | 0 | 2 (n=0) | yes |
| 3 | 7^2 | 0..83 | 0 | 2 (n=0; P(1371) ≡ 196 mod 343) | yes |
| 4 | 7^3 | 0..11 | 0 | 3 (n=0) | yes |
| 5 | 7^3 | 0 | 0 | 3 (n=0) | yes |

The ranges k=1..3 up to N=8242 use exact integers. Larger N use residues mod 7^12, which agree
with the exact values on the overlap. The modulus 7^{1+floor(k/2)} is attained at n=0 for every
k=1..5, so the next power fails and the conjecture is sharp. A control progression (N=196s+3) has
v7 = 0 for most s.

## 3. Line-by-line check of proof.md

### Section 1 (modularity, level, cusps): OK
- F: weight 0. The Newman sums are Σd r_d = 24 and Σ(224/d) r_d = -264, so F is modular at level
  224 and fails at 56 and 112. ∏d^{r_d} = 7, so the character is (7/·), conductor 28. My Ligozat
  orders at level 224 equal the table at line 54 exactly.
- The character is trivial on every cusp stabilizer of Γ0(56): for 1/c the stabilizer generator
  has lower-right entry 1+cw, and 28 | c·w_56(c) at all 8 cusps. Also χ(-1)=1. Checked.
- The U_4 bounds (line 65): I re-derived the c=1 and c=7 columns by hand from (3), giving -11 and
  -1. For the constant-term argument at label 7, all eta steps at c=14 and c=28 (level 224) are
  even and at least 2. So the exponents there are odd and there is never a constant term. Correct.
- The U_7 branch structure (line 70) and (4) are correct. Numerical support: every overdetermined
  system in §5 below, which writes U B_{a,i} in blocks ≤ 14+7a, was consistent. That is what (4)
  predicts.
- (5): the j=0 term gives (Wf)(7z)/7, and the other terms go to cusps j/7 where f is holomorphic.
  Correct. For f=G only orders ≥ 9 are needed, and those are covered.
- The genus of X0(56) is 5 (8 cusps, index 96, no elliptic points). Checked.

### Section 2 (level-8 coordinate): OK, all identities verified exactly over Z to q^400
- T_1..T_8 are weight 1 with character (-1/·) and simple zeros at labels 1,2,4,8. Checked.
- T2/T = 1+8x, T4/T = 1+4x, and (6) Dx = T^2·x(1+8x)(1+4x): exact to q^400.
- E6/T^6 = 1 - 480x - 26496x^2 - 458752x^3 - 3538944x^4 - 12582912x^5 - 16777216x^6 exactly.
  Mod 7 this is [1,3,6,0,4,1,6], which is (7). The x^6 coefficient is -2^24, a 7-unit, so deg E = 6.

### Section 3 (blocks): OK
- All six [r_i]: Newman sums ≡ 0 (24) at level 56, and ∏d^{r_d} = 7·(square), so the character is
  χ. Z has trivial character and orders (-6,0,0,0,6,0,0,0). My Ligozat tables equal the C'/A'
  table at lines 139–144. Σ ord2·r = 2e_i and Σ ord7·r = 3 for all i, so J_{a,i} is exactly the
  reversed eta quotient with no scalar (line 153). Checked.
- B_{a,i} ∈ V(14+6a): A' ≥ 1 and C'_2,C'_4,C'_8 ≥ 0, and the pole at label 1 is ≤ 14+6a. Checked.
- (8): both reductions verified as q-series mod 7 for a=0,1,2, all i, to q^300 (and J leading
  exponents equal -9-deg). The determinants 640 and 8 are not ≡ 0 mod 7, which matches the
  checker.
- Riemann–Roch: deg div(B_{0,1}) = 0, deg D = M-4 > 8 = 2g-2, so dim V(M) = M-8 = 6(h+1). Correct.
- **Growth with k.** The spanning claim is made for every h, not just h=11. The mod-7 independence
  argument (consecutive degree windows [6j, 6j+5] of E^j P_i or R^j Q_i) works uniformly in h.
  Numerical support: the J principal-part matrix on orders 9..14+6h has full rank mod 7 for h =
  11, 28 and 88 (sizes 72, 174, 534). Unit pivots also existed at infinity for every solve below
  (h ≤ 88). So the basis really spans at every stage, and the expansion of U^kG is always finite.

### Section 4, (10)/(11): OK
- U(H^7K) = H·U(K), U(DK)=0, and (11) are correct over F_7. For the m ≡ 6 case,
  U(Dx/x) = Dx/x mod 7 is correct.
- With s = ceil(a/7): the degree bound gives deg H ≤ floor((42s-6a-1)/7) ≤ 6s-1 (since a ≥ 1), and
  T^{1+6s}E^r = T^{7+6(s-1-r)}. So the image lies in blocks ≤ s-1 ≤ a-1. Correct.

### Section 5, (12)–(15): OK
- (12): the normalization 7^{3/2+b} becomes 7^{a+1-b} after multiplying by 7^{5/2+a}. Re-derived;
  correct.
- (13) follows from the invertibility of the J matrix over Z_(7).
- (14): J(7z) ≡ J^7 = L^{-63} Q^7 R^{7a} = L^{-9} R^{9+7a} Q^7. So the image lies in blocks
  ≥ 9+7a, which gives v(u_{b,j}) ≥ b-a for b < 9+7a (stronger than the v ≥ 2 at b=a+2 that the
  proof uses).
- (15), case by case: b<a uses integrality; b=a and b=a+1 use (10); b=a+2 uses (14);
  b ≥ a+3 uses (13), since 2(b-a-1) ≥ b-a+1 ⇔ b-a ≥ 3. Complete.
- **Computed transition matrices** (all i, 7-adic precision 7^30):
  - a=0, blocks 0..14: min_v by b = [1,1,2,3,4,5,6,7,8,8,9,10,11,12,13]
  - a=1, blocks 0..21: [0,1,2,3,4,5,6,7,7,8,…,19]
  - a=2, blocks 0..28: [0,1,2,3,4,5,6,7,7,…,25]

  There are no violations of (10), (15), or v ≥ b-a for b<9+7a. The minimum slack 2v-(b-a+1) is
  0 for a=0,1, so (15) is tight and cannot be weakened.

### Section 6, (16)–(17) and the conclusion: OK
- (16), checked independently at infinity rather than at the cusp zero: UG and (1/8)Σ7^a c B agree
  exactly for q^0..q^294 against directly computed counts. Since UG and the right side both lie
  in V(80), agreement past q^80 already forces equality. This bypasses the "pp WG = ¼ pp W_224F"
  and "orders ≥ 9" steps entirely.
- Independent re-solve: solving for UG's coordinates 7-adically from q^1..q^100 reproduces
  7^a c_{a,i}/8 mod 7^30 exactly.
- Base case: c_{0,·} and c_{1,·} are all ≡ 0 mod 7, and for a ≥ 2, 2a ≥ 2+a. My block valuations
  satisfy 2v ≥ 2+a everywhere.
- Induction: 2v ≥ (k+1+a)+(b-a+1) = k+2+b. Correct. Finite sums preserve the bound. Not circular:
  (15) is proved for each single U B_{a,i}, independently of k.
- Parity and floor: min over a ≥ 0 of ceil((k+1+a)/2) = ceil((k+1)/2) = 1+floor(k/2) for both
  parities (k=1→1, 2→2, 3→2, 4→3). Integral B coefficients give coefficientwise divisibility.
  Correct for every k.
- k=2, checked directly: U^2G was expanded in blocks 0..88 from counts mod 7^30.
  The system was consistent with unit pivots. There were no violations of 2v(d^(2)_b) ≥ 3+b. The block
  minima are [2,2,3,4,5,6,7,8,9,9,10,…], and every coefficient with b ≥ 31 is ≡ 0 mod 7^30.
  186 coefficients (b ≥ 58) would need more than 30 digits to confirm the bound fully, but all
  of them are ≡ 0 mod 7^30, which is consistent with it.

## 4. Does check.py verify exactly the finite hypotheses used?

Mostly yes: curve data, cusp characters, the source vector and level-224 orders, the U_4 bounds
and label-7 constant term, the U_7 branches, the T rows and their divisors, (7) through q^6
(enough, by the degree-6 argument), Z and the basis rows, the exponent identities behind (8),
both determinants, all 72 principal coefficients against 2q^{-77}-2q^{-49}, and the starting
valuations. Gaps, none fatal:

| # | location | severity | issue |
|---|---|---|---|
| 1 | check.py:134 | exposition / fixable | `require([r[0] for r in tame]==[4,-4,0,0], "linear coefficients")` checks the η_1 exponents of the T rows, not the linear coefficients behind T2/T = 1+8x, T4/T = 1+4x. These identities and (6), Dx = T^2 S(x), are never machine-checked, yet P_i, S and (8) depend on them. I verified them exactly to q^400 (modular.py). |
| 2 | check.py (absent) | fixable | Two things are inferred from the determinants plus the degree argument but never computed: mod-7 independence of the B family at infinity, and invertibility of the J matrix for general h. The inference is valid. I confirmed it computationally for h ≤ 88. |
| 3 | check.py:189 | exposition | The comparison series is hard-coded as 2q^{-77}∏f_{7·224/d}^{r_d}. Its correctness rests on the paper argument in §1/§6 (pp WG = ¼ pp W_224 F and the "orders ≥ 9" restriction). The checker cannot detect an error there. My independent check of (16) at infinity covers it. |
| 4 | check.py:196 | exposition | The "direct audit" compares only 24 coefficients. That is fine as a normalization check, but it would be cheap to go past the Sturm-type bound of 80, which would make (16) independent of the cusp-zero argument. |

## 5. Issues in proof.md (all non-fatal)

| # | location | severity | issue |
|---|---|---|---|
| A | proof.md:81 | exposition | "With f=G the same equality holds for pole orders ≥ 2". The proof never justifies that G's other branches near j/7 have at most a simple pole in the right local parameter. It is true (G has order ≥ -1 at label 7 and scale 1), but needs one more line. Not needed if (16) is checked at infinity past q^80. |
| B | proof.md:70 | exposition | "including label 7 by the constant-term observation and integrality". The argument that only exponents in 7Z survive and that the exponent-0 coefficient of UG comes only from constant terms of G should be spelled out. |
| C | proof.md:179–185 | exposition | V(M) is defined with "constants allowed at labels 2,4,8". The R–R divisor only imposes holomorphy there. Consistent, but it is worth saying that B_{a,i} have orders ≥ 0 (C' ≥ 0) at those labels. |
| D | proof.md:35 | exposition | The cited eta-quotient criterion is Gordon–Hughes / Newman / Ligozat. The "Savitt Theorem 1.1" link at arXiv 2507.16225 was not checked. Standard references would do. |
| E | proof.md:269 | exposition | "valuation at least 1+⌈a/2⌉" holds for k=1 coefficients, but (17) is the statement actually used. Fine. |
| F | proof.md:194 | exposition | Rationality of u_{b,j} follows because the B's have rational expansions and the space has a rational basis. Implicit but standard. |

There are no fatal issues and no circularity. Base cases are checked by exact arithmetic. The
finite check (72 principal coefficients on a 72-dimensional space) covers exactly what (16) needs,
and (16) is the only finite input. Everything for k ≥ 2 is uniform theory.

## 6. Residual trust

The analytic facts (eta transformation and Ligozat, expansions of U_m at cusps, Fricke action,
Riemann–Roch) are standard and are applied correctly as far as I can tell. My numerics test their
consequences heavily: (16) to q^294, transition matrices for a ≤ 2 consistent with the predicted
spaces, J/B ranks up to h=88, and congruences up to k=5. None of this is a formal proof of the
modular part. The Lean development is conditional on `ModularInput`, as stated.
