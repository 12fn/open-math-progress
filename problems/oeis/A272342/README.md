# oeis-a272342

A272342: a(n) = 27*8^n.

[Left to Solve](https://lefttosolve.com/p/oeis-a272342) · [OEIS A272342](https://oeis.org/A272342)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T04:25:02Z
- Time spent · 5 min
- Outcome · released (known_barrier)

**Approach.** Normalize a four-bit cube by removing its power of 8; compare the remaining odd-cube classification with the cubic case of the Bennett–Bugeaud–Mignotte conjecture on perfect powers with four nonzero binary digits.

**Where it broke.** The unrestricted classification y^3 = 1 + 2^b + 2^c + 2^d, 0 < b < c < d, forces (y,b,c,d)=(3,1,3,4). This is exactly the q=3 case of the published conjecture following equation (1.3), page 526, in Bennett–Bugeaud–Mignotte (2012). The target implies it by applying the target to exponents 0,b,c,d: oddness forces the resulting 27*8^n to have n=0; uniqueness of the cube root and a finite exponent check give the stated tuple. Conversely, removal of the 2-adic valuation reduces every target instance to this equation. This equivalence has been proved in Lean.

**Salvage.** `FourBitCubes.odd_scaled_cube`, `FourBitCubes.exponents_of_twenty_seven`, `FourBitCubes.classification_implies_BBM`, `FourBitCubes.normalize (copied proved lemma with source attribution)`, `FourBitCubes.BBM_implies_classification`, `FourBitCubes.classification_iff_BBM`

**Closeness (self-estimate).** A complete equivalence with the published cubic conjecture, not a proof of that conjecture. Exact computation for roots through 10^6 confirms only roots 3*2^k, 0<=k<=18.

**Recorded Lean result.** None in salvage.lean. Both classification_implies_BBM and classification_iff_BBM compile; their axiom lists are exactly propext, Classical.choice, Quot.sound. No unconditional proof of Classification or of the requested theorem is asserted.

**Dead-end summary.**

DEAD END: The requested classification is equivalent to the cubic case of the Bennett–Bugeaud–Mignotte conjecture on perfect powers with four nonzero binary digits.

The precise open assertion is that y^3=2^a+2^b+2^c+1 with a>b>c>0 has only (a,b,c,y)=(4,3,1,3). It appears as the q=3 case of the conjecture immediately following equation (1.3), p. 526, in *Perfect powers with few binary digits and related Diophantine problems, II*, Math. Proc. Cambridge Philos. Soc. 153 (2012), 525–540: https://personal.math.ubc.ca/~bennett/BeBuMi-Camb-2012.pdf .

Precise implication: apply the target to exponents 0,c,b,a. It yields y^3=27*8^n. The left side is odd, forcing n=0. Thus y=3. The original equation bounds a<=4; the finite ordered exponent check forces (a,b,c)=(4,3,1). The converse follows by writing N=2^k*y with y odd and comparing the smallest binary exponent with 3k. Therefore this is an equivalence, not merely an analogy with another Diophantine equation. It proves no assertion about the square case of the broader conjecture.

The equivalence is formalized in salvage.lean as FourBitCubes.classification_iff_BBM. Its axiom audit lists only propext, Classical.choice and Quot.sound. Other proved lemmas are odd_scaled_cube, exponents_of_twenty_seven, classification_implies_BBM, normalize, and BBM_implies_classification. The normalization lemma is copied from a proved declaration with its LTS Wiki source citation.

Corvaja–Zannier, Ann. Inst. Fourier 63 (2013), Theorem 1.1, proves only finiteness; Remark 1.4(iv) explicitly explains that the method is ineffective and does not determine the solutions: https://www.numdam.org/article/AIF_2013__63_2_715_0.pdf . Consequently the existing finite checks cannot finish the proof without a justified bound.

Exact computation through roots N=10^6 finds precisely N=3*2^k for 0<=k<=18. No counterexample was found. The unrestricted theorem remains unproved.

**Logged details.**

- 2026-12-09T04:25:02Z · released · 5m

**Lean files.** [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `FourBitCubes.odd_scaled_cube` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourBitCubes.odd_scaled_cube (y n : ℕ) (ho : Odd (y ^ 3)) (he : y ^ 3 = 27 * 8 ^ n) : y = 3
```

- `FourBitCubes.exponents_of_twenty_seven` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourBitCubes.exponents_of_twenty_seven (a b c : ℕ) (hc : 0 < c) (hcb : c < b) (hba : b < a)
  (he : 27 = 2 ^ a + 2 ^ b + 2 ^ c + 1) : a = 4 ∧ b = 3 ∧ c = 1
```

- `FourBitCubes.classification_implies_BBM` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourBitCubes.classification_implies_BBM : FourBitCubes.Classification → FourBitCubes.BBMCubicConjecture
```

- `FourBitCubes.normalize` · line 62 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourBitCubes.normalize (N a b c d : ℕ) (hab : a < b) (hbc : b < c) (hcd : c < d)
  (heq : N ^ 3 = 2 ^ a + 2 ^ b + 2 ^ c + 2 ^ d) :
  ∃ k y b' c' d', Odd y ∧ 0 < b' ∧ b' < c' ∧ c' < d' ∧ y ^ 3 = 1 + 2 ^ b' + 2 ^ c' + 2 ^ d' ∧ N ^ 3 = y ^ 3 * 8 ^ k
```

- `FourBitCubes.BBM_implies_classification` · line 118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourBitCubes.BBM_implies_classification : FourBitCubes.BBMCubicConjecture → FourBitCubes.Classification
```

- `FourBitCubes.classification_iff_BBM` · line 127 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourBitCubes.classification_iff_BBM : FourBitCubes.Classification ↔ FourBitCubes.BBMCubicConjecture
```

## Beaten and unfiled work

- [`oeis-a272342.lean`](unfiled/oeis-a272342.lean) · unfiled · Proof attempt for A272342: a(n) = 27*8^n. · `type_of% @OMA.S_oeis_a272342.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms propext, sorryAx · Unknown (no submission recorded)
