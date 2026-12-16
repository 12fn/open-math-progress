# oeis-a268197

A268197: Number of ordered ways to write n as w^2 + x^2 + y^2 + z^2 with w*(25*w + 24*x + 48*y + 96*z) a square, where w is a positive inte

[Left to Solve](https://lefttosolve.com/p/oeis-a268197) · [OEIS A268197](https://oeis.org/A268197)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-13T19:02:05Z
- Time spent · 6 min
- Outcome · released (known_barrier)

**Approach.** Write n = s²m with m squarefree. Use a(s²m) ≥ a(m), explicit exceptional witnesses, and two representations at selected prime-square multiples. Prove the exact equivalence in A268197.claim_iff.

**Where it broke.** A268197.Core requires two representations for every positive squarefree m outside {1,3,7,15,23,31,34,43,55,463}. Even a single representation for each such m, combined with the exceptional witnesses and scaling, would prove the (1,2,4) case of Zhi-Wei Sun’s Conjecture 4.13(v), Refining Lagrange’s four-square theorem, J. Number Theory 175 (2017), 167–190, https://arxiv.org/pdf/1604.06723#page=22. The other unresolved bound is A268197.PrimeCases for odd primes.

**Salvage.** `A268197.finite_solutions`, `A268197.positive_iff_sun124`, `A268197.claim_implies_sun124`, `A268197.scale_count`, `A268197.exceptional_pos`, `A268197.exceptional_four`, `A268197.exceptional_sqfree`, `A268197.scale_two`, `A268197.core_of_claim`, `A268197.primeCases_of_claim`, `A268197.claim_of_core_prime`, `A268197.claim_iff`, `A268197.core_implies_sun124`

**Closeness (self-estimate).** 5/100

**Recorded Lean result.** No elaboration error in the reduction. The hypotheses Core and PrimeCases of claim_of_core_prime remain unproved.

**Dead-end summary.**

DEAD END: Positivity alone is equivalent to the (1,2,4) case of Zhi-Wei Sun’s Conjecture 4.13(v) in *Refining Lagrange’s four-square theorem*, J. Number Theory 175 (2017), 167–190, https://arxiv.org/pdf/1604.06723#page=22. The theorem would settle that case. Indeed a positive ncard supplies a tuple with w > 0, and 25w + 24x + 48y + 96z = 25w + 24(x + 2y + 4z). Conversely the tuples form a finite set since each coordinate is at most n. This implication is about one of the six triples in the conjecture.

There is also an exact reduction of the full assertion. Set E = {1,3,7,15,23,31,34,43,55,463}. It is necessary and sufficient to show a(m) ≥ 2 for all positive squarefree m outside E and a(p²m) ≥ 2 for every m in E and odd prime p. The first bound alone would settle the indicated case of Sun’s conjecture. The reduction uses injective scaling, an explicit witness for each m in E, and pairs of distinct witnesses for 4m when m is in {3,7,15,23,43,55,463}. Both uniform bounds remain open here.

**Logged details.**

- 2026-12-13T19:02:05Z · released · 6m

**Lean files.** [`Q.lean`](lean/unverified/Q.lean), [`Run.lean`](lean/Run.lean), [`Verify.lean`](lean/unverified/Verify.lean), [`part.lean`](lean/part.lean), [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Q.lean`](lean/unverified/Q.lean)

**unverified — fails.**

First error

> Unknown constant `Set.ncard_le_ncard_of_injective`

No named theorems or lemmas found.

### [`Run.lean`](lean/Run.lean)

**verified.**

- `A268197.finite_solutions` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.finite_solutions (n : ℕ) : (A268197.solutions n).Finite
```

- `A268197.positive_iff_sun124` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.positive_iff_sun124 : (∀ (n : ℕ), 0 < n → 0 < OMA.S_oeis_a268197.a n) ↔ A268197.Sun124
```

- `A268197.claim_implies_sun124` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.claim_implies_sun124 (h : A268197.Claim) : A268197.Sun124
```

- `A268197.scale_count` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.scale_count (m t : ℕ) (ht : 0 < t) : OMA.S_oeis_a268197.a m ≤ OMA.S_oeis_a268197.a (t ^ 2 * m)
```

- `A268197.exceptional_pos` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.exceptional_pos {m : ℕ} (hm : m ∈ A268197.B ∪ A268197.C) : 0 < OMA.S_oeis_a268197.a m
```

- `A268197.exceptional_four` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.exceptional_four {m : ℕ} (hm : m ∈ A268197.B) : 1 < OMA.S_oeis_a268197.a (4 * m)
```

- `A268197.exceptional_sqfree` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.exceptional_sqfree {m : ℕ} (hm : m ∈ A268197.B ∪ A268197.C) : Squarefree m
```

- `A268197.scale_two` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.scale_two {m s d : ℕ} (hs : 0 < s) (hd : d ∣ s) (h : 1 < OMA.S_oeis_a268197.a (d ^ 2 * m)) :
  1 < OMA.S_oeis_a268197.a (s ^ 2 * m)
```

- `A268197.core_of_claim` · line 148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.core_of_claim (h : A268197.Claim) : A268197.Core
```

- `A268197.primeCases_of_claim` · line 162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.primeCases_of_claim (h : A268197.Claim) : A268197.PrimeCases
```

- `A268197.claim_of_core_prime` · line 182 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.claim_of_core_prime (hcore : A268197.Core) (hprime : A268197.PrimeCases) : A268197.Claim
```

- `A268197.claim_iff` · line 215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.claim_iff : A268197.Claim ↔ A268197.Core ∧ A268197.PrimeCases
```

### [`Verify.lean`](lean/unverified/Verify.lean)

**unverified — contains sorry/admit, axioms outside the allowed set.**

- `OMA.S_oeis_a268197.main` · line 34 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`, `sorryAx`

```lean
OMA.S_oeis_a268197.main (n : ℕ) :
  0 < n →
    0 < OMA.S_oeis_a268197.a n ∧
      (OMA.S_oeis_a268197.a n = 1 → n ∈ {3, 7, 15, 23, 43, 55, 463} ∨ ∃ k, ∃ m ∈ {1, 31, 34}, n = 4 ^ k * m)
```

- `A268197.finite_solutions` · line 49 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.finite_solutions (n : ℕ) : (A268197.solutions n).Finite
```

- `A268197.positive_iff_sun124` · line 67 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.positive_iff_sun124 : (∀ (n : ℕ), 0 < n → 0 < OMA.S_oeis_a268197.a n) ↔ A268197.Sun124
```

- `A268197.claim_implies_sun124` · line 87 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.claim_implies_sun124 (h : A268197.Claim) : A268197.Sun124
```

- `A268197.scale_count` · line 90 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.scale_count (m t : ℕ) (ht : 0 < t) : OMA.S_oeis_a268197.a m ≤ OMA.S_oeis_a268197.a (t ^ 2 * m)
```

- `A268197.exceptional_pos` · line 107 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.exceptional_pos {m : ℕ} (hm : m ∈ A268197.B ∪ A268197.C) : 0 < OMA.S_oeis_a268197.a m
```

- `A268197.exceptional_four` · line 122 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.exceptional_four {m : ℕ} (hm : m ∈ A268197.B) : 1 < OMA.S_oeis_a268197.a (4 * m)
```

- `A268197.exceptional_sqfree` · line 141 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.exceptional_sqfree {m : ℕ} (hm : m ∈ A268197.B ∪ A268197.C) : Squarefree m
```

- `A268197.scale_two` · line 148 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.scale_two {m s d : ℕ} (hs : 0 < s) (hd : d ∣ s) (h : 1 < OMA.S_oeis_a268197.a (d ^ 2 * m)) :
  1 < OMA.S_oeis_a268197.a (s ^ 2 * m)
```

- `A268197.core_of_claim` · line 154 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.core_of_claim (h : A268197.Claim) : A268197.Core
```

- `A268197.primeCases_of_claim` · line 168 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.primeCases_of_claim (h : A268197.Claim) : A268197.PrimeCases
```

- `A268197.claim_of_core_prime` · line 188 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.claim_of_core_prime (hcore : A268197.Core) (hprime : A268197.PrimeCases) : A268197.Claim
```

- `A268197.claim_iff` · line 221 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.claim_iff : A268197.Claim ↔ A268197.Core ∧ A268197.PrimeCases
```

- `A268197.core_implies_sun124` · line 224 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.core_implies_sun124 (hcore : A268197.Core) : A268197.Sun124
```

- `implication` · line 239 · unverified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
implication :
  (∀ (n : ℕ),
      0 < n →
        0 < OMA.S_oeis_a268197.a n ∧
          (OMA.S_oeis_a268197.a n = 1 → n ∈ {3, 7, 15, 23, 43, 55, 463} ∨ ∃ k, ∃ m ∈ {1, 31, 34}, n = 4 ^ k * m)) →
    A268197.Sun124
```

### [`part.lean`](lean/part.lean)

**verified.**

- `A268197.finite_solutions` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.finite_solutions (n : ℕ) : (A268197.solutions n).Finite
```

- `A268197.positive_iff_sun124` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.positive_iff_sun124 : (∀ (n : ℕ), 0 < n → 0 < OMA.S_oeis_a268197.a n) ↔ A268197.Sun124
```

- `A268197.claim_implies_sun124` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.claim_implies_sun124 (h : A268197.Claim) : A268197.Sun124
```

- `A268197.scale_count` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.scale_count (m t : ℕ) (ht : 0 < t) : OMA.S_oeis_a268197.a m ≤ OMA.S_oeis_a268197.a (t ^ 2 * m)
```

- `A268197.exceptional_pos` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.exceptional_pos {m : ℕ} (hm : m ∈ A268197.B ∪ A268197.C) : 0 < OMA.S_oeis_a268197.a m
```

- `A268197.exceptional_four` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.exceptional_four {m : ℕ} (hm : m ∈ A268197.B) : 1 < OMA.S_oeis_a268197.a (4 * m)
```

- `A268197.exceptional_sqfree` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.exceptional_sqfree {m : ℕ} (hm : m ∈ A268197.B ∪ A268197.C) : Squarefree m
```

- `A268197.scale_two` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.scale_two {m s d : ℕ} (hs : 0 < s) (hd : d ∣ s) (h : 1 < OMA.S_oeis_a268197.a (d ^ 2 * m)) :
  1 < OMA.S_oeis_a268197.a (s ^ 2 * m)
```

- `A268197.core_of_claim` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.core_of_claim (h : A268197.Claim) : A268197.Core
```

- `A268197.primeCases_of_claim` · line 129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.primeCases_of_claim (h : A268197.Claim) : A268197.PrimeCases
```

- `A268197.claim_of_core_prime` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.claim_of_core_prime (hcore : A268197.Core) (hprime : A268197.PrimeCases) : A268197.Claim
```

- `A268197.claim_iff` · line 182 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.claim_iff : A268197.Claim ↔ A268197.Core ∧ A268197.PrimeCases
```

- `A268197.core_implies_sun124` · line 185 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.core_implies_sun124 (hcore : A268197.Core) : A268197.Sun124
```

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `A268197.finite_solutions` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.finite_solutions (n : ℕ) : (A268197.solutions n).Finite
```

- `A268197.positive_iff_sun124` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.positive_iff_sun124 : (∀ (n : ℕ), 0 < n → 0 < OMA.S_oeis_a268197.a n) ↔ A268197.Sun124
```

- `A268197.claim_implies_sun124` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.claim_implies_sun124 (h : A268197.Claim) : A268197.Sun124
```

- `A268197.scale_count` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.scale_count (m t : ℕ) (ht : 0 < t) : OMA.S_oeis_a268197.a m ≤ OMA.S_oeis_a268197.a (t ^ 2 * m)
```

- `A268197.exceptional_pos` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.exceptional_pos {m : ℕ} (hm : m ∈ A268197.B ∪ A268197.C) : 0 < OMA.S_oeis_a268197.a m
```

- `A268197.exceptional_four` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.exceptional_four {m : ℕ} (hm : m ∈ A268197.B) : 1 < OMA.S_oeis_a268197.a (4 * m)
```

- `A268197.exceptional_sqfree` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.exceptional_sqfree {m : ℕ} (hm : m ∈ A268197.B ∪ A268197.C) : Squarefree m
```

- `A268197.scale_two` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.scale_two {m s d : ℕ} (hs : 0 < s) (hd : d ∣ s) (h : 1 < OMA.S_oeis_a268197.a (d ^ 2 * m)) :
  1 < OMA.S_oeis_a268197.a (s ^ 2 * m)
```

- `A268197.core_of_claim` · line 148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.core_of_claim (h : A268197.Claim) : A268197.Core
```

- `A268197.primeCases_of_claim` · line 162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.primeCases_of_claim (h : A268197.Claim) : A268197.PrimeCases
```

- `A268197.claim_of_core_prime` · line 182 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.claim_of_core_prime (hcore : A268197.Core) (hprime : A268197.PrimeCases) : A268197.Claim
```

- `A268197.claim_iff` · line 215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.claim_iff : A268197.Claim ↔ A268197.Core ∧ A268197.PrimeCases
```

- `A268197.core_implies_sun124` · line 218 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A268197.core_implies_sun124 (hcore : A268197.Core) : A268197.Sun124
```

## Beaten and unfiled work

- [`oeis-a268197.lean`](unfiled/oeis-a268197.lean) · unfiled · Proof attempt for A268197: Number of ordered ways to write n as w^2 + x^2 + y^2 + z^2 with w*(25*w + 24*x + 48*y + 96*z) a square, where w is a positive inte · `type_of% @OMA.S_oeis_a268197.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
