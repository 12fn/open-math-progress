# oeis-a270488

A270488: Number of ordered ways to write n = x^2 + y*(y+1) + z*(z^2+1), where x, y and z are nonnegative integers.

[Left to Solve](https://lefttosolve.com/p/oeis-a270488) · [OEIS A270488](https://oeis.org/A270488)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-14T10:44:27Z
- Time spent · 5 min
- Outcome · released (known_barrier)

**Approach.** Restrict the positive-x assertion to 9t+5, express a scaled cubic plus a constant as two positive cubes, and cover all residue classes by adding two bounded powers.

**Where it broke.** The assertion PositiveX for n=9t+5 alone would resolve the mixed Waring problem for (2,2,3,3,6,11) unconditionally. Every N ≥ 43498917 + 42^6 + 63011844^11 would be a^2+b^2+c^3+d^3+s^6+r^11 with all six bases positive. Wooley, Corollary 1.6, gives this case subject to the weight 3/2 Ramanujan conjecture. The missing step is existence of the positive-x triple for every 9t+5.

**Salvage.** `A270488.nonzero_cubic`, `A270488.progression`, `A270488.idempotent_choice`, `A270488.shift_to_unit`, `A270488.unit_order_coprime`, `A270488.bounded_root`, `A270488.residue_cover`, `A270488.mixed_waring`, `A270488.waring_2233611`

**Closeness (self-estimate).** 0/100

**Recorded Lean result.** None. The implication is kernel-checked with propext, Classical.choice and Quot.sound. Its hypothesis is the third conjunct of the target.

**Dead-end summary.**

DEAD END: The positive-x clause alone implies an open case of the mixed Waring problem. Every sufficiently large N would be a sum of two squares, two cubes, a sixth power and an eleventh power of positive integers. This is the second formula of [Wooley, Corollary 1.6](https://arxiv.org/pdf/1212.6873#page=3) with 2k+1=11. The corollary assumes the Ramanujan conjecture for weight 3/2 cusp forms. For these two higher powers the parameter γ is (5/6)(10/11)=25/33, above the unconditional threshold 74/105 in Theorem 1.2.

Here is the implication. Apply the clause to n=9t+5. Then z cannot vanish since 4n+1=36t+21 is 3 modulo 9 and cannot be a sum of two squares. Expansion yields

    (2646x)² + (1323(2y+1))² + (63z+189)³ + (189z-21)³
      = 63011844t + 43498917.

All four bases are positive. Write M=63011844=4·3⁸·7⁴ and C=43498917. For N ≥ C+42⁶+M¹¹ choose 1 ≤ s ≤ 42, congruent modulo each p in {2,3,7} to 1 if p divides N-C and 0 otherwise. Then N-C-s⁶ is a unit modulo M. Since 11 is coprime to φ(M), some 1 ≤ r ≤ M satisfies r¹¹ ≡ N-C-s⁶ mod M. Thus N-C-s⁶-r¹¹=Mt for t ≥ 0, giving the claimed representation.

The Lean theorem A270488.waring_2233611 checks this implication. A270488.mixed_waring proves it for exponents (2,2,3,3,j,k) whenever j>0 and gcd(k,42)=1, even with the last two bases bounded by 42 and M. This includes arbitrarily large exponents such as j=k=101. The positive-x hypothesis remains unproved.

**Logged details.**

- 2026-12-14T10:44:27Z · released · 5m

**Lean files.** [`Check.lean`](lean/unverified/Check.lean), [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Check.lean`](lean/unverified/Check.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.ModEq.coprime_iff`

No named theorems or lemmas found.

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `A270488.nonzero_cubic` · line 10 · verified · axioms `Quot.sound`, `propext`

```lean
A270488.nonzero_cubic {x y z t : ℕ} (h : x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 9 * t + 5) : 0 < z
```

- `A270488.progression` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A270488.progression (h : A270488.PositiveX) (t : ℕ) :
  ∃ a b c d, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a ^ 2 + b ^ 2 + c ^ 3 + d ^ 3 = 63011844 * t + 43498917
```

- `A270488.idempotent_choice` · line 35 · verified · axioms `Quot.sound`, `propext`

```lean
A270488.idempotent_choice (v : ℕ) : ∃ s, 0 < s ∧ s ≤ 42 ∧ s * s ≡ s [MOD 42] ∧ (v % 42 + 42 - s).Coprime 42
```

- `A270488.shift_to_unit` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A270488.shift_to_unit {v j : ℕ} (hj : 0 < j) (hv : 42 ^ j ≤ v) : ∃ s, 0 < s ∧ s ≤ 42 ∧ (v - s ^ j).Coprime 63011844
```

- `A270488.unit_order_coprime` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A270488.unit_order_coprime {k : ℕ} (hk : k.Coprime 42) : (Nat.card (ZMod 63011844)ˣ).Coprime k
```

- `A270488.bounded_root` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A270488.bounded_root {v k : ℕ} (hk : k.Coprime 42) (hv : v.Coprime 63011844) :
  ∃ r, 0 < r ∧ r ≤ 63011844 ∧ r ^ k ≡ v [MOD 63011844]
```

- `A270488.residue_cover` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A270488.residue_cover {N j k : ℕ} (hj : 0 < j) (hk : k.Coprime 42) (hN : 43498917 + 42 ^ j + 63011844 ^ k ≤ N) :
  ∃ s r t, 0 < s ∧ s ≤ 42 ∧ 0 < r ∧ r ≤ 63011844 ∧ 63011844 * t + 43498917 + s ^ j + r ^ k = N
```

- `A270488.mixed_waring` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A270488.mixed_waring (h : A270488.PositiveX) {j k : ℕ} (hj : 0 < j) (hk : k.Coprime 42) (N : ℕ)
  (hN : 43498917 + 42 ^ j + 63011844 ^ k ≤ N) :
  ∃ a b c d s r,
    0 < a ∧
      0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < s ∧ 0 < r ∧ s ≤ 42 ∧ r ≤ 63011844 ∧ a ^ 2 + b ^ 2 + c ^ 3 + d ^ 3 + s ^ j + r ^ k = N
```

- `A270488.waring_2233611` · line 117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A270488.waring_2233611 (h : ∀ (n : ℕ), 2 < n → ∃ x y z, 0 < x ∧ x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = n) :
  ∃ N₀,
    ∀ (N : ℕ),
      N₀ ≤ N →
        ∃ a b c d s r,
          0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < s ∧ 0 < r ∧ a ^ 2 + b ^ 2 + c ^ 3 + d ^ 3 + s ^ 6 + r ^ 11 = N
```

## Beaten and unfiled work

- [`oeis-a270488.lean`](unfiled/oeis-a270488.lean) · unfiled · Proof attempt for A270488: Number of ordered ways to write n = x^2 + y*(y+1) + z*(z^2+1), where x, y and z are nonnegative integers. · `type_of% @OMA.S_oeis_a270488.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
