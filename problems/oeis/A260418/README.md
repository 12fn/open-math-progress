# oeis-a260418

A260418: Number of ways to write 12*n+5 as 4*x^4 + 4*y^2 + z^2, where x is a nonnegative integer, and y and z are positive integers.

[Left to Solve](https://lefttosolve.com/p/oeis-a260418) · [OEIS A260418](https://oeis.org/A260418)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-13T07:19:42Z
- Time spent · 5 min
- Outcome · released (known_barrier)

**Approach.** Deduce the odd-exponent cases of the mixed Waring problem in Friedlander and Wooley, On Waring's problem: two squares and three biquadrates, Corollary 1.2 (https://arxiv.org/pdf/1211.1823#page=2), from the first conjunct alone.

**Where it broke.** The missing assertion is uniform positivity of a(n). Even on the subfamily with 7 dividing 12n+5 exactly once, it would imply that for each odd k and every N ≥ 20 + 2·4704^4 + 4704^k, N is a sum of two positive squares, three positive fourth powers and a positive kth power. This would give the odd-k family of the conditional Corollary 1.2 unconditionally, including arbitrarily large odd k.

**Salvage.** `OMA.S_oeis_a260418.fifth_odd`, `OMA.S_oeis_a260418.odd_power_inverse`, `OMA.S_oeis_a260418.choose48`, `OMA.S_oeis_a260418.choose49`, `OMA.S_oeis_a260418.lift_pair`, `OMA.S_oeis_a260418.select_shifts`, `OMA.S_oeis_a260418.seven_sq`, `OMA.S_oeis_a260418.extract_positive`, `OMA.S_oeis_a260418.odd_mixed_waring`

**Closeness (self-estimate).** 0/100

**Recorded Lean result.** None in the implication. The hypothesis h : ∀ n : ℕ, 0 < a n of odd_mixed_waring is the first unproved conjunct.

**Dead-end summary.**

DEAD END: Positivity of A260418 alone implies the odd-exponent cases of the mixed Waring problem in Friedlander and Wooley, [Corollary 1.2](https://arxiv.org/pdf/1211.1823#page=2). Their result assumes Riemann hypotheses for quadratic characters and the Elliott–Halberstam conjecture.

For any odd k and N ≥ 20 + 2·4704⁴ + 4704ᵏ, choose positive U,V,W ≤ 4704 so R = N − U⁴ − V⁴ − Wᵏ is 20 modulo 48 and divisible by 7 exactly once. Modulo 48 choose V = 2 and U = 1 or 2 to make r = N − 20 − U⁴ − V⁴ odd. Then W = rᵏ works since r⁵ ≡ r and k² ≡ 1 modulo 4 in the exponent. Modulo 49 the values u⁴ + v⁴ + w with 0 ≤ u,v ≤ 4 and w ∈ {0,1} give at least two distinct lifts of every class modulo 7. Choose one congruent to N modulo 7 that differs from N modulo 49. Combine the choices by the Chinese remainder theorem.

Now R = 4(12n+5). Positivity gives R = (4y)² + (2z)² + (2x)⁴ with y,z positive. If x = 0, divisibility by 7 would force both square bases to be multiples of 7, contradicting 49 ∤ R. Thus N is a sum of two squares, three fourth powers and a kth power with every base positive, for all sufficiently large N without congruence restrictions.

The Lean theorem OMA.S_oeis_a260418.odd_mixed_waring checks this implication. The uniform positivity hypothesis remains open.

**Logged details.**

- 2026-12-13T07:19:42Z · released · 5m

**Lean files.** [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `OMA.S_oeis_a260418.fifth_odd` · line 9 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a260418.fifth_odd (x : ℕ) (hx : x % 2 = 1) : x ^ 5 ≡ x [MOD 48]
```

- `OMA.S_oeis_a260418.odd_power_inverse` · line 15 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a260418.odd_power_inverse (x k : ℕ) (hx : x % 2 = 1) (hk : Odd k) : (x ^ k) ^ k ≡ x [MOD 48]
```

- `OMA.S_oeis_a260418.choose48` · line 29 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a260418.choose48 (N k : ℕ) (hk : Odd k) : ∃ u v w, 20 + (u ^ 4 + v ^ 4 + w ^ k) ≡ N [MOD 48]
```

- `OMA.S_oeis_a260418.choose49` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a260418.choose49 (N k : ℕ) (hk : Odd k) :
  ∃ u v w, u ^ 4 + v ^ 4 + w ^ k ≡ N [MOD 7] ∧ ¬u ^ 4 + v ^ 4 + w ^ k ≡ N [MOD 49]
```

- `OMA.S_oeis_a260418.lift_pair` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a260418.lift_pair (a b : ℕ) : ∃ c, 0 < c ∧ c ≤ 4704 ∧ c ≡ a [MOD 48] ∧ c ≡ b [MOD 49]
```

- `OMA.S_oeis_a260418.select_shifts` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a260418.select_shifts (N k : ℕ) (hk : Odd k) (hN : 20 + 2 * 4704 ^ 4 + 4704 ^ k ≤ N) :
  ∃ u v w n,
    0 < u ∧
      0 < v ∧ 0 < w ∧ N = 4 * (12 * n + 5) + (u ^ 4 + v ^ 4 + w ^ k) ∧ 7 ∣ 4 * (12 * n + 5) ∧ ¬49 ∣ 4 * (12 * n + 5)
```

- `OMA.S_oeis_a260418.seven_sq` · line 90 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a260418.seven_sq (a b : ℕ) (h : 7 ∣ a ^ 2 + b ^ 2) : 49 ∣ a ^ 2 + b ^ 2
```

- `OMA.S_oeis_a260418.extract_positive` · line 100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a260418.extract_positive {n : ℕ} (h : 0 < OMA.S_oeis_a260418.a n) (hd : 7 ∣ 4 * (12 * n + 5))
  (hnd : ¬49 ∣ 4 * (12 * n + 5)) : ∃ A B C, 0 < A ∧ 0 < B ∧ 0 < C ∧ 4 * (12 * n + 5) = A ^ 2 + B ^ 2 + C ^ 4
```

- `OMA.S_oeis_a260418.odd_mixed_waring` · line 117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a260418.odd_mixed_waring (h : ∀ (n : ℕ), 0 < OMA.S_oeis_a260418.a n) (k : ℕ) (hk : Odd k) (N : ℕ)
  (hN : 20 + 2 * 4704 ^ 4 + 4704 ^ k ≤ N) :
  ∃ A B C U V W, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < U ∧ 0 < V ∧ 0 < W ∧ N = A ^ 2 + B ^ 2 + C ^ 4 + U ^ 4 + V ^ 4 + W ^ k
```

## Beaten and unfiled work

- [`oeis-a260418.lean`](unfiled/oeis-a260418.lean) · unfiled · Proof attempt for A260418: Number of ways to write 12*n+5 as 4*x^4 + 4*y^2 + z^2, where x is a nonnegative integer, and y and z are positive integers. · `type_of% @OMA.S_oeis_a260418.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
