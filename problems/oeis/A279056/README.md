# oeis-a279056

A279056: Number of ways to write n as w^2 + x^2 + y^2 + z^2 with w a positive integer and x,y,z nonnegative integers such that x^3 + 4*y*z*

[Left to Solve](https://lefttosolve.com/p/oeis-a279056) · [OEIS A279056](https://oeis.org/A279056)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-14T11:44:45Z
- Time spent · 10 min
- Outcome · released (known_barrier)

**Approach.** Use x=t² with z=0 or z=t² to obtain the forms a²+b²+c t⁴ for c in {1,2}. Lift at each prime power and combine by the Chinese remainder theorem. Compare the full target to Sun's four-square conjecture.

**Where it broke.** LocalForm n c m for all positive m does not imply TwoForms n. For n=79·16^k the congruences are solvable for a single choice of c at every modulus, but neither form represents n. The full cubic still works for these inputs. A uniform exact construction outside these families is missing.

**Salvage.** `CubicRepresentation.quartic`, `CubicRepresentation.equal_pair`, `CubicRepresentation.difference`, `CubicRepresentation.digit`, `CubicRepresentation.lift_square`, `CubicRepresentation.seed_two`, `CubicRepresentation.local_two`, `CubicRepresentation.seed_odd`, `CubicRepresentation.local_odd`, `CubicRepresentation.local_mul`, `CubicRepresentation.local_all`, `CubicRepresentation.arbitrarily_large`, `CubicRepresentation.valuation_criterion`, `CubicRepresentation.twoForms_descent`, `CubicRepresentation.not_twoForms_79`, `CubicRepresentation.quartic_exceptions`, `CubicRepresentation.sun_iff`

**Closeness (self-estimate).** 8/100

**Dead-end summary.**

DEAD END: The target is equivalent to the middle polynomial case of Zhi-Wei Sun's four-square Conjecture 4.10(iii), [Refining Lagrange's four-square theorem, p. 21](https://arxiv.org/pdf/1604.06723#page=21). For each positive integer N apply the target to N.toNat, cast the four coordinates into the integers and take the absolute value of the square root. This yields the required positive w, nonnegative x,y,z and nonnegative r with N=w²+x²+y²+z² and x³+4yz(y−z)=r². The reverse implication uses nonnegativity to convert the coordinates back to naturals. The equivalence is proved in CubicRepresentation.sun_iff. It concerns one of the three polynomials.

The identities F(t²,b,0)=(t³)² and F(t²,b,t²)=(t(2b−t²))² give the forms a²+b²+c t⁴ with c=1,2. For every n there is a choice of c that works modulo every positive modulus. Lift solutions separately at the prime powers, starting modulo 32 after removing factors of 16, and combine the coordinates by the Chinese remainder theorem. This gives arbitrarily large represented integers in each arithmetic progression.

These two forms cannot prove the integral statement even for all sufficiently large n. Neither represents 79, and divisibility of a²+b²+c t⁴ by 16 forces 4∣a, 4∣b and 2∣t. Thus both forms miss every 79·16ᵏ, although 4ᵏ(7,1,5,2) gives an actual representation with root 11·8ᵏ. The missing step is a construction giving exact equality for every input outside the quartic families.

**Logged details.**

- 2026-12-14T11:44:45Z · released · 10m

**Lean files.** [`All.lean`](lean/All.lean), [`Check.lean`](lean/unverified/Check.lean), [`Local.lean`](lean/Local.lean), [`Test.lean`](lean/unverified/Test.lean), [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`All.lean`](lean/All.lean)

**verified.**

- `CubicRepresentation.quartic` · line 9 · verified · axioms `Quot.sound`, `propext`

```lean
CubicRepresentation.quartic {a c : ℕ} (ha : 0 < a) (hc : c = 1 ∨ c = 2) (b t : ℕ) :
  CubicRepresentation.Represents (a ^ 2 + b ^ 2 + c * t ^ 4)
```

- `CubicRepresentation.equal_pair` · line 15 · verified · axioms `propext`

```lean
CubicRepresentation.equal_pair {a : ℕ} (ha : 0 < a) (b t : ℕ) :
  CubicRepresentation.Represents (a ^ 2 + 2 * b ^ 2 + t ^ 4)
```

- `CubicRepresentation.difference` · line 19 · verified · axioms `propext`

```lean
CubicRepresentation.difference {a : ℕ} (ha : 0 < a) (b t : ℕ) :
  CubicRepresentation.Represents (a ^ 2 + t ^ 4 + (b + t ^ 2) ^ 2 + b ^ 2)
```

- `CubicRepresentation.digit` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.digit {p u : ℕ} (hp : Nat.Prime p) (hu : ¬p ∣ u) (k : ℤ) : ∃ d, ↑p ∣ k - ↑(u * d)
```

- `CubicRepresentation.lift_square` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.lift_square {p a B n g q u : ℕ} (hp : Nat.Prime p) (ha : 2 * a = g * u) (hu : ¬p ∣ u)
  (hq : g * p ∣ q) (h : a ^ 2 + B ≡ n [MOD g * q]) (k : ℕ) : ∃ x, x ^ 2 + B ≡ n [MOD g * q * p ^ k]
```

- `CubicRepresentation.seed_two` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.seed_two (n : ℕ) (hn : ¬16 ∣ n) :
  ∃ c a b t g u,
    (c = 1 ∨ c = 2) ∧
      2 * a = g * u ∧ ¬2 ∣ u ∧ g * 2 ∣ 32 / g ∧ g * (32 / g) = 32 ∧ a ^ 2 + (b ^ 2 + c * t ^ 4) ≡ n [MOD 32]
```

- `CubicRepresentation.local_two` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.local_two (n : ℕ) (hn : ¬16 ∣ n) :
  ∃ c, (c = 1 ∨ c = 2) ∧ ∀ (k : ℕ), CubicRepresentation.LocalForm n c (2 ^ k)
```

- `CubicRepresentation.seed_odd` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.seed_odd (n c p : ℕ) (hp : Nat.Prime p) (h2 : p ≠ 2) (hc : c = 1 ∨ c = 2) :
  ∃ a b t, ¬p ∣ a ∧ a ^ 2 + (b ^ 2 + c * t ^ 4) ≡ n [MOD p]
```

- `CubicRepresentation.local_odd` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.local_odd (n c p k : ℕ) (hp : Nat.Prime p) (h2 : p ≠ 2) (hc : c = 1 ∨ c = 2) :
  CubicRepresentation.LocalForm n c (p ^ k)
```

- `CubicRepresentation.local_mul` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.local_mul {n c u v : ℕ} (h : u.Coprime v) (hu : CubicRepresentation.LocalForm n c u)
  (hv : CubicRepresentation.LocalForm n c v) : CubicRepresentation.LocalForm n c (u * v)
```

- `CubicRepresentation.local_all` · line 156 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.local_all (n : ℕ) : ∃ c, (c = 1 ∨ c = 2) ∧ ∀ (m : ℕ), 0 < m → CubicRepresentation.LocalForm n c m
```

- `CubicRepresentation.arbitrarily_large` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.arbitrarily_large (n m B : ℕ) (hm : 0 < m) :
  ∃ N, B < N ∧ N ≡ n [MOD m] ∧ CubicRepresentation.Represents N
```

- `CubicRepresentation.valuation_criterion` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.valuation_criterion {n c t : ℕ} (hc : c = 1 ∨ c = 2) (ht : c * t ^ 4 < n)
  (h : ∀ p ∈ (n - c * t ^ 4).primeFactors, p % 4 = 3 → Even (padicValNat p (n - c * t ^ 4))) :
  CubicRepresentation.Represents n
```

- `CubicRepresentation.twoForms_descent` · line 215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.twoForms_descent {n : ℕ} (h : CubicRepresentation.TwoForms (16 * n)) :
  CubicRepresentation.TwoForms n
```

- `CubicRepresentation.not_twoForms_79` · line 239 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.not_twoForms_79 : ¬CubicRepresentation.TwoForms 79
```

- `CubicRepresentation.quartic_exceptions` · line 254 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.quartic_exceptions (k : ℕ) :
  CubicRepresentation.Represents (79 * 16 ^ k) ∧ ¬CubicRepresentation.TwoForms (79 * 16 ^ k)
```

### [`Check.lean`](lean/unverified/Check.lean)

**unverified — fails.**

First error

> Unknown constant `ZMod.intCast_eq_zero_iff_dvd`

No named theorems or lemmas found.

### [`Local.lean`](lean/Local.lean)

**verified.**

- `CubicRepresentation.quartic` · line 9 · verified · axioms `Quot.sound`, `propext`

```lean
CubicRepresentation.quartic {a c : ℕ} (ha : 0 < a) (hc : c = 1 ∨ c = 2) (b t : ℕ) :
  CubicRepresentation.Represents (a ^ 2 + b ^ 2 + c * t ^ 4)
```

- `CubicRepresentation.equal_pair` · line 15 · verified · axioms `propext`

```lean
CubicRepresentation.equal_pair {a : ℕ} (ha : 0 < a) (b t : ℕ) :
  CubicRepresentation.Represents (a ^ 2 + 2 * b ^ 2 + t ^ 4)
```

- `CubicRepresentation.difference` · line 19 · verified · axioms `propext`

```lean
CubicRepresentation.difference {a : ℕ} (ha : 0 < a) (b t : ℕ) :
  CubicRepresentation.Represents (a ^ 2 + t ^ 4 + (b + t ^ 2) ^ 2 + b ^ 2)
```

- `CubicRepresentation.digit` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.digit {p u : ℕ} (hp : Nat.Prime p) (hu : ¬p ∣ u) (k : ℤ) : ∃ d, ↑p ∣ k - ↑(u * d)
```

- `CubicRepresentation.lift_square` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.lift_square {p a B n g q u : ℕ} (hp : Nat.Prime p) (ha : 2 * a = g * u) (hu : ¬p ∣ u)
  (hq : g * p ∣ q) (h : a ^ 2 + B ≡ n [MOD g * q]) (k : ℕ) : ∃ x, x ^ 2 + B ≡ n [MOD g * q * p ^ k]
```

- `CubicRepresentation.seed_two` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.seed_two (n : ℕ) (hn : ¬16 ∣ n) :
  ∃ c a b t g u,
    (c = 1 ∨ c = 2) ∧
      2 * a = g * u ∧ ¬2 ∣ u ∧ g * 2 ∣ 32 / g ∧ g * (32 / g) = 32 ∧ a ^ 2 + (b ^ 2 + c * t ^ 4) ≡ n [MOD 32]
```

- `CubicRepresentation.local_two` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.local_two (n : ℕ) (hn : ¬16 ∣ n) :
  ∃ c, (c = 1 ∨ c = 2) ∧ ∀ (k : ℕ), CubicRepresentation.LocalForm n c (2 ^ k)
```

- `CubicRepresentation.seed_odd` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.seed_odd (n c p : ℕ) (hp : Nat.Prime p) (h2 : p ≠ 2) (hc : c = 1 ∨ c = 2) :
  ∃ a b t, ¬p ∣ a ∧ a ^ 2 + (b ^ 2 + c * t ^ 4) ≡ n [MOD p]
```

- `CubicRepresentation.local_odd` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.local_odd (n c p k : ℕ) (hp : Nat.Prime p) (h2 : p ≠ 2) (hc : c = 1 ∨ c = 2) :
  CubicRepresentation.LocalForm n c (p ^ k)
```

- `CubicRepresentation.local_mul` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.local_mul {n c u v : ℕ} (h : u.Coprime v) (hu : CubicRepresentation.LocalForm n c u)
  (hv : CubicRepresentation.LocalForm n c v) : CubicRepresentation.LocalForm n c (u * v)
```

- `CubicRepresentation.local_all` · line 156 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.local_all (n : ℕ) : ∃ c, (c = 1 ∨ c = 2) ∧ ∀ (m : ℕ), 0 < m → CubicRepresentation.LocalForm n c m
```

- `CubicRepresentation.arbitrarily_large` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.arbitrarily_large (n m B : ℕ) (hm : 0 < m) :
  ∃ N, B < N ∧ N ≡ n [MOD m] ∧ CubicRepresentation.Represents N
```

### [`Test.lean`](lean/unverified/Test.lean)

**unverified — fails.**

First error

> Could not synthesize a `ToExpr`, `Repr`, or `ToString` instance for type
>   ℕ → ℕ → ℤ

No named theorems or lemmas found.

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `CubicRepresentation.quartic` · line 9 · verified · axioms `Quot.sound`, `propext`

```lean
CubicRepresentation.quartic {a c : ℕ} (ha : 0 < a) (hc : c = 1 ∨ c = 2) (b t : ℕ) :
  CubicRepresentation.Represents (a ^ 2 + b ^ 2 + c * t ^ 4)
```

- `CubicRepresentation.equal_pair` · line 15 · verified · axioms `propext`

```lean
CubicRepresentation.equal_pair {a : ℕ} (ha : 0 < a) (b t : ℕ) :
  CubicRepresentation.Represents (a ^ 2 + 2 * b ^ 2 + t ^ 4)
```

- `CubicRepresentation.difference` · line 19 · verified · axioms `propext`

```lean
CubicRepresentation.difference {a : ℕ} (ha : 0 < a) (b t : ℕ) :
  CubicRepresentation.Represents (a ^ 2 + t ^ 4 + (b + t ^ 2) ^ 2 + b ^ 2)
```

- `CubicRepresentation.digit` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.digit {p u : ℕ} (hp : Nat.Prime p) (hu : ¬p ∣ u) (k : ℤ) : ∃ d, ↑p ∣ k - ↑(u * d)
```

- `CubicRepresentation.lift_square` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.lift_square {p a B n g q u : ℕ} (hp : Nat.Prime p) (ha : 2 * a = g * u) (hu : ¬p ∣ u)
  (hq : g * p ∣ q) (h : a ^ 2 + B ≡ n [MOD g * q]) (k : ℕ) : ∃ x, x ^ 2 + B ≡ n [MOD g * q * p ^ k]
```

- `CubicRepresentation.seed_two` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.seed_two (n : ℕ) (hn : ¬16 ∣ n) :
  ∃ c a b t g u,
    (c = 1 ∨ c = 2) ∧
      2 * a = g * u ∧ ¬2 ∣ u ∧ g * 2 ∣ 32 / g ∧ g * (32 / g) = 32 ∧ a ^ 2 + (b ^ 2 + c * t ^ 4) ≡ n [MOD 32]
```

- `CubicRepresentation.local_two` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.local_two (n : ℕ) (hn : ¬16 ∣ n) :
  ∃ c, (c = 1 ∨ c = 2) ∧ ∀ (k : ℕ), CubicRepresentation.LocalForm n c (2 ^ k)
```

- `CubicRepresentation.seed_odd` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.seed_odd (n c p : ℕ) (hp : Nat.Prime p) (h2 : p ≠ 2) (hc : c = 1 ∨ c = 2) :
  ∃ a b t, ¬p ∣ a ∧ a ^ 2 + (b ^ 2 + c * t ^ 4) ≡ n [MOD p]
```

- `CubicRepresentation.local_odd` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.local_odd (n c p k : ℕ) (hp : Nat.Prime p) (h2 : p ≠ 2) (hc : c = 1 ∨ c = 2) :
  CubicRepresentation.LocalForm n c (p ^ k)
```

- `CubicRepresentation.local_mul` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.local_mul {n c u v : ℕ} (h : u.Coprime v) (hu : CubicRepresentation.LocalForm n c u)
  (hv : CubicRepresentation.LocalForm n c v) : CubicRepresentation.LocalForm n c (u * v)
```

- `CubicRepresentation.local_all` · line 156 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.local_all (n : ℕ) : ∃ c, (c = 1 ∨ c = 2) ∧ ∀ (m : ℕ), 0 < m → CubicRepresentation.LocalForm n c m
```

- `CubicRepresentation.arbitrarily_large` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.arbitrarily_large (n m B : ℕ) (hm : 0 < m) :
  ∃ N, B < N ∧ N ≡ n [MOD m] ∧ CubicRepresentation.Represents N
```

- `CubicRepresentation.valuation_criterion` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.valuation_criterion {n c t : ℕ} (hc : c = 1 ∨ c = 2) (ht : c * t ^ 4 < n)
  (h : ∀ p ∈ (n - c * t ^ 4).primeFactors, p % 4 = 3 → Even (padicValNat p (n - c * t ^ 4))) :
  CubicRepresentation.Represents n
```

- `CubicRepresentation.twoForms_descent` · line 215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.twoForms_descent {n : ℕ} (h : CubicRepresentation.TwoForms (16 * n)) :
  CubicRepresentation.TwoForms n
```

- `CubicRepresentation.not_twoForms_79` · line 239 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.not_twoForms_79 : ¬CubicRepresentation.TwoForms 79
```

- `CubicRepresentation.quartic_exceptions` · line 254 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.quartic_exceptions (k : ℕ) :
  CubicRepresentation.Represents (79 * 16 ^ k) ∧ ¬CubicRepresentation.TwoForms (79 * 16 ^ k)
```

- `CubicRepresentation.sun_iff` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CubicRepresentation.sun_iff :
  (∀ (n : ℕ),
      0 < n → ∃ w x y z, 0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (↑x ^ 3 + 4 * ↑y * ↑z * (↑y - ↑z))) ↔
    CubicRepresentation.SunMiddle
```

## Beaten and unfiled work

- [`oeis-a279056.lean`](unfiled/oeis-a279056.lean) · unfiled · Proof attempt for A279056: Number of ways to write n as w^2 + x^2 + y^2 + z^2 with w a positive integer and x,y,z nonnegative integers such that x^3 + 4*y*z* · `type_of% @OMA.S_oeis_a279056.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms propext, sorryAx · Unknown (no submission recorded)
