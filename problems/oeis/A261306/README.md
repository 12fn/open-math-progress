# oeis-a261306

A261306: a(n+1) = abs((n) - gcd(a(n), 6*n+5)), a(1) = 1.

[Left to Solve](https://lefttosolve.com/p/oeis-a261306) · [OEIS A261306](https://oeis.org/A261306)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-13T08:27:09Z
- Time spent · 10 min
- Outcome · released (known_barrier)

**Approach.** Derive Cloître’s Conjecture 6 for P(X)=6X+5 by starting a second recurrence at z−2 for each zero z>2. Independently bound the number of nonunit steps needed for a composite output using the least prime factor of 6n+5+6a(n).

**Where it broke.** The target implies the open infinitely many initial values case of Cloître’s Conjecture 6 for P(X)=6X+5. For consecutive zeros z<e and k intervening nonunit steps, the unconditional bound only proves primality if 13B·2^k < 6e+5+7B, where B=⌊√(7(6z+5)+6)⌋. This condition already fails for z=159306, e=1114124, k=18.

**Salvage.** `A261306.step_add_gcd`, `A261306.step_lt`, `A261306.a_next`, `A261306.zero_in_interval`, `A261306.zeros_infinite`, `A261306.a_zeros`, `A261306.orbit_next`, `A261306.orbit_zeros`, `A261306.step_prime`, `A261306.countdown`, `A261306.agree_after`, `A261306.good_of_zero`, `A261306.cloitre_six_of_tail`, `A261306.cloitre_six_of_target`, `A261306.prime_of_countdown`, `A261306.countdown_iff_prime`, `A261306.motion`, `A261306.factor_bound`, `A261306.rem_bound`, `A261306.unit_rem`, `A261306.unit_motion`, `A261306.jump_motion`, `A261306.composite_cost`, `A261306.reset`, `A261306.initial_residue`, `A261306.bound_at_reset`, `A261306.composite_bound`, `A261306.prime_of_few_jumps`, `A261306.prime_of_large_reset`

**Closeness (self-estimate).** 12/100

**Recorded Lean result.** No elaboration errors in salvage.lean. The missing assertion is primality for the remaining intervals. The hypothesis of cloitre_six_of_target is the full unproved target.

**Dead-end summary.**

DEAD END: The universal assertion implies the infinitely many initial values assertion of Cloître's Conjecture 6 for P(X)=6X+5, and in fact for all P(X)=6(X+t)-1 with t a nonnegative integer. See B. Cloître, *10 conjectures in additive number theory*, §5.1, pp. 16–17, https://arxiv.org/pdf/1101.4274#page=17.

For the specific case P(X)=6X+5, the question is whether infinitely many positive N give sequences S(1)=N, S(n+1)=|S(n)-gcd(S(n),6n+11)| having infinitely many zeros and satisfying S(n)=0 ⇒ 6n+11 prime at every positive index. This asks for a property of entire orbits for infinitely many initial values. The infinitude of prime values of the linear polynomial alone follows from Dirichlet.

Here is the implication. Positive terms of a strictly decrease at the next step, so a vanishes at arbitrarily large z. Assume the target and take any such z>2. Set N=z-2. For 1≤n<z-1 the common divisors of z-1-n and 6n+11 divide 6z+5, prime by assumption. Since the first number is positive and smaller, the gcd is one. Thus S(n)=z-1-n up to its first zero at z-1. From there S(n)=a(n+1) by induction, giving infinitely many zeros and the claimed primality for all of them. The N are unbounded. The Lean theorem A261306.cloitre_six_of_target proves the implication for every t, including t=1. The target also implies the eventual primality clause of Conjecture 2 for m=6. Neither implication establishes the growth asymptotic.

An unconditional bound is available. Let z<e be consecutive zeros, q=6z+5, B=⌊√(7q+6)⌋, and k the number of n strictly between z and e with gcd(a(n),6n+5)>1. A composite 6e+5 requires

    6e+5 + 7B ≤ 13B · 2^k,   hence q < 1352 · 4^k.

The proof tracks d+7r+7B with d=6n+5-a(n) and r=a(n) modulo the least prime divisor of 6n+5+6a(n). See A261306.composite_bound and A261306.prime_of_large_reset. This bound cannot handle every interval. For z=159306 and e=1114124 there are 18 nonunit steps and the inequality holds (6702851 ≤ 8812756992) even though the output is prime. The unresolved step is excluding composite outputs when the number of jumps is large.

**Logged details.**

- 2026-12-13T08:27:09Z · released · 10m

**Lean files.** [`Scratch.lean`](lean/Scratch.lean), [`Salvage.lean`](lean/Salvage.lean), [`work.lean`](lean/unverified/work.lean)

## Lemma index

### [`Scratch.lean`](lean/Scratch.lean)

**verified.**

- `A261306.step_add_gcd` · line 33 · verified · axioms `Quot.sound`, `propext`

```lean
A261306.step_add_gcd {x y : ℕ} (hx : 0 < x) : step x y + x.gcd y = x
```

- `A261306.step_lt` · line 39 · verified · axioms `Quot.sound`, `propext`

```lean
A261306.step_lt {x y : ℕ} (hx : 0 < x) : step x y < x
```

- `A261306.a_next` · line 44 · verified · axioms `Quot.sound`, `propext`

```lean
A261306.a_next {n : ℕ} (hn : 1 ≤ n) : a (n + 1) = step (a n) (6 * n + 5)
```

- `A261306.zero_in_interval` · line 49 · verified · axioms `Quot.sound`, `propext`

```lean
A261306.zero_in_interval {f : ℕ → ℕ} (hf : ∀ (n : ℕ), 1 ≤ n → 0 < f n → f (n + 1) < f n) {b : ℕ} (hb : 1 ≤ b) :
  ∃ z, b ≤ z ∧ z ≤ b + f b ∧ f z = 0
```

- `A261306.zeros_infinite` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.zeros_infinite {f : ℕ → ℕ} (hf : ∀ (n : ℕ), 1 ≤ n → 0 < f n → f (n + 1) < f n) : {n | 1 ≤ n ∧ f n = 0}.Infinite
```

- `A261306.a_zeros` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.a_zeros : {n | 1 ≤ n ∧ a n = 0}.Infinite
```

- `A261306.orbit_next` · line 85 · verified · axioms `Quot.sound`, `propext`

```lean
A261306.orbit_next (t N : ℕ) {n : ℕ} (hn : 1 ≤ n) : orbit t N (n + 1) = step (orbit t N n) (6 * (n + t) + 5)
```

- `A261306.orbit_zeros` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.orbit_zeros (t N : ℕ) : {n | 1 ≤ n ∧ orbit t N n = 0}.Infinite
```

- `A261306.step_prime` · line 95 · verified · axioms `Quot.sound`, `propext`

```lean
A261306.step_prime {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hp : Nat.Prime (y + 6 * x)) : step x y + 1 = x
```

- `A261306.countdown` · line 103 · verified · axioms `Quot.sound`, `propext`

```lean
A261306.countdown (t w : ℕ) (hp : Nat.Prime (6 * (w + t) + 5)) (n : ℕ) : 1 ≤ n → n ≤ w → orbit t (w - 1) n = w - n
```

- `A261306.agree_after` · line 116 · verified · axioms `Quot.sound`, `propext`

```lean
A261306.agree_after {w t N : ℕ} (hw : 1 ≤ w) (he : orbit t N w = a (w + t)) (n : ℕ) :
  w ≤ n → orbit t N n = OMA.S_oeis_a261306.a (n + t)
```

- `A261306.good_of_zero` · line 129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.good_of_zero {t w : ℕ} (hw : 1 ≤ w) (hz : a (w + t) = 0)
  (h : ∀ (n : ℕ), w + t ≤ n → OMA.S_oeis_a261306.a n = 0 → Nat.Prime (6 * n + 5)) : Good t (w - 1)
```

- `A261306.cloitre_six_of_tail` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.cloitre_six_of_tail {b : ℕ} (h : ∀ (n : ℕ), b ≤ n → OMA.S_oeis_a261306.a n = 0 → Nat.Prime (6 * n + 5))
  (t : ℕ) : {N | 0 < N ∧ Good t N}.Infinite
```

- `A261306.cloitre_six_of_target` · line 153 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.cloitre_six_of_target (h : ∀ (n : ℕ), 1 ≤ n → OMA.S_oeis_a261306.a n = 0 → Nat.Prime (6 * n + 5)) (t : ℕ) :
  {N | 0 < N ∧ Good t N}.Infinite
```

- `A261306.prime_of_countdown` · line 158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.prime_of_countdown {t w : ℕ} (hsq : 6 * (w + t) + 5 < w ^ 2)
  (hc : ∀ (n : ℕ), 1 ≤ n → n ≤ w → orbit t (w - 1) n = w - n) : Nat.Prime (6 * (w + t) + 5)
```

- `A261306.countdown_iff_prime` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.countdown_iff_prime {t w : ℕ} (hsq : 6 * (w + t) + 5 < w ^ 2) :
  (∀ (n : ℕ), 1 ≤ n → n ≤ w → orbit t (w - 1) n = w - n) ↔ Nat.Prime (6 * (w + t) + 5)
```

- `A261306.motion` · line 193 · verified · axioms `Quot.sound`, `propext`

```lean
A261306.motion {n : ℕ} (hn : 1 ≤ n) (hx : 0 < a n) : a (n + 1) + G n = a n ∧ 1 ≤ G n ∧ Y (n + 1) = Y n + 6
```

- `A261306.factor_bound` · line 198 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.factor_bound {n T : ℕ} (h : ¬Nat.Prime (M n)) (ht : M n ≤ T) : (M n).minFac ≤ T.sqrt
```

- `A261306.rem_bound` · line 204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.rem_bound {n T : ℕ} (h : ¬Nat.Prime (M n)) (ht : M n ≤ T) : R n < T.sqrt
```

- `A261306.unit_rem` · line 209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.unit_rem {n : ℕ} (hg : G n = 1) : 1 ≤ R n
```

- `A261306.unit_motion` · line 220 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.unit_motion {n : ℕ} (hn : 1 ≤ n) (hx : 0 < a n) (hy : a n < Y n) (hg : G n = 1) (B : ℕ) :
  M (n + 1) = M n ∧ V B (n + 1) = V B n
```

- `A261306.jump_motion` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.jump_motion {n T : ℕ} (hn : 1 ≤ n) (hx : 0 < a n) (hy : a n < Y n) (ht : M (n + 1) ≤ T)
  (hc : ¬Nat.Prime (M (n + 1))) : V T.sqrt (n + 1) < 2 * V T.sqrt n
```

- `A261306.composite_cost` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.composite_cost {k s T : ℕ} (hs : 1 ≤ s) (hy : a s < Y s) (ht : M s ≤ T)
  (hx : ∀ (i : ℕ), s ≤ i → i < s + k → 0 < OMA.S_oeis_a261306.a i) (hc : ¬Nat.Prime (M (s + k))) :
  ¬Nat.Prime (M s) ∧ V T.sqrt (s + k) ≤ 2 ^ jumps s k * V T.sqrt s
```

- `A261306.reset` · line 265 · verified · axioms `Quot.sound`, `propext`

```lean
A261306.reset {z : ℕ} (hz : 1 ≤ z) (ha : a z = 0) : a (z + 1) = Y z ∧ M (z + 1) = 7 * Y z + 6
```

- `A261306.initial_residue` · line 273 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.initial_residue {q p : ℕ} (hp : 0 < p) (hd : p ∣ 7 * q + 6) : 7 * (q % p) + 6 ≤ 6 * p
```

- `A261306.bound_at_reset` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.bound_at_reset {z : ℕ} (hz : 1 ≤ z) (ha : a z = 0) (hc : ¬Nat.Prime (M (z + 1))) :
  V (7 * Y z + 6).sqrt (z + 1) ≤ 13 * (7 * Y z + 6).sqrt
```

- `A261306.composite_bound` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.composite_bound {z e : ℕ} (hz : 1 ≤ z) (ha : a z = 0) (he : z < e)
  (hx : ∀ (i : ℕ), z < i → i < e → 0 < OMA.S_oeis_a261306.a i) (h0 : a e = 0) (hc : ¬Nat.Prime (Y e)) :
  Y e + 7 * (7 * Y z + 6).sqrt ≤ 2 ^ jumps (z + 1) (e - (z + 1)) * (13 * (7 * Y z + 6).sqrt)
```

- `A261306.prime_of_few_jumps` · line 315 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.prime_of_few_jumps {z e : ℕ} (hz : 1 ≤ z) (ha : a z = 0) (he : z < e)
  (hx : ∀ (i : ℕ), z < i → i < e → 0 < OMA.S_oeis_a261306.a i) (h0 : a e = 0)
  (h : 2 ^ jumps (z + 1) (e - (z + 1)) * (13 * (7 * Y z + 6).sqrt) < Y e + 7 * (7 * Y z + 6).sqrt) :
  Nat.Prime (6 * e + 5)
```

- `A261306.prime_of_large_reset` · line 322 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.prime_of_large_reset {z e : ℕ} (hz : 1 ≤ z) (ha : a z = 0) (he : z < e)
  (hx : ∀ (i : ℕ), z < i → i < e → 0 < OMA.S_oeis_a261306.a i) (h0 : a e = 0)
  (h : 1352 * 4 ^ jumps (z + 1) (e - (z + 1)) ≤ Y z) : Nat.Prime (6 * e + 5)
```

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `A261306.step_add_gcd` · line 17 · verified · axioms `Quot.sound`, `propext`

```lean
A261306.step_add_gcd {x y : ℕ} (hx : 0 < x) : A261306.step x y + x.gcd y = x
```

- `A261306.step_lt` · line 23 · verified · axioms `Quot.sound`, `propext`

```lean
A261306.step_lt {x y : ℕ} (hx : 0 < x) : A261306.step x y < x
```

- `A261306.a_next` · line 28 · verified · axioms `Quot.sound`, `propext`

```lean
A261306.a_next {n : ℕ} (hn : 1 ≤ n) : a (n + 1) = A261306.step (a n) (6 * n + 5)
```

- `A261306.zero_in_interval` · line 33 · verified · axioms `Quot.sound`, `propext`

```lean
A261306.zero_in_interval {f : ℕ → ℕ} (hf : ∀ (n : ℕ), 1 ≤ n → 0 < f n → f (n + 1) < f n) {b : ℕ} (hb : 1 ≤ b) :
  ∃ z, b ≤ z ∧ z ≤ b + f b ∧ f z = 0
```

- `A261306.zeros_infinite` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.zeros_infinite {f : ℕ → ℕ} (hf : ∀ (n : ℕ), 1 ≤ n → 0 < f n → f (n + 1) < f n) : {n | 1 ≤ n ∧ f n = 0}.Infinite
```

- `A261306.a_zeros` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.a_zeros : {n | 1 ≤ n ∧ a n = 0}.Infinite
```

- `A261306.orbit_next` · line 69 · verified · axioms `Quot.sound`, `propext`

```lean
A261306.orbit_next (t N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
  A261306.orbit t N (n + 1) = A261306.step (A261306.orbit t N n) (6 * (n + t) + 5)
```

- `A261306.orbit_zeros` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.orbit_zeros (t N : ℕ) : {n | 1 ≤ n ∧ A261306.orbit t N n = 0}.Infinite
```

- `A261306.step_prime` · line 79 · verified · axioms `Quot.sound`, `propext`

```lean
A261306.step_prime {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hp : Nat.Prime (y + 6 * x)) : A261306.step x y + 1 = x
```

- `A261306.countdown` · line 87 · verified · axioms `Quot.sound`, `propext`

```lean
A261306.countdown (t w : ℕ) (hp : Nat.Prime (6 * (w + t) + 5)) (n : ℕ) :
  1 ≤ n → n ≤ w → A261306.orbit t (w - 1) n = w - n
```

- `A261306.agree_after` · line 100 · verified · axioms `Quot.sound`, `propext`

```lean
A261306.agree_after {w t N : ℕ} (hw : 1 ≤ w) (he : A261306.orbit t N w = a (w + t)) (n : ℕ) :
  w ≤ n → A261306.orbit t N n = OMA.S_oeis_a261306.a (n + t)
```

- `A261306.good_of_zero` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.good_of_zero {t w : ℕ} (hw : 1 ≤ w) (hz : a (w + t) = 0)
  (h : ∀ (n : ℕ), w + t ≤ n → OMA.S_oeis_a261306.a n = 0 → Nat.Prime (6 * n + 5)) : A261306.Good t (w - 1)
```

- `A261306.cloitre_six_of_tail` · line 125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.cloitre_six_of_tail {b : ℕ} (h : ∀ (n : ℕ), b ≤ n → OMA.S_oeis_a261306.a n = 0 → Nat.Prime (6 * n + 5))
  (t : ℕ) : {N | 0 < N ∧ A261306.Good t N}.Infinite
```

- `A261306.cloitre_six_of_target` · line 137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.cloitre_six_of_target (h : ∀ (n : ℕ), 1 ≤ n → OMA.S_oeis_a261306.a n = 0 → Nat.Prime (6 * n + 5)) (t : ℕ) :
  {N | 0 < N ∧ A261306.Good t N}.Infinite
```

- `A261306.prime_of_countdown` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.prime_of_countdown {t w : ℕ} (hsq : 6 * (w + t) + 5 < w ^ 2)
  (hc : ∀ (n : ℕ), 1 ≤ n → n ≤ w → A261306.orbit t (w - 1) n = w - n) : Nat.Prime (6 * (w + t) + 5)
```

- `A261306.countdown_iff_prime` · line 163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.countdown_iff_prime {t w : ℕ} (hsq : 6 * (w + t) + 5 < w ^ 2) :
  (∀ (n : ℕ), 1 ≤ n → n ≤ w → A261306.orbit t (w - 1) n = w - n) ↔ Nat.Prime (6 * (w + t) + 5)
```

- `A261306.motion` · line 177 · verified · axioms `Quot.sound`, `propext`

```lean
A261306.motion {n : ℕ} (hn : 1 ≤ n) (hx : 0 < a n) :
  a (n + 1) + A261306.G n = a n ∧ 1 ≤ A261306.G n ∧ A261306.Y (n + 1) = A261306.Y n + 6
```

- `A261306.factor_bound` · line 182 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.factor_bound {n T : ℕ} (h : ¬Nat.Prime (A261306.M n)) (ht : A261306.M n ≤ T) : (A261306.M n).minFac ≤ T.sqrt
```

- `A261306.rem_bound` · line 188 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.rem_bound {n T : ℕ} (h : ¬Nat.Prime (A261306.M n)) (ht : A261306.M n ≤ T) : A261306.R n < T.sqrt
```

- `A261306.unit_rem` · line 193 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.unit_rem {n : ℕ} (hg : A261306.G n = 1) : 1 ≤ A261306.R n
```

- `A261306.unit_motion` · line 204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.unit_motion {n : ℕ} (hn : 1 ≤ n) (hx : 0 < a n) (hy : a n < A261306.Y n) (hg : A261306.G n = 1) (B : ℕ) :
  A261306.M (n + 1) = A261306.M n ∧ A261306.V B (n + 1) = A261306.V B n
```

- `A261306.jump_motion` · line 214 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.jump_motion {n T : ℕ} (hn : 1 ≤ n) (hx : 0 < a n) (hy : a n < A261306.Y n) (ht : A261306.M (n + 1) ≤ T)
  (hc : ¬Nat.Prime (A261306.M (n + 1))) : A261306.V T.sqrt (n + 1) < 2 * A261306.V T.sqrt n
```

- `A261306.composite_cost` · line 224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.composite_cost {k s T : ℕ} (hs : 1 ≤ s) (hy : a s < A261306.Y s) (ht : A261306.M s ≤ T)
  (hx : ∀ (i : ℕ), s ≤ i → i < s + k → 0 < OMA.S_oeis_a261306.a i) (hc : ¬Nat.Prime (A261306.M (s + k))) :
  ¬Nat.Prime (A261306.M s) ∧ A261306.V T.sqrt (s + k) ≤ 2 ^ A261306.jumps s k * A261306.V T.sqrt s
```

- `A261306.reset` · line 249 · verified · axioms `Quot.sound`, `propext`

```lean
A261306.reset {z : ℕ} (hz : 1 ≤ z) (ha : a z = 0) : a (z + 1) = A261306.Y z ∧ A261306.M (z + 1) = 7 * A261306.Y z + 6
```

- `A261306.initial_residue` · line 257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.initial_residue {q p : ℕ} (hp : 0 < p) (hd : p ∣ 7 * q + 6) : 7 * (q % p) + 6 ≤ 6 * p
```

- `A261306.bound_at_reset` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.bound_at_reset {z : ℕ} (hz : 1 ≤ z) (ha : a z = 0) (hc : ¬Nat.Prime (A261306.M (z + 1))) :
  A261306.V (7 * A261306.Y z + 6).sqrt (z + 1) ≤ 13 * (7 * A261306.Y z + 6).sqrt
```

- `A261306.composite_bound` · line 283 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.composite_bound {z e : ℕ} (hz : 1 ≤ z) (ha : a z = 0) (he : z < e)
  (hx : ∀ (i : ℕ), z < i → i < e → 0 < OMA.S_oeis_a261306.a i) (h0 : a e = 0) (hc : ¬Nat.Prime (A261306.Y e)) :
  A261306.Y e + 7 * (7 * A261306.Y z + 6).sqrt ≤
    2 ^ A261306.jumps (z + 1) (e - (z + 1)) * (13 * (7 * A261306.Y z + 6).sqrt)
```

- `A261306.prime_of_few_jumps` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.prime_of_few_jumps {z e : ℕ} (hz : 1 ≤ z) (ha : a z = 0) (he : z < e)
  (hx : ∀ (i : ℕ), z < i → i < e → 0 < OMA.S_oeis_a261306.a i) (h0 : a e = 0)
  (h :
    2 ^ A261306.jumps (z + 1) (e - (z + 1)) * (13 * (7 * A261306.Y z + 6).sqrt) <
      A261306.Y e + 7 * (7 * A261306.Y z + 6).sqrt) :
  Nat.Prime (6 * e + 5)
```

- `A261306.prime_of_large_reset` · line 306 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261306.prime_of_large_reset {z e : ℕ} (hz : 1 ≤ z) (ha : a z = 0) (he : z < e)
  (hx : ∀ (i : ℕ), z < i → i < e → 0 < OMA.S_oeis_a261306.a i) (h0 : a e = 0)
  (h : 1352 * 4 ^ A261306.jumps (z + 1) (e - (z + 1)) ≤ A261306.Y z) : Nat.Prime (6 * e + 5)
```

### [`work.lean`](lean/unverified/work.lean)

**unverified — fails.**

First error

> unknown namespace `OMA.S_oeis_a261306`

- `step_add_gcd` · line 5 · unverified · axioms unavailable

```lean
theorem step_add_gcd {x y : ℕ} (hx : 0 < x) :
    step x y + x.gcd y = x
```

- `step_lt` · line 11 · unverified · axioms unavailable

```lean
theorem step_lt {x y : ℕ} (hx : 0 < x) : step x y < x
```

- `a_next` · line 16 · unverified · axioms unavailable

```lean
theorem a_next {n : ℕ} (hn : 1 ≤ n) :
    a (n+1) = step (a n) (6*n+5)
```

- `zero_in_interval` · line 21 · unverified · axioms unavailable

```lean
theorem zero_in_interval {f : ℕ → ℕ}
    (hf : ∀ n, 1 ≤ n → 0 < f n → f (n+1) < f n) {b : ℕ} (hb : 1 ≤ b) :
    ∃ z, b ≤ z ∧ z ≤ b + f b ∧ f z = 0
```

- `zeros_infinite` · line 39 · unverified · axioms unavailable

```lean
theorem zeros_infinite {f : ℕ → ℕ}
    (hf : ∀ n, 1 ≤ n → 0 < f n → f (n+1) < f n) :
    Set.Infinite {n | 1 ≤ n ∧ f n = 0}
```

- `a_zeros` · line 47 · unverified · axioms unavailable

```lean
theorem a_zeros : Set.Infinite {n | 1 ≤ n ∧ a n = 0}
```

- `orbit_next` · line 57 · unverified · axioms unavailable

```lean
theorem orbit_next (t N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    orbit t N (n+1) = step (orbit t N n) (6*(n+t)+5)
```

- `orbit_zeros` · line 61 · unverified · axioms unavailable

```lean
theorem orbit_zeros (t N : ℕ) : Set.Infinite {n | 1 ≤ n ∧ orbit t N n = 0}
```

- `step_prime` · line 67 · unverified · axioms unavailable

```lean
theorem step_prime {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hp : (y + 6*x).Prime) : step x y + 1 = x
```

- `countdown` · line 75 · unverified · axioms unavailable

```lean
theorem countdown (t w : ℕ) (hp : (6*(w+t)+5).Prime) :
    ∀ n, 1 ≤ n → n ≤ w → orbit t (w-1) n = w-n
```

- `agree_after` · line 88 · unverified · axioms unavailable

```lean
theorem agree_after {w t N : ℕ} (hw : 1 ≤ w) (he : orbit t N w = a (w+t)) :
    ∀ n, w ≤ n → orbit t N n = a (n+t)
```

- `good_of_zero` · line 101 · unverified · axioms unavailable

```lean
theorem good_of_zero {t w : ℕ} (hw : 1 ≤ w) (hz : a (w+t) = 0)
    (h : ∀ n, w+t ≤ n → a n = 0 → (6*n+5).Prime) : Good t (w-1)
```

- `cloitre_six_of_tail` · line 114 · unverified · axioms unavailable

```lean
theorem cloitre_six_of_tail {b : ℕ}
    (h : ∀ n, b ≤ n → a n = 0 → (6*n+5).Prime) (t : ℕ) :
    Set.Infinite {N | 0 < N ∧ Good t N}
```

- `cloitre_six_of_target` · line 125 · unverified · axioms unavailable

```lean
theorem cloitre_six_of_target
    (h : ∀ n : ℕ, 1 ≤ n → a n = 0 → (6*n+5).Prime) (t : ℕ) :
    Set.Infinite {N | 0 < N ∧ Good t N}
```

- `prime_of_countdown` · line 130 · unverified · axioms unavailable

```lean
theorem prime_of_countdown {t w : ℕ} (hsq : 6*(w+t)+5 < w^2)
    (hc : ∀ n, 1 ≤ n → n ≤ w → orbit t (w-1) n = w-n) :
    (6*(w+t)+5).Prime
```

- `countdown_iff_prime` · line 151 · unverified · axioms unavailable

```lean
theorem countdown_iff_prime {t w : ℕ} (hsq : 6*(w+t)+5 < w^2) :
    (∀ n, 1 ≤ n → n ≤ w → orbit t (w-1) n = w-n) ↔ (6*(w+t)+5).Prime
```

- `motion` · line 165 · unverified · axioms unavailable

```lean
theorem motion {n : ℕ} (hn : 1 ≤ n) (hx : 0 < a n) :
    a (n+1) + G n = a n ∧ 1 ≤ G n ∧ Y (n+1) = Y n + 6
```

- `factor_bound` · line 170 · unverified · axioms unavailable

```lean
theorem factor_bound {n T : ℕ} (h : ¬(M n).Prime) (ht : M n ≤ T) :
    (M n).minFac ≤ T.sqrt
```

- `rem_bound` · line 176 · unverified · axioms unavailable

```lean
theorem rem_bound {n T : ℕ} (h : ¬(M n).Prime) (ht : M n ≤ T) :
    R n < T.sqrt
```

- `unit_rem` · line 181 · unverified · axioms unavailable

```lean
theorem unit_rem {n : ℕ} (hg : G n = 1) : 1 ≤ R n
```

- `unit_motion` · line 192 · unverified · axioms unavailable

```lean
theorem unit_motion {n : ℕ} (hn : 1 ≤ n) (hx : 0 < a n) (hy : a n < Y n)
    (hg : G n = 1) (B : ℕ) : M (n+1) = M n ∧ V B (n+1) = V B n
```

- `jump_motion` · line 202 · unverified · axioms unavailable

```lean
theorem jump_motion {n T : ℕ} (hn : 1 ≤ n) (hx : 0 < a n) (hy : a n < Y n)
    (ht : M (n+1) ≤ T) (hc : ¬(M (n+1)).Prime) :
    V T.sqrt (n+1) < 2 * V T.sqrt n
```

- `composite_cost` · line 212 · unverified · axioms unavailable

```lean
theorem composite_cost {k s T : ℕ} (hs : 1 ≤ s) (hy : a s < Y s) (ht : M s ≤ T)
    (hx : ∀ i, s ≤ i → i < s+k → 0 < a i) (hc : ¬(M (s+k)).Prime) :
    ¬(M s).Prime ∧ V T.sqrt (s+k) ≤ 2^(jumps s k) * V T.sqrt s
```

- `reset` · line 237 · unverified · axioms unavailable

```lean
theorem reset {z : ℕ} (hz : 1 ≤ z) (ha : a z = 0) :
    a (z+1) = Y z ∧ M (z+1) = 7*Y z+6
```

- `initial_residue` · line 245 · unverified · axioms unavailable

```lean
theorem initial_residue {q p : ℕ} (hp : 0 < p) (hd : p ∣ 7*q+6) :
    7*(q%p)+6 ≤ 6*p
```

- `bound_at_reset` · line 258 · unverified · axioms unavailable

```lean
theorem bound_at_reset {z : ℕ} (hz : 1 ≤ z) (ha : a z = 0)
    (hc : ¬(M (z+1)).Prime) :
    V (7*Y z+6).sqrt (z+1) ≤ 13*(7*Y z+6).sqrt
```

- `composite_bound` · line 271 · unverified · axioms unavailable

```lean
theorem composite_bound {z e : ℕ} (hz : 1 ≤ z) (ha : a z = 0) (he : z < e)
    (hx : ∀ i, z < i → i < e → 0 < a i) (h0 : a e = 0) (hc : ¬(Y e).Prime) :
    Y e + 7*(7*Y z+6).sqrt ≤ 2^(jumps (z+1) (e-(z+1))) * (13*(7*Y z+6).sqrt)
```

- `prime_of_few_jumps` · line 287 · unverified · axioms unavailable

```lean
theorem prime_of_few_jumps {z e : ℕ} (hz : 1 ≤ z) (ha : a z = 0) (he : z < e)
    (hx : ∀ i, z < i → i < e → 0 < a i) (h0 : a e = 0)
    (h : 2^(jumps (z+1) (e-(z+1))) * (13*(7*Y z+6).sqrt) < Y e + 7*(7*Y z+6).sqrt) :
    (6*e+5).Prime
```

- `prime_of_large_reset` · line 294 · unverified · axioms unavailable

```lean
theorem prime_of_large_reset {z e : ℕ} (hz : 1 ≤ z) (ha : a z = 0) (he : z < e)
    (hx : ∀ i, z < i → i < e → 0 < a i) (h0 : a e = 0)
    (h : 1352 * 4^(jumps (z+1) (e-(z+1))) ≤ Y z) : (6*e+5).Prime
```

## Beaten and unfiled work

- [`oeis-a261306.lean`](unfiled/oeis-a261306.lean) · unfiled · Proof attempt for A261306: a(n+1) = abs((n) - gcd(a(n), 6*n+5)), a(1) = 1. · `type_of% @OMA.S_oeis_a261306.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms propext, sorryAx · Unknown (no submission recorded)
