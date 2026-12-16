# oeis-a270566

A270566: Number of ordered ways to write n as x^4 + y*(3y+1)/2 + z*(7z+1)/2, where x, y and z are integers with x nonnegative.

[Left to Solve](https://lefttosolve.com/p/oeis-a270566) · [OEIS A270566](https://oeis.org/A270566)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-14T11:05:12Z
- Time spent · 17 min
- Outcome · released (known_barrier)

**Approach.** Complete the squares and classify the representations by square divisors and roots of −21 modulo the quotient. Use bitwise support masks to prove the finite range.

**Where it broke.** For every n > 1000000 one must find two inequivalent (x,g,m,r) with x nonnegative, g,m positive, 84(n−x⁴)+5 = g²m and m dividing r²+21, identifying opposite residues modulo m. Even one class for every such n would settle Sun’s Conjecture 1.2(iv) by finite_range and positive_iff.

**Salvage.** `Sun270566.half_exact`, `Sun270566.complete`, `Sun270566.reps_finite`, `Sun270566.residues`, `Sun270566.multiplier`, `Sun270566.signs`, `Sun270566.box`, `Sun270566.coprime14`, `Sun270566.short_vector`, `Sun270566.Root.realize`, `Sun270566.primitive`, `Sun270566.inverse_v`, `Sun270566.encode`, `Sun270566.positive_iff`, `Sun270566.Root.Matches.gcd`, `Sun270566.Root.same_of_matches`, `Sun270566.determinant`, `Sun270566.slope_det`, `Sun270566.det_up_to_sign`, `Sun270566.Root.eq_of_same`, `Sun270566.one_iff`, `Sun270566.reduction`, `Sun270566.checked`, `Sun270566.from_pool`, `Sun270566.from_twice`, `Sun270566.in_holes`, `Sun270566.coverage`, `Sun270566.quad_eq`, `Sun270566.zsum`, `Sun270566.yzsum`, `Sun270566.hits_rep`, `Sun270566.hits_rep'`, `Sun270566.double_not_one`, `Sun270566.finite_range`, `Sun270566.sunFourth_iff`, `Sun270566.sunFourth_of_target`

**Closeness (self-estimate).** 10/100

**Recorded Lean result.** No Lean error in the partial results. The uniform existence and multiplicity statements for the unbounded range remain unproved.

**Dead-end summary.**

DEAD END: The positivity assertion alone settles Zhi-Wei Sun's 2015 conjecture on representations involving fourth powers, published as Conjecture 1.2(iv) in [J. Number Theory 171 (2017), 275–283](https://doi.org/10.1016/j.jnt.2016.07.024). See [the author's text, p. 3](http://maths.nju.edu.cn/~zwsun/173q.pdf#page=3) and [Riddles of Representations of Integers, slide 31](http://maths.nju.edu.cn/~zwsun/RepresentationRiddle.pdf#page=31).

That conjecture asks whether every nonnegative integer n has integers x,y,z satisfying
2n = 2x⁴ + y(3y+1) + z(7z+1).
For each n, positive cardinality supplies a triple. Cast x to an integer and use evenness of both products. Conversely, taking |x| preserves the fourth power. Thus this published conjecture is equivalent to the first conjunct alone. The second conjunct additionally requires at least two representations outside the given list. The implications are checked in Sun270566.sunFourth_of_target and Sun270566.sunFourth_iff.

Sun270566.reduction gives an exact criterion. Consider x ≥ 0, g,m > 0 and a residue r modulo m up to sign satisfying
84(n−x⁴)+5 = g²m and m ∣ r²+21.
One class suffices for positivity, and two inequivalent classes suffice for multiplicity. For the constructive direction, two points of the integer square [0,⌊√m⌋]² have equal 7i−rj modulo m. Their nonzero difference (u,v) satisfies 7u²+3v² = km with 1 ≤ k ≤ 10. Modulo 3, 4 and 7 after scaling by g², only 2 and 8 survive. For 8 halve both coordinates. After scaling and choosing signs the result gives the desired triple. A determinant bound proves uniqueness for a given class.

Sun270566.finite_range proves both conjuncts for n ≤ 1000000 by bitwise unions and intersections of shifted supports. The missing step for n > 1000000 is a uniform proof that there are two inequivalent classes. Existence of even one for every such n, together with the finite theorem, would settle Conjecture 1.2(iv).

**Logged details.**

- 2026-12-14T11:05:12Z · released · 17m

**Lean files.** [`Bit.lean`](lean/unverified/Bit.lean), [`Checks.lean`](lean/unverified/Checks.lean), [`Work.lean`](lean/Work.lean), [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Bit.lean`](lean/unverified/Bit.lean)

**unverified — fails.**

First error

> typeclass instance problem is stuck
>   Membership ℕ ?m.1
> 
> Note: Lean will not try to resolve this typeclass instance problem because the second type argument to `Membership` is a metavariable. This argument must be fully determined before Lean will try to resolve the typeclass.
> 
> Hint: Adding type annotations and supplying implicit arguments to functions can give Lean more information for typeclass resolution. For example, if you have a variable `x` that you intend to be a `Nat`, but Lean reports it as having an unresolved type like `?m`, replacing `x` with `(x : Nat)` can get typeclass resolution un-stuck.

- `checked` · line 29 · unverified · axioms unavailable

```lean
lemma checked : hitsX &&& (doubleHits ||| holes) &&& mask = mask
```

- `from_pool` · line 32 · unverified · axioms unavailable

```lean
lemma from_pool {f : ℕ → ℕ} {b k n : ℕ} (h : (pool f b k).testBit n) :
    ∃ i < k, ∃ m, b.testBit m ∧ n = f i + m
```

- `from_twice` · line 44 · unverified · axioms unavailable

```lean
lemma from_twice {f : ℕ → ℕ} {b k n : ℕ} (h : (twice f b k).testBit n) :
    ∃ i j m t, i ≠ j ∧ b.testBit m ∧ n = f i + m ∧ b.testBit t ∧ n = f j + t
```

- `in_holes` · line 56 · unverified · axioms unavailable

```lean
lemma in_holes {n : ℕ} (h : holes.testBit n) : n ∈ exceptional
```

- `coverage` · line 63 · unverified · axioms unavailable

```lean
lemma coverage {n : ℕ} (hn : n ≤ 1000000) :
    hitsX.testBit n ∧ (doubleHits.testBit n ∨ n ∈ exceptional)
```

### [`Checks.lean`](lean/unverified/Checks.lean)

**unverified — fails.**

First error

> Unknown constant `IsCoprime.of_dvd_right`

No named theorems or lemmas found.

### [`Work.lean`](lean/Work.lean)

**verified.**

- `Sun270566.half_exact` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.half_exact (t : ℤ) : t * (3 * t + 1) / 2 * 2 = t * (3 * t + 1) ∧ t * (7 * t + 1) / 2 * 2 = t * (7 * t + 1)
```

- `Sun270566.complete` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.complete {n x : ℕ} {y z : ℤ} :
  (x, y, z) ∈ reps n ↔ 7 * (6 * y + 1) ^ 2 + 3 * (14 * z + 1) ^ 2 = 2 * target n x
```

- `Sun270566.reps_finite` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.reps_finite (n : ℕ) : (reps n).Finite
```

- `Sun270566.residues` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.residues (a : ℤ) :
  (a ^ 2 % 3 = 0 ∨ a ^ 2 % 3 = 1) ∧
    (a ^ 2 % 7 = 0 ∨ a ^ 2 % 7 = 1 ∨ a ^ 2 % 7 = 2 ∨ a ^ 2 % 7 = 4) ∧
      (a % 2 = 0 ∧ (a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 4) ∨ a % 2 = 1 ∧ a ^ 2 % 8 = 1)
```

- `Sun270566.multiplier` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.multiplier {u v k t : ℤ} (h : 7 * u ^ 2 + 3 * v ^ 2 = k * (84 * t + 5)) (hl : 1 ≤ k) (hu : k ≤ 10) :
  k = 2 ∨ k = 8
```

- `Sun270566.signs` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.signs {u v : ℤ} {n x : ℕ} (h : 7 * u ^ 2 + 3 * v ^ 2 = 2 * target n x) :
  ∃ y z, (x, y, z) ∈ reps n ∧ (6 * y + 1 = u ∨ 6 * y + 1 = -u) ∧ (14 * z + 1 = v ∨ 14 * z + 1 = -v)
```

- `Sun270566.box` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.box {m : ℤ} (hm : 0 < m) (r : ℤ) : ∃ u v, (u ≠ 0 ∨ v ≠ 0) ∧ u ^ 2 ≤ m ∧ v ^ 2 ≤ m ∧ m ∣ 7 * u - r * v
```

- `Sun270566.coprime14` · line 150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.coprime14 {n x : ℕ} {g m : ℤ} (h : target n x = g ^ 2 * m) : IsCoprime m 14
```

- `Sun270566.short_vector` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.short_vector {n x : ℕ} {g m r : ℤ} (hm : 0 < m) (h : target n x = g ^ 2 * m) (hr : m ∣ r ^ 2 + 21) :
  ∃ u v, 7 * u ^ 2 + 3 * v ^ 2 = 2 * m ∧ m ∣ 7 * u - r * v
```

- `Sun270566.Root.hg` · line 194 · verified · axioms `propext`

```lean
Sun270566.Root.hg {n : ℕ} (self : Root n) : 0 < self.g
```

- `Sun270566.Root.hm` · line 195 · verified · axioms `propext`

```lean
Sun270566.Root.hm {n : ℕ} (self : Root n) : 0 < self.m
```

- `Sun270566.Root.eqn` · line 196 · verified · axioms `propext`

```lean
Sun270566.Root.eqn {n : ℕ} (self : Root n) : target n self.x = self.g ^ 2 * self.m
```

- `Sun270566.Root.root` · line 197 · verified · axioms `propext`

```lean
Sun270566.Root.root {n : ℕ} (self : Root n) : self.m ∣ self.r ^ 2 + 21
```

- `Sun270566.Root.realize` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.Root.realize {n : ℕ} (A : Root n) : ∃ p ∈ reps n, A.Matches p
```

- `Sun270566.primitive` · line 224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.primitive {g u v z m r : ℤ} (hv : 14 * z + 1 = g * v) (hm : 0 < m) (h : 7 * u ^ 2 + 3 * v ^ 2 = 2 * m)
  (hr : m ∣ r ^ 2 + 21) (hs : m ∣ 7 * u - r * v) : IsCoprime u v
```

- `Sun270566.inverse_v` · line 235 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.inverse_v {u v m g z : ℤ} (hv : 14 * z + 1 = g * v) (h : 7 * u ^ 2 + 3 * v ^ 2 = 2 * m) (hc : IsCoprime u v) :
  IsCoprime m v
```

- `Sun270566.encode` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.encode {n : ℕ} {p : ℕ × ℤ × ℤ} (hp : p ∈ reps n) : ∃ A, A.Matches p
```

- `Sun270566.positive_iff` · line 282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.positive_iff (n : ℕ) : 0 < a n ↔ Nonempty (Root n)
```

- `Sun270566.Root.Matches.gcd` · line 294 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.Root.Matches.gcd {n : ℕ} {p : ℕ × ℤ × ℤ} {A : Root n} (hp : A.Matches p) :
  ↑((6 * p.2.1 + 1).gcd (14 * p.2.2 + 1)) = A.g
```

- `Sun270566.Root.same_of_matches` · line 305 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.Root.same_of_matches {n : ℕ} {p : ℕ × ℤ × ℤ} {A B : Root n} (ha : A.Matches p) (hb : B.Matches p) : A.Same B
```

- `Sun270566.determinant` · line 337 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.determinant {m u v w t : ℤ} (hm : 0 < m) (h : 7 * u ^ 2 + 3 * v ^ 2 = 2 * m)
  (h' : 7 * w ^ 2 + 3 * t ^ 2 = 2 * m) (hd : m ∣ u * t - w * v) : u ^ 2 = w ^ 2 ∧ v ^ 2 = t ^ 2
```

- `Sun270566.slope_det` · line 354 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.slope_det {m r s u v w t : ℤ} (ha : m ∣ 7 * u - r * v) (hb : m ∣ 7 * w - s * t) (he : m ∣ r - s)
  (hc : IsCoprime m 14) : m ∣ u * t - w * v
```

- `Sun270566.det_up_to_sign` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.det_up_to_sign {m r s u v w t : ℤ} (ha : m ∣ 7 * u - r * v ∨ m ∣ 7 * u + r * v)
  (hb : m ∣ 7 * w - s * t ∨ m ∣ 7 * w + s * t) (he : m ∣ r - s ∨ m ∣ r + s) (hc : IsCoprime m 14) (hm : 0 < m)
  (h : 7 * u ^ 2 + 3 * v ^ 2 = 2 * m) (h' : 7 * w ^ 2 + 3 * t ^ 2 = 2 * m) : u ^ 2 = w ^ 2 ∧ v ^ 2 = t ^ 2
```

- `Sun270566.Root.eq_of_same` · line 384 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.Root.eq_of_same {n : ℕ} {p q : ℕ × ℤ × ℤ} {A B : Root n} (ha : A.Matches p) (hb : B.Matches q)
  (he : A.Same B) : p = q
```

- `Sun270566.one_iff` · line 398 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.one_iff (n : ℕ) : a n = 1 ↔ Nonempty (Root n) ∧ ∀ (A B : Root n), A.Same B
```

- `Sun270566.reduction` · line 427 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.reduction (n : ℕ) :
  0 < a n ∧ (a n = 1 → n ∈ exceptional) ↔ Nonempty (Root n) ∧ (n ∉ exceptional → ∃ A B, ¬A.Same B)
```

- `Sun270566.checked` · line 469 · verified · axioms `propext`

```lean
Sun270566.checked : hitsX &&& (doubleHits ||| holes) &&& mask = mask
```

- `Sun270566.from_pool` · line 472 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.from_pool {f : ℕ → ℕ} {b k n : ℕ} (h : (pool f b k).testBit n = true) :
  ∃ i < k, ∃ m, b.testBit m = true ∧ n = f i + m
```

- `Sun270566.from_twice` · line 484 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.from_twice {f : ℕ → ℕ} {b k n : ℕ} (h : (twice f b k).testBit n = true) :
  ∃ i j m t, i ≠ j ∧ b.testBit m = true ∧ n = f i + m ∧ b.testBit t = true ∧ n = f j + t
```

- `Sun270566.in_holes` · line 496 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.in_holes {n : ℕ} (h : holes.testBit n = true) : n ∈ exceptional
```

- `Sun270566.coverage` · line 503 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.coverage {n : ℕ} (hn : n ≤ 1000000) : hitsX.testBit n = true ∧ (doubleHits.testBit n = true ∨ n ∈ exceptional)
```

- `Sun270566.quad_eq` · line 515 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.quad_eq {c : ℕ} (hc : 1 ≤ c) (b i : ℕ) : ↑(quad c b i) = (↑i - ↑b) * (↑c * (↑i - ↑b) + 1) / 2
```

- `Sun270566.zsum` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.zsum {m : ℕ} (h : hitsZ.testBit m = true) : ∃ z, z * (7 * z + 1) / 2 = ↑m
```

- `Sun270566.yzsum` · line 532 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.yzsum {m : ℕ} (h : hitsY.testBit m = true) : ∃ y z, y * (3 * y + 1) / 2 + z * (7 * z + 1) / 2 = ↑m
```

- `Sun270566.hits_rep` · line 539 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.hits_rep {x m n : ℕ} (h : hitsY.testBit m = true) (he : n = fourth x + m) : ∃ y z, (x, y, z) ∈ reps n
```

- `Sun270566.hits_rep'` · line 546 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.hits_rep' {x i m k n : ℕ} (h : hitsZ.testBit m = true) (he : k = quad 3 817 i + m) (hk : n = fourth x + k) :
  ∃ z, (x, ↑i - 817, z) ∈ reps n
```

- `Sun270566.double_not_one` · line 554 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.double_not_one {n : ℕ} (h : doubleHits.testBit n = true) : a n ≠ 1
```

- `Sun270566.finite_range` · line 573 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.finite_range {n : ℕ} (hn : n ≤ 1000000) : 0 < a n ∧ (a n = 1 → n ∈ exceptional)
```

- `Sun270566.sunFourth_iff` · line 586 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.sunFourth_iff : sunFourth ↔ ∀ (n : ℕ), 0 < a n
```

- `Sun270566.sunFourth_of_target` · line 600 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.sunFourth_of_target (h : ∀ (n : ℕ), 0 < a n ∧ (a n = 1 → n ∈ exceptional)) : sunFourth
```

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `Sun270566.half_exact` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.half_exact (t : ℤ) : t * (3 * t + 1) / 2 * 2 = t * (3 * t + 1) ∧ t * (7 * t + 1) / 2 * 2 = t * (7 * t + 1)
```

- `Sun270566.complete` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.complete {n x : ℕ} {y z : ℤ} :
  (x, y, z) ∈ Sun270566.reps n ↔ 7 * (6 * y + 1) ^ 2 + 3 * (14 * z + 1) ^ 2 = 2 * Sun270566.target n x
```

- `Sun270566.reps_finite` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.reps_finite (n : ℕ) : (Sun270566.reps n).Finite
```

- `Sun270566.residues` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.residues (a : ℤ) :
  (a ^ 2 % 3 = 0 ∨ a ^ 2 % 3 = 1) ∧
    (a ^ 2 % 7 = 0 ∨ a ^ 2 % 7 = 1 ∨ a ^ 2 % 7 = 2 ∨ a ^ 2 % 7 = 4) ∧
      (a % 2 = 0 ∧ (a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 4) ∨ a % 2 = 1 ∧ a ^ 2 % 8 = 1)
```

- `Sun270566.multiplier` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.multiplier {u v k t : ℤ} (h : 7 * u ^ 2 + 3 * v ^ 2 = k * (84 * t + 5)) (hl : 1 ≤ k) (hu : k ≤ 10) :
  k = 2 ∨ k = 8
```

- `Sun270566.signs` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.signs {u v : ℤ} {n x : ℕ} (h : 7 * u ^ 2 + 3 * v ^ 2 = 2 * Sun270566.target n x) :
  ∃ y z, (x, y, z) ∈ Sun270566.reps n ∧ (6 * y + 1 = u ∨ 6 * y + 1 = -u) ∧ (14 * z + 1 = v ∨ 14 * z + 1 = -v)
```

- `Sun270566.box` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.box {m : ℤ} (hm : 0 < m) (r : ℤ) : ∃ u v, (u ≠ 0 ∨ v ≠ 0) ∧ u ^ 2 ≤ m ∧ v ^ 2 ≤ m ∧ m ∣ 7 * u - r * v
```

- `Sun270566.coprime14` · line 150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.coprime14 {n x : ℕ} {g m : ℤ} (h : Sun270566.target n x = g ^ 2 * m) : IsCoprime m 14
```

- `Sun270566.short_vector` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.short_vector {n x : ℕ} {g m r : ℤ} (hm : 0 < m) (h : Sun270566.target n x = g ^ 2 * m) (hr : m ∣ r ^ 2 + 21) :
  ∃ u v, 7 * u ^ 2 + 3 * v ^ 2 = 2 * m ∧ m ∣ 7 * u - r * v
```

- `Sun270566.Root.hg` · line 194 · verified · axioms `propext`

```lean
Sun270566.Root.hg {n : ℕ} (self : Sun270566.Root n) : 0 < self.g
```

- `Sun270566.Root.hm` · line 195 · verified · axioms `propext`

```lean
Sun270566.Root.hm {n : ℕ} (self : Sun270566.Root n) : 0 < self.m
```

- `Sun270566.Root.eqn` · line 196 · verified · axioms `propext`

```lean
Sun270566.Root.eqn {n : ℕ} (self : Sun270566.Root n) : Sun270566.target n self.x = self.g ^ 2 * self.m
```

- `Sun270566.Root.root` · line 197 · verified · axioms `propext`

```lean
Sun270566.Root.root {n : ℕ} (self : Sun270566.Root n) : self.m ∣ self.r ^ 2 + 21
```

- `Sun270566.Root.realize` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.Root.realize {n : ℕ} (A : Sun270566.Root n) : ∃ p ∈ Sun270566.reps n, A.Matches p
```

- `Sun270566.primitive` · line 224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.primitive {g u v z m r : ℤ} (hv : 14 * z + 1 = g * v) (hm : 0 < m) (h : 7 * u ^ 2 + 3 * v ^ 2 = 2 * m)
  (hr : m ∣ r ^ 2 + 21) (hs : m ∣ 7 * u - r * v) : IsCoprime u v
```

- `Sun270566.inverse_v` · line 235 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.inverse_v {u v m g z : ℤ} (hv : 14 * z + 1 = g * v) (h : 7 * u ^ 2 + 3 * v ^ 2 = 2 * m) (hc : IsCoprime u v) :
  IsCoprime m v
```

- `Sun270566.encode` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.encode {n : ℕ} {p : ℕ × ℤ × ℤ} (hp : p ∈ Sun270566.reps n) : ∃ A, A.Matches p
```

- `Sun270566.positive_iff` · line 282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.positive_iff (n : ℕ) : 0 < OMA.S_oeis_a270566.a n ↔ Nonempty (Sun270566.Root n)
```

- `Sun270566.Root.Matches.gcd` · line 294 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.Root.Matches.gcd {n : ℕ} {p : ℕ × ℤ × ℤ} {A : Sun270566.Root n} (hp : A.Matches p) :
  ↑((6 * p.2.1 + 1).gcd (14 * p.2.2 + 1)) = A.g
```

- `Sun270566.Root.same_of_matches` · line 305 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.Root.same_of_matches {n : ℕ} {p : ℕ × ℤ × ℤ} {A B : Sun270566.Root n} (ha : A.Matches p) (hb : B.Matches p) :
  A.Same B
```

- `Sun270566.determinant` · line 337 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.determinant {m u v w t : ℤ} (hm : 0 < m) (h : 7 * u ^ 2 + 3 * v ^ 2 = 2 * m)
  (h' : 7 * w ^ 2 + 3 * t ^ 2 = 2 * m) (hd : m ∣ u * t - w * v) : u ^ 2 = w ^ 2 ∧ v ^ 2 = t ^ 2
```

- `Sun270566.slope_det` · line 354 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.slope_det {m r s u v w t : ℤ} (ha : m ∣ 7 * u - r * v) (hb : m ∣ 7 * w - s * t) (he : m ∣ r - s)
  (hc : IsCoprime m 14) : m ∣ u * t - w * v
```

- `Sun270566.det_up_to_sign` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.det_up_to_sign {m r s u v w t : ℤ} (ha : m ∣ 7 * u - r * v ∨ m ∣ 7 * u + r * v)
  (hb : m ∣ 7 * w - s * t ∨ m ∣ 7 * w + s * t) (he : m ∣ r - s ∨ m ∣ r + s) (hc : IsCoprime m 14) (hm : 0 < m)
  (h : 7 * u ^ 2 + 3 * v ^ 2 = 2 * m) (h' : 7 * w ^ 2 + 3 * t ^ 2 = 2 * m) : u ^ 2 = w ^ 2 ∧ v ^ 2 = t ^ 2
```

- `Sun270566.Root.eq_of_same` · line 384 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.Root.eq_of_same {n : ℕ} {p q : ℕ × ℤ × ℤ} {A B : Sun270566.Root n} (ha : A.Matches p) (hb : B.Matches q)
  (he : A.Same B) : p = q
```

- `Sun270566.one_iff` · line 398 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.one_iff (n : ℕ) :
  OMA.S_oeis_a270566.a n = 1 ↔ Nonempty (Sun270566.Root n) ∧ ∀ (A B : Sun270566.Root n), A.Same B
```

- `Sun270566.reduction` · line 427 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.reduction (n : ℕ) :
  0 < OMA.S_oeis_a270566.a n ∧ (OMA.S_oeis_a270566.a n = 1 → n ∈ Sun270566.exceptional) ↔
    Nonempty (Sun270566.Root n) ∧ (n ∉ Sun270566.exceptional → ∃ A B, ¬A.Same B)
```

- `Sun270566.checked` · line 469 · verified · axioms `propext`

```lean
Sun270566.checked : Sun270566.hitsX &&& (Sun270566.doubleHits ||| Sun270566.holes) &&& Sun270566.mask = Sun270566.mask
```

- `Sun270566.from_pool` · line 472 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.from_pool {f : ℕ → ℕ} {b k n : ℕ} (h : (Sun270566.pool f b k).testBit n = true) :
  ∃ i < k, ∃ m, b.testBit m = true ∧ n = f i + m
```

- `Sun270566.from_twice` · line 484 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.from_twice {f : ℕ → ℕ} {b k n : ℕ} (h : (Sun270566.twice f b k).testBit n = true) :
  ∃ i j m t, i ≠ j ∧ b.testBit m = true ∧ n = f i + m ∧ b.testBit t = true ∧ n = f j + t
```

- `Sun270566.in_holes` · line 496 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.in_holes {n : ℕ} (h : Sun270566.holes.testBit n = true) : n ∈ Sun270566.exceptional
```

- `Sun270566.coverage` · line 503 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.coverage {n : ℕ} (hn : n ≤ 1000000) :
  Sun270566.hitsX.testBit n = true ∧ (Sun270566.doubleHits.testBit n = true ∨ n ∈ Sun270566.exceptional)
```

- `Sun270566.quad_eq` · line 515 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.quad_eq {c : ℕ} (hc : 1 ≤ c) (b i : ℕ) : ↑(Sun270566.quad c b i) = (↑i - ↑b) * (↑c * (↑i - ↑b) + 1) / 2
```

- `Sun270566.zsum` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.zsum {m : ℕ} (h : Sun270566.hitsZ.testBit m = true) : ∃ z, z * (7 * z + 1) / 2 = ↑m
```

- `Sun270566.yzsum` · line 532 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.yzsum {m : ℕ} (h : Sun270566.hitsY.testBit m = true) : ∃ y z, y * (3 * y + 1) / 2 + z * (7 * z + 1) / 2 = ↑m
```

- `Sun270566.hits_rep` · line 539 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.hits_rep {x m n : ℕ} (h : Sun270566.hitsY.testBit m = true) (he : n = Sun270566.fourth x + m) :
  ∃ y z, (x, y, z) ∈ Sun270566.reps n
```

- `Sun270566.hits_rep'` · line 546 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.hits_rep' {x i m k n : ℕ} (h : Sun270566.hitsZ.testBit m = true) (he : k = Sun270566.quad 3 817 i + m)
  (hk : n = Sun270566.fourth x + k) : ∃ z, (x, ↑i - 817, z) ∈ Sun270566.reps n
```

- `Sun270566.double_not_one` · line 554 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.double_not_one {n : ℕ} (h : Sun270566.doubleHits.testBit n = true) : OMA.S_oeis_a270566.a n ≠ 1
```

- `Sun270566.finite_range` · line 573 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.finite_range {n : ℕ} (hn : n ≤ 1000000) :
  0 < OMA.S_oeis_a270566.a n ∧ (OMA.S_oeis_a270566.a n = 1 → n ∈ Sun270566.exceptional)
```

- `Sun270566.sunFourth_iff` · line 586 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.sunFourth_iff : Sun270566.sunFourth ↔ ∀ (n : ℕ), 0 < OMA.S_oeis_a270566.a n
```

- `Sun270566.sunFourth_of_target` · line 600 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Sun270566.sunFourth_of_target
  (h : ∀ (n : ℕ), 0 < OMA.S_oeis_a270566.a n ∧ (OMA.S_oeis_a270566.a n = 1 → n ∈ Sun270566.exceptional)) :
  Sun270566.sunFourth
```

## Beaten and unfiled work

- [`oeis-a270566.lean`](unfiled/oeis-a270566.lean) · unfiled · Proof attempt for A270566: Number of ordered ways to write n as x^4 + y*(3y+1)/2 + z*(7z+1)/2, where x, y and z are integers with x nonnegative. · `type_of% @OMA.S_oeis_a270566.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
