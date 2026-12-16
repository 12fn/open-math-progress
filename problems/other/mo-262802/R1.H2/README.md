# mo-262802.R1.H2

[Left to Solve](https://lefttosolve.com/p/mo-262802.R1.H2)

Status · **in progress**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-15T10:45:08Z
- Time spent · 29 min
- Outcome · checkpoint → promoted

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** 15/100

**Dead-end summary.**

No surviving summary.

**Logged details.**

- 2026-12-15T10:45:08Z · checkpoint · round 1 · closeness 15 · new-lemmas 64 · continue 1 · stall 0 · 29m
- 2026-12-15T10:45:23Z · promoted · 29m · closeness 15 · lemmas 64

**Lean files.** [`all.lean`](lean/all.lean), [`bounds.lean`](lean/bounds.lean), [`combined.lean`](lean/combined.lean), [`core.lean`](lean/core.lean), [`four.lean`](lean/four.lean), [`joined.lean`](lean/joined.lean), [`ltecheck.lean`](lean/unverified/ltecheck.lean), [`more.lean`](lean/unverified/more.lean), [`prop.lean`](lean/prop.lean), [`query.lean`](lean/unverified/query.lean), [`Salvage.lean`](lean/Salvage.lean), [`scout-mo-262802.R1.H2.lean`](lean/unverified/scout-mo-262802.R1.H2.lean), [`separate.lean`](lean/separate.lean), [`sharp.lean`](lean/sharp.lean), [`units.lean`](lean/unverified/units.lean), [`updated.lean`](lean/updated.lean)

## Lemma index

### [`all.lean`](lean/all.lean)

**verified.**

- `Nonprimitive262802.split_common` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.split_common {x z : ℕ} (hx : 0 < x) (hxz : x < z) (hn : ¬x.Coprime z)
  (hv : ∀ (p : ℕ), Nat.Prime p → p ∣ x → p ∣ z → padicValNat p x = padicValNat p z) :
  ∃ g X Z, 1 < g ∧ 0 < X ∧ X < Z ∧ x = g * X ∧ z = g * Z ∧ X.Coprime Z ∧ g.Coprime X ∧ g.Coprime Z
```

- `Nonprimitive262802.cancel_common` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.cancel_common {x z g X Z b c : ℕ} (hg : 1 < g) (ex : x = g * X) (ez : z = g * Z) (cg : g.Coprime Z)
  (hb : 0 < b) (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) :
  ∃ H D, g ^ c = H ^ b ∧ x + z = H * D ∧ x ^ b * X ^ c + D ^ b = Z ^ c ∧ g.Coprime D
```

- `Nonprimitive262802.reduce_bases` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.reduce_bases {g H x z X Z D b c : ℕ} (hg : 1 < g) (ex : x = g * X) (ez : z = g * Z) (hXZ : X < Z)
  (hb : 0 < b) (hbc : b < c) (eh : g ^ c = H ^ b) (ed : x + z = H * D) :
  ∃ w, 1 < w ∧ g = w ^ (b / b.gcd c) ∧ X + Z = w ^ (c / b.gcd c - b / b.gcd c) * D ∧ D < Z
```

- `Nonprimitive262802.power_gap` · line 89 · verified · axioms `propext`

```lean
Nonprimitive262802.power_gap {A B n : ℕ} (hab : A < B) (hn : 0 < n) : A ^ n + B ^ (n - 1) ≤ B ^ n
```

- `Nonprimitive262802.root_gap` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.root_gap {A Z D b c d s : ℕ} (hb : 0 < b) (hbc : b < c) (hd : 0 < d) (hD : 0 < D) (hDZ : D < Z)
  (ec : c = s * d) (eqn : A ^ d + D ^ b = Z ^ c) : c - b < s
```

- `Nonprimitive262802.exponent_gap` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.exponent_gap {x X Z D b c : ℕ} (hb : 0 < b) (hbc : b < c) (hD : 0 < D) (hDZ : D < Z)
  (eqn : x ^ b * X ^ c + D ^ b = Z ^ c) : c - b < c / b.gcd c
```

- `Nonprimitive262802.root_interval` · line 121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.root_interval {x X Z D b c : ℕ} (hb : 0 < b) (hbc : b < c) (hD : 0 < D) (hDZ : D < Z)
  (eqn : x ^ b * X ^ c + D ^ b = Z ^ c) : (Z - 1) ^ c < x ^ b * X ^ c ∧ x ^ b * X ^ c < Z ^ c
```

- `Nonprimitive262802.exponent_divisor_bound` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.exponent_divisor_bound {b c : ℕ} (hb : 0 < b) (hbc : b < c) (gap : c - b < c / b.gcd c) :
  b.gcd c ≤ b / b.gcd c
```

- `Nonprimitive262802.far_coprime` · line 146 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.far_coprime {b c : ℕ} (hb : 0 < b) (hfar : 2 * b ≤ c) (gap : c - b < c / b.gcd c) : b.Coprime c
```

- `Nonprimitive262802.base_bound` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.base_bound {x X Z D b c : ℕ} (hx : 1 < x) (hb : 0 < b) (hbc : b < c) (hD : 0 < D) (hDZ : D < Z)
  (eqn : x ^ b * X ^ c + D ^ b = Z ^ c) : Z ≤ x * X
```

- `Nonprimitive262802.Reduced.hg` · line 169 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hg {x z b c : ℕ} (self : Reduced x z b c) : 1 < self.g
```

- `Nonprimitive262802.Reduced.hX` · line 170 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hX {x z b c : ℕ} (self : Reduced x z b c) : 0 < self.X
```

- `Nonprimitive262802.Reduced.hXZ` · line 171 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hXZ {x z b c : ℕ} (self : Reduced x z b c) : self.X < self.Z
```

- `Nonprimitive262802.Reduced.hw` · line 172 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hw {x z b c : ℕ} (self : Reduced x z b c) : 1 < self.w
```

- `Nonprimitive262802.Reduced.hD` · line 173 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hD {x z b c : ℕ} (self : Reduced x z b c) : 0 < self.D
```

- `Nonprimitive262802.Reduced.hDZ` · line 174 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hDZ {x z b c : ℕ} (self : Reduced x z b c) : self.D < self.Z
```

- `Nonprimitive262802.Reduced.ex` · line 175 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.ex {x z b c : ℕ} (self : Reduced x z b c) : x = self.g * self.X
```

- `Nonprimitive262802.Reduced.ez` · line 176 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.ez {x z b c : ℕ} (self : Reduced x z b c) : z = self.g * self.Z
```

- `Nonprimitive262802.Reduced.cop` · line 177 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.cop {x z b c : ℕ} (self : Reduced x z b c) : self.X.Coprime self.Z
```

- `Nonprimitive262802.Reduced.cgx` · line 178 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.cgx {x z b c : ℕ} (self : Reduced x z b c) : self.g.Coprime self.X
```

- `Nonprimitive262802.Reduced.cgz` · line 179 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.cgz {x z b c : ℕ} (self : Reduced x z b c) : self.g.Coprime self.Z
```

- `Nonprimitive262802.Reduced.cgd` · line 180 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.cgd {x z b c : ℕ} (self : Reduced x z b c) : self.g.Coprime self.D
```

- `Nonprimitive262802.Reduced.eg` · line 181 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.eg {x z b c : ℕ} (self : Reduced x z b c) : self.g = self.w ^ (b / b.gcd c)
```

- `Nonprimitive262802.Reduced.sum` · line 182 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.sum {x z b c : ℕ} (self : Reduced x z b c) :
  self.X + self.Z = self.w ^ (c / b.gcd c - b / b.gcd c) * self.D
```

- `Nonprimitive262802.Reduced.eqn` · line 183 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.eqn {x z b c : ℕ} (self : Reduced x z b c) : x ^ b * self.X ^ c + self.D ^ b = self.Z ^ c
```

- `Nonprimitive262802.Reduced.hb` · line 184 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hb {x z b c : ℕ} (self : Reduced x z b c) : 0 < b
```

- `Nonprimitive262802.Reduced.hbc` · line 185 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hbc {x z b c : ℕ} (self : Reduced x z b c) : b < c
```

- `Nonprimitive262802.normalize_solution` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.normalize_solution {x z b c : ℕ} (hx : 0 < x) (hxz : x < z) (hb : 0 < b) (hbc : b < c)
  (hn : ¬x.Coprime z) (hv : ∀ (p : ℕ), Nat.Prime p → p ∣ x → p ∣ z → padicValNat p x = padicValNat p z)
  (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) : Nonempty (Reduced x z b c)
```

- `Nonprimitive262802.Reduced.gap` · line 203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.gap {x z b c : ℕ} (R : Reduced x z b c) : c - b < c / b.gcd c
```

- `Nonprimitive262802.Reduced.x_large` · line 207 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.x_large {x z b c : ℕ} (R : Reduced x z b c) : 1 < x
```

- `Nonprimitive262802.Reduced.z_bound` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.z_bound {x z b c : ℕ} (R : Reduced x z b c) : z ≤ x ^ 2
```

- `Nonprimitive262802.Reduced.sum_power` · line 216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.sum_power {x z b c : ℕ} (R : Reduced x z b c) : x + z = R.w ^ (c / b.gcd c) * R.D
```

- `Nonprimitive262802.Reduced.exponent_sizes` · line 225 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.exponent_sizes {x z b c : ℕ} (R : Reduced x z b c) :
  2 ^ (b / b.gcd c) ≤ x ∧ 2 ^ (c / b.gcd c) ≤ x + x ^ 2 ∧ b.gcd c ≤ b / b.gcd c
```

- `Nonprimitive262802.Reduced.wide_sizes` · line 236 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.wide_sizes {x z b c : ℕ} (R : Reduced x z b c) (hfar : 2 * b ≤ c) :
  R.g = R.w ^ b ∧ R.g ≤ R.X + R.Z ∧ (R.Z - 1) ^ 2 < R.g * R.X ^ 3
```

- `Nonprimitive262802.Reduced.wide_bound` · line 256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.wide_bound {x z b c : ℕ} (R : Reduced x z b c) (hfar : 2 * b ≤ c) :
  R.g < R.X ^ 3 + 2 * R.X + 2
```

- `Nonprimitive262802.Reduced.wide_nonproportional` · line 268 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.wide_nonproportional {x z b c : ℕ} (R : Reduced x z b c) (hfar : 2 * b ≤ c)
  (h1 : b = 1 → ¬x ∣ z) : 1 < R.X
```

- `Nonprimitive262802.quadratic_truncation` · line 296 · verified · axioms `propext`

```lean
Nonprimitive262802.quadratic_truncation.{u_1} {A : Type u_1} [CommRing A] {t : A} (ht : t ^ 3 = 0) (b : ℕ) :
  (1 + t) ^ b = 1 + ↑b * t + ↑(b.choose 2) * t ^ 2
```

- `Nonprimitive262802.triangle_square` · line 305 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.triangle_square (b : ℕ) : b.choose 2 + (b + 1).choose 2 = b ^ 2
```

- `Nonprimitive262802.consecutive_identity` · line 313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.consecutive_identity.{u_1} {A : Type u_1} [CommRing A] {x z : A} {b : ℕ} (hb : 0 < b) (hu : IsUnit z)
  (hx : x ^ 3 = 0) (eqn : x ^ (b + (b + 1)) + (x + z) ^ b = z ^ (b + 1)) : z + ↑((b + 1).choose 2) * x ^ 2 = 1 + ↑b * x
```

- `Nonprimitive262802.consecutive_mod` · line 340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.consecutive_mod {x z X b : ℕ} (hb : 0 < b) (div : X ∣ x) (cop : z.Coprime X)
  (eqn : x ^ (b + (b + 1)) + (x + z) ^ b = z ^ (b + 1)) : z + (b + 1).choose 2 * x ^ 2 ≡ 1 + b * x [MOD X ^ 3]
```

- `Nonprimitive262802.consecutive_size` · line 352 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.consecutive_size {x z X g b : ℕ} (hx : 1 < x) (hxz : x < z) (hz : z ≤ x ^ 2) (ex : x = g * X)
  (hm : z + (b + 1).choose 2 * x ^ 2 ≡ 1 + b * x [MOD X ^ 3]) : X < ((b + 1).choose 2 + 1) * g ^ 2
```

- `Nonprimitive262802.Reduced.consecutive_bound` · line 370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.consecutive_bound {x z b : ℕ} (R : Reduced x z b (b + 1))
  (eqn : x ^ (b + (b + 1)) + (x + z) ^ b = z ^ (b + 1)) : R.X < ((b + 1).choose 2 + 1) * R.g ^ 2
```

- `Nonprimitive262802.cube_sum_divisor` · line 380 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.cube_sum_divisor {w X Z D : ℕ} (sum : X + Z = w * D) (eqn : w ^ 4 * X ^ 5 + D ^ 2 = Z ^ 3) :
  w ∣ D ^ 2 + X ^ 3
```

- `Nonprimitive262802.small_cube_exclusion` · line 390 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.small_cube_exclusion {w Z D : ℕ} (hw : 1 < w) (hd : 0 < D) (sum : 1 + Z = w * D)
  (eqn : w ^ 4 + D ^ 2 = Z ^ 3) (est : (Z - 1) ^ 3 < w ^ 4) : False
```

- `Nonprimitive262802.Reduced.two_three` · line 414 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.two_three {x z : ℕ} (R : Reduced x z 2 3) : 1 < R.X
```

- `Nonprimitive262802.Reduced.not_proportional_two` · line 431 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.not_proportional_two {x z c : ℕ} (R : Reduced x z 2 c) : 1 < R.X
```

- `Nonprimitive262802.aux_polynomial` · line 439 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.aux_polynomial {t P Q R : ℚ} (ht : 0 < t) (hts : t ≤ 1 / 16) (hp : P = 6 + 4 * t + t ^ 2)
  (hq : Q = 108 + 136 * t + 66 * t ^ 2 + 12 * t ^ 3 + t ^ 4) (hr : R = 72 * P + t * Q) :
  6 ≤ P ∧ P ≤ 7 ∧ 0 < Q ∧ Q ≤ 128 ∧ 0 < R ∧ R ≤ 512 ∧ P ^ 3 = 216 + t * R
```

- `Nonprimitive262802.aux_identity` · line 462 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.aux_identity {t u x v L M F P Q R : ℚ} (hu : u ^ 3 = x * (1 - v)) (hut : u ^ 2 * t = 1 - v)
  (hl : L = M + F * v) (hm : M = u * P) (hp : P ^ 3 = 216 + t * R) (hr : R = 72 * P + t * Q) :
  L ^ 3 - 72 * L - 216 * x = u * t * Q + v * (F * (L ^ 2 + L * M + M ^ 2 - 72) - u * R - 216 * x)
```

- `Nonprimitive262802.aux_estimate` · line 472 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.aux_estimate {t u x v L F : ℚ} (ht : 0 < t) (hts : t ≤ 1 / 16) (hu1 : 1 ≤ u) (hux : u ≤ x / 16)
  (hut1 : u * t ≤ 1 / 4) (hv : 0 < v) (hf : 8 * x ≤ F) (hfv : F * v * u ^ 2 ≤ 9 / 64) (hu : u ^ 3 = x * (1 - v))
  (hut : u ^ 2 * t = 1 - v) (hl : L = u * (6 + 4 * t + t ^ 2) + F * v) :
  0 < L ^ 3 - 72 * L - 216 * x ∧ L ^ 3 - 72 * L - 216 * x < 64
```

- `Nonprimitive262802.rational_estimate` · line 523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.rational_estimate {x z : ℚ} (hx : 64 ≤ x) (hz0 : 0 < z) (hz : z ≤ x ^ 2)
  (eqn : x ^ 10 + (x + z) ^ 4 = z ^ 6) :
  have L := 2 * (z ^ 3 - x ^ 5) - z - 4 * x;
  0 < L ^ 3 - 72 * L - 216 * x ∧ L ^ 3 - 72 * L - 216 * x < 64
```

- `Nonprimitive262802.large_multiple` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.large_multiple {w : ℕ} {E J D : ℤ} (hw : 1 < w) (he : 0 < E)
  (eqn : E = ↑w ^ 6 * J + 72 * ↑w ^ 3 * D) : 64 ≤ E
```

- `Nonprimitive262802.large_four_six` · line 595 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.large_four_six {w x z X Z D : ℕ} (hw : 1 < w) (hx : 64 ≤ x) (hz0 : 0 < z) (hz : z ≤ x ^ 2)
  (ex : x = w ^ 2 * X) (ez : z = w ^ 2 * Z) (ed : x + z = w ^ 3 * D) (eqn : x ^ 10 + (x + z) ^ 4 = z ^ 6) : False
```

- `Nonprimitive262802.small_four_six` · line 619 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.small_four_six {x z : ℕ} (h4 : 4 ≤ x) (hx : x < 64) (hz : z ≤ x ^ 2)
  (eqn : x ^ 10 + (x + z) ^ 4 = z ^ 6) : False
```

- `Nonprimitive262802.Reduced.no_four_six` · line 638 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.no_four_six {x z : ℕ} (R : Reduced x z 4 6) (eqn : x ^ 10 + (x + z) ^ 4 = z ^ 6) : False
```

- `Nonprimitive262802.Reduced.four_coprime` · line 652 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.four_coprime {x z c : ℕ} (R : Reduced x z 4 c) (eqn : x ^ (4 + c) + (x + z) ^ 4 = z ^ c) :
  Nat.Coprime 4 c
```

- `Nonprimitive262802.unit_gap_coprime` · line 662 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.unit_gap_coprime {x X Z b c : ℕ} (hb : 0 < b) (hc : 0 < c) (hz : 1 < Z)
  (eqn : x ^ b * X ^ c + 1 = Z ^ c) : b.Coprime c
```

- `Nonprimitive262802.difference_divisor` · line 685 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.difference_divisor {w Z t a c : ℕ} (hz : 1 < Z) (ht : 2 ≤ t) (es : Z + 1 = w ^ t)
  (eqn : w ^ a + 1 = Z ^ c) : Z ≤ 3
```

- `Nonprimitive262802.unit_proportional` · line 708 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.unit_proportional {w Z b c : ℕ} (hw : 1 < w) (hz : 1 < Z) (hb : 2 ≤ b) (hc : b < c)
  (cop : b.Coprime c) (es : Z + 1 = w ^ (c - b)) (eqn : w ^ (b * b) + 1 = Z ^ c) : False
```

- `Nonprimitive262802.Reduced.proportional_bound` · line 749 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.proportional_bound {x z b c : ℕ} (R : Reduced x z b c) (h1 : b = 1 → ¬x ∣ z)
  (one : R.X = 1) : 2 ≤ R.D ∧ c * (c - b) < b ^ 2
```

- `Nonprimitive262802.exp_dominates` · line 795 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.exp_dominates {n : ℕ} (h : 5 ≤ n) : n ^ 2 + n < 2 ^ n
```

- `Nonprimitive262802.scaled_bound` · line 802 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.scaled_bound {d r s : ℕ} (hd : 2 ≤ d) (hrs : r < s) (gap : d * s - d * r < s) : d * s ≤ r ^ 2 + r
```

- `Nonprimitive262802.scaled_cases` · line 825 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.scaled_cases {d r s x : ℕ} (hd : 2 ≤ d) (hrs : r < s) (gap : d * s - d * r < s) (h3 : ¬3 ∣ d)
  (h4 : ¬4 ∣ d) (low : 2 ^ r ≤ x) (hi : x ≤ d * s) : d = 2 ∧ (r = 2 ∧ s = 3 ∨ r = 3 ∧ (s = 4 ∨ s = 5))
```

- `Nonprimitive262802.tiny_proportional` · line 849 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.tiny_proportional {g X x : ℕ} (hg : 1 < g) (hx : 0 < X) (ex : x = g * X) (cop : g.Coprime X)
  (h : x ≤ 4) : X = 1
```

- `Nonprimitive262802.Reduced.small_coprime_impossible` · line 858 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.small_coprime_impossible {x z b c : ℕ} (R : Reduced x z b c) (cop : b.Coprime c)
  (h1 : b = 1 → ¬x ∣ z) (h : x ≤ 4) : False
```

- `Nonprimitive262802.Reduced.c_lt_x` · line 875 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.c_lt_x {x z b c : ℕ} (R : Reduced x z b c) (h1 : b = 1 → ¬x ∣ z) (h3 : ¬3 ∣ b.gcd c)
  (h4 : ¬4 ∣ b.gcd c) (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) : c < x
```

### [`bounds.lean`](lean/bounds.lean)

**verified.**

- `Nonprimitive262802.exp_dominates` · line 3 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.exp_dominates {n : ℕ} (h : 5 ≤ n) : n ^ 2 + n < 2 ^ n
```

- `Nonprimitive262802.scaled_bound` · line 10 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.scaled_bound {d r s : ℕ} (hd : 2 ≤ d) (hrs : r < s) (gap : d * s - d * r < s) : d * s ≤ r ^ 2 + r
```

- `Nonprimitive262802.scaled_cases` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.scaled_cases {d r s x : ℕ} (hd : 2 ≤ d) (hrs : r < s) (gap : d * s - d * r < s) (h3 : ¬3 ∣ d)
  (h4 : ¬4 ∣ d) (low : 2 ^ r ≤ x) (hi : x ≤ d * s) : d = 2 ∧ (r = 2 ∧ s = 3 ∨ r = 3 ∧ (s = 4 ∨ s = 5))
```

- `Nonprimitive262802.tiny_proportional` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.tiny_proportional {g X x : ℕ} (hg : 1 < g) (hx : 0 < X) (ex : x = g * X) (cop : g.Coprime X)
  (h : x ≤ 4) : X = 1
```

### [`combined.lean`](lean/combined.lean)

**verified.**

- `Nonprimitive262802.split_common` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.split_common {x z : ℕ} (hx : 0 < x) (hxz : x < z) (hn : ¬x.Coprime z)
  (hv : ∀ (p : ℕ), Nat.Prime p → p ∣ x → p ∣ z → padicValNat p x = padicValNat p z) :
  ∃ g X Z, 1 < g ∧ 0 < X ∧ X < Z ∧ x = g * X ∧ z = g * Z ∧ X.Coprime Z ∧ g.Coprime X ∧ g.Coprime Z
```

- `Nonprimitive262802.cancel_common` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.cancel_common {x z g X Z b c : ℕ} (hg : 1 < g) (ex : x = g * X) (ez : z = g * Z) (cg : g.Coprime Z)
  (hb : 0 < b) (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) :
  ∃ H D, g ^ c = H ^ b ∧ x + z = H * D ∧ x ^ b * X ^ c + D ^ b = Z ^ c ∧ g.Coprime D
```

- `Nonprimitive262802.reduce_bases` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.reduce_bases {g H x z X Z D b c : ℕ} (hg : 1 < g) (ex : x = g * X) (ez : z = g * Z) (hXZ : X < Z)
  (hb : 0 < b) (hbc : b < c) (eh : g ^ c = H ^ b) (ed : x + z = H * D) :
  ∃ w, 1 < w ∧ g = w ^ (b / b.gcd c) ∧ X + Z = w ^ (c / b.gcd c - b / b.gcd c) * D ∧ D < Z
```

- `Nonprimitive262802.power_gap` · line 89 · verified · axioms `propext`

```lean
Nonprimitive262802.power_gap {A B n : ℕ} (hab : A < B) (hn : 0 < n) : A ^ n + B ^ (n - 1) ≤ B ^ n
```

- `Nonprimitive262802.root_gap` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.root_gap {A Z D b c d s : ℕ} (hb : 0 < b) (hbc : b < c) (hd : 0 < d) (hD : 0 < D) (hDZ : D < Z)
  (ec : c = s * d) (eqn : A ^ d + D ^ b = Z ^ c) : c - b < s
```

- `Nonprimitive262802.exponent_gap` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.exponent_gap {x X Z D b c : ℕ} (hb : 0 < b) (hbc : b < c) (hD : 0 < D) (hDZ : D < Z)
  (eqn : x ^ b * X ^ c + D ^ b = Z ^ c) : c - b < c / b.gcd c
```

- `Nonprimitive262802.root_interval` · line 121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.root_interval {x X Z D b c : ℕ} (hb : 0 < b) (hbc : b < c) (hD : 0 < D) (hDZ : D < Z)
  (eqn : x ^ b * X ^ c + D ^ b = Z ^ c) : (Z - 1) ^ c < x ^ b * X ^ c ∧ x ^ b * X ^ c < Z ^ c
```

- `Nonprimitive262802.exponent_divisor_bound` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.exponent_divisor_bound {b c : ℕ} (hb : 0 < b) (hbc : b < c) (gap : c - b < c / b.gcd c) :
  b.gcd c ≤ b / b.gcd c
```

- `Nonprimitive262802.far_coprime` · line 146 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.far_coprime {b c : ℕ} (hb : 0 < b) (hfar : 2 * b ≤ c) (gap : c - b < c / b.gcd c) : b.Coprime c
```

- `Nonprimitive262802.base_bound` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.base_bound {x X Z D b c : ℕ} (hx : 1 < x) (hb : 0 < b) (hbc : b < c) (hD : 0 < D) (hDZ : D < Z)
  (eqn : x ^ b * X ^ c + D ^ b = Z ^ c) : Z ≤ x * X
```

- `Nonprimitive262802.Reduced.hg` · line 169 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hg {x z b c : ℕ} (self : Reduced x z b c) : 1 < self.g
```

- `Nonprimitive262802.Reduced.hX` · line 170 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hX {x z b c : ℕ} (self : Reduced x z b c) : 0 < self.X
```

- `Nonprimitive262802.Reduced.hXZ` · line 171 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hXZ {x z b c : ℕ} (self : Reduced x z b c) : self.X < self.Z
```

- `Nonprimitive262802.Reduced.hw` · line 172 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hw {x z b c : ℕ} (self : Reduced x z b c) : 1 < self.w
```

- `Nonprimitive262802.Reduced.hD` · line 173 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hD {x z b c : ℕ} (self : Reduced x z b c) : 0 < self.D
```

- `Nonprimitive262802.Reduced.hDZ` · line 174 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hDZ {x z b c : ℕ} (self : Reduced x z b c) : self.D < self.Z
```

- `Nonprimitive262802.Reduced.ex` · line 175 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.ex {x z b c : ℕ} (self : Reduced x z b c) : x = self.g * self.X
```

- `Nonprimitive262802.Reduced.ez` · line 176 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.ez {x z b c : ℕ} (self : Reduced x z b c) : z = self.g * self.Z
```

- `Nonprimitive262802.Reduced.cop` · line 177 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.cop {x z b c : ℕ} (self : Reduced x z b c) : self.X.Coprime self.Z
```

- `Nonprimitive262802.Reduced.cgx` · line 178 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.cgx {x z b c : ℕ} (self : Reduced x z b c) : self.g.Coprime self.X
```

- `Nonprimitive262802.Reduced.cgz` · line 179 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.cgz {x z b c : ℕ} (self : Reduced x z b c) : self.g.Coprime self.Z
```

- `Nonprimitive262802.Reduced.cgd` · line 180 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.cgd {x z b c : ℕ} (self : Reduced x z b c) : self.g.Coprime self.D
```

- `Nonprimitive262802.Reduced.eg` · line 181 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.eg {x z b c : ℕ} (self : Reduced x z b c) : self.g = self.w ^ (b / b.gcd c)
```

- `Nonprimitive262802.Reduced.sum` · line 182 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.sum {x z b c : ℕ} (self : Reduced x z b c) :
  self.X + self.Z = self.w ^ (c / b.gcd c - b / b.gcd c) * self.D
```

- `Nonprimitive262802.Reduced.eqn` · line 183 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.eqn {x z b c : ℕ} (self : Reduced x z b c) : x ^ b * self.X ^ c + self.D ^ b = self.Z ^ c
```

- `Nonprimitive262802.Reduced.hb` · line 184 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hb {x z b c : ℕ} (self : Reduced x z b c) : 0 < b
```

- `Nonprimitive262802.Reduced.hbc` · line 185 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hbc {x z b c : ℕ} (self : Reduced x z b c) : b < c
```

- `Nonprimitive262802.normalize_solution` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.normalize_solution {x z b c : ℕ} (hx : 0 < x) (hxz : x < z) (hb : 0 < b) (hbc : b < c)
  (hn : ¬x.Coprime z) (hv : ∀ (p : ℕ), Nat.Prime p → p ∣ x → p ∣ z → padicValNat p x = padicValNat p z)
  (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) : Nonempty (Reduced x z b c)
```

- `Nonprimitive262802.Reduced.gap` · line 203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.gap {x z b c : ℕ} (R : Reduced x z b c) : c - b < c / b.gcd c
```

- `Nonprimitive262802.Reduced.x_large` · line 207 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.x_large {x z b c : ℕ} (R : Reduced x z b c) : 1 < x
```

- `Nonprimitive262802.Reduced.z_bound` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.z_bound {x z b c : ℕ} (R : Reduced x z b c) : z ≤ x ^ 2
```

- `Nonprimitive262802.Reduced.sum_power` · line 216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.sum_power {x z b c : ℕ} (R : Reduced x z b c) : x + z = R.w ^ (c / b.gcd c) * R.D
```

- `Nonprimitive262802.Reduced.exponent_sizes` · line 225 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.exponent_sizes {x z b c : ℕ} (R : Reduced x z b c) :
  2 ^ (b / b.gcd c) ≤ x ∧ 2 ^ (c / b.gcd c) ≤ x + x ^ 2 ∧ b.gcd c ≤ b / b.gcd c
```

- `Nonprimitive262802.Reduced.wide_sizes` · line 236 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.wide_sizes {x z b c : ℕ} (R : Reduced x z b c) (hfar : 2 * b ≤ c) :
  R.g = R.w ^ b ∧ R.g ≤ R.X + R.Z ∧ (R.Z - 1) ^ 2 < R.g * R.X ^ 3
```

- `Nonprimitive262802.Reduced.wide_bound` · line 256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.wide_bound {x z b c : ℕ} (R : Reduced x z b c) (hfar : 2 * b ≤ c) :
  R.g < R.X ^ 3 + 2 * R.X + 2
```

- `Nonprimitive262802.Reduced.wide_nonproportional` · line 268 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.wide_nonproportional {x z b c : ℕ} (R : Reduced x z b c) (hfar : 2 * b ≤ c)
  (h1 : b = 1 → ¬x ∣ z) : 1 < R.X
```

- `Nonprimitive262802.quadratic_truncation` · line 296 · verified · axioms `propext`

```lean
Nonprimitive262802.quadratic_truncation.{u_1} {A : Type u_1} [CommRing A] {t : A} (ht : t ^ 3 = 0) (b : ℕ) :
  (1 + t) ^ b = 1 + ↑b * t + ↑(b.choose 2) * t ^ 2
```

- `Nonprimitive262802.triangle_square` · line 305 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.triangle_square (b : ℕ) : b.choose 2 + (b + 1).choose 2 = b ^ 2
```

- `Nonprimitive262802.consecutive_identity` · line 313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.consecutive_identity.{u_1} {A : Type u_1} [CommRing A] {x z : A} {b : ℕ} (hb : 0 < b) (hu : IsUnit z)
  (hx : x ^ 3 = 0) (eqn : x ^ (b + (b + 1)) + (x + z) ^ b = z ^ (b + 1)) : z + ↑((b + 1).choose 2) * x ^ 2 = 1 + ↑b * x
```

- `Nonprimitive262802.consecutive_mod` · line 340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.consecutive_mod {x z X b : ℕ} (hb : 0 < b) (div : X ∣ x) (cop : z.Coprime X)
  (eqn : x ^ (b + (b + 1)) + (x + z) ^ b = z ^ (b + 1)) : z + (b + 1).choose 2 * x ^ 2 ≡ 1 + b * x [MOD X ^ 3]
```

- `Nonprimitive262802.consecutive_size` · line 352 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.consecutive_size {x z X g b : ℕ} (hx : 1 < x) (hxz : x < z) (hz : z ≤ x ^ 2) (ex : x = g * X)
  (hm : z + (b + 1).choose 2 * x ^ 2 ≡ 1 + b * x [MOD X ^ 3]) : X < ((b + 1).choose 2 + 1) * g ^ 2
```

- `Nonprimitive262802.Reduced.consecutive_bound` · line 370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.consecutive_bound {x z b : ℕ} (R : Reduced x z b (b + 1))
  (eqn : x ^ (b + (b + 1)) + (x + z) ^ b = z ^ (b + 1)) : R.X < ((b + 1).choose 2 + 1) * R.g ^ 2
```

- `Nonprimitive262802.cube_sum_divisor` · line 380 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.cube_sum_divisor {w X Z D : ℕ} (sum : X + Z = w * D) (eqn : w ^ 4 * X ^ 5 + D ^ 2 = Z ^ 3) :
  w ∣ D ^ 2 + X ^ 3
```

- `Nonprimitive262802.small_cube_exclusion` · line 390 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.small_cube_exclusion {w Z D : ℕ} (hw : 1 < w) (hd : 0 < D) (sum : 1 + Z = w * D)
  (eqn : w ^ 4 + D ^ 2 = Z ^ 3) (est : (Z - 1) ^ 3 < w ^ 4) : False
```

- `Nonprimitive262802.Reduced.two_three` · line 414 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.two_three {x z : ℕ} (R : Reduced x z 2 3) : 1 < R.X
```

- `Nonprimitive262802.Reduced.not_proportional_two` · line 431 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.not_proportional_two {x z c : ℕ} (R : Reduced x z 2 c) : 1 < R.X
```

- `Nonprimitive262802.aux_polynomial` · line 439 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.aux_polynomial {t P Q R : ℚ} (ht : 0 < t) (hts : t ≤ 1 / 16) (hp : P = 6 + 4 * t + t ^ 2)
  (hq : Q = 108 + 136 * t + 66 * t ^ 2 + 12 * t ^ 3 + t ^ 4) (hr : R = 72 * P + t * Q) :
  6 ≤ P ∧ P ≤ 7 ∧ 0 < Q ∧ Q ≤ 128 ∧ 0 < R ∧ R ≤ 512 ∧ P ^ 3 = 216 + t * R
```

- `Nonprimitive262802.aux_identity` · line 462 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.aux_identity {t u x v L M F P Q R : ℚ} (hu : u ^ 3 = x * (1 - v)) (hut : u ^ 2 * t = 1 - v)
  (hl : L = M + F * v) (hm : M = u * P) (hp : P ^ 3 = 216 + t * R) (hr : R = 72 * P + t * Q) :
  L ^ 3 - 72 * L - 216 * x = u * t * Q + v * (F * (L ^ 2 + L * M + M ^ 2 - 72) - u * R - 216 * x)
```

- `Nonprimitive262802.aux_estimate` · line 472 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.aux_estimate {t u x v L F : ℚ} (ht : 0 < t) (hts : t ≤ 1 / 16) (hu1 : 1 ≤ u) (hux : u ≤ x / 16)
  (hut1 : u * t ≤ 1 / 4) (hv : 0 < v) (hf : 8 * x ≤ F) (hfv : F * v * u ^ 2 ≤ 9 / 64) (hu : u ^ 3 = x * (1 - v))
  (hut : u ^ 2 * t = 1 - v) (hl : L = u * (6 + 4 * t + t ^ 2) + F * v) :
  0 < L ^ 3 - 72 * L - 216 * x ∧ L ^ 3 - 72 * L - 216 * x < 64
```

- `Nonprimitive262802.rational_estimate` · line 523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.rational_estimate {x z : ℚ} (hx : 64 ≤ x) (hz0 : 0 < z) (hz : z ≤ x ^ 2)
  (eqn : x ^ 10 + (x + z) ^ 4 = z ^ 6) :
  have L := 2 * (z ^ 3 - x ^ 5) - z - 4 * x;
  0 < L ^ 3 - 72 * L - 216 * x ∧ L ^ 3 - 72 * L - 216 * x < 64
```

- `Nonprimitive262802.large_multiple` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.large_multiple {w : ℕ} {E J D : ℤ} (hw : 1 < w) (he : 0 < E)
  (eqn : E = ↑w ^ 6 * J + 72 * ↑w ^ 3 * D) : 64 ≤ E
```

- `Nonprimitive262802.large_four_six` · line 595 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.large_four_six {w x z X Z D : ℕ} (hw : 1 < w) (hx : 64 ≤ x) (hz0 : 0 < z) (hz : z ≤ x ^ 2)
  (ex : x = w ^ 2 * X) (ez : z = w ^ 2 * Z) (ed : x + z = w ^ 3 * D) (eqn : x ^ 10 + (x + z) ^ 4 = z ^ 6) : False
```

- `Nonprimitive262802.small_four_six` · line 619 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.small_four_six {x z : ℕ} (h4 : 4 ≤ x) (hx : x < 64) (hz : z ≤ x ^ 2)
  (eqn : x ^ 10 + (x + z) ^ 4 = z ^ 6) : False
```

- `Nonprimitive262802.Reduced.no_four_six` · line 638 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.no_four_six {x z : ℕ} (R : Reduced x z 4 6) (eqn : x ^ 10 + (x + z) ^ 4 = z ^ 6) : False
```

- `Nonprimitive262802.Reduced.four_coprime` · line 652 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.four_coprime {x z c : ℕ} (R : Reduced x z 4 c) (eqn : x ^ (4 + c) + (x + z) ^ 4 = z ^ c) :
  Nat.Coprime 4 c
```

- `Nonprimitive262802.unit_gap_coprime` · line 662 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.unit_gap_coprime {x X Z b c : ℕ} (hb : 0 < b) (hc : 0 < c) (hz : 1 < Z)
  (eqn : x ^ b * X ^ c + 1 = Z ^ c) : b.Coprime c
```

- `Nonprimitive262802.difference_divisor` · line 685 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.difference_divisor {w Z t a c : ℕ} (hz : 1 < Z) (ht : 2 ≤ t) (es : Z + 1 = w ^ t)
  (eqn : w ^ a + 1 = Z ^ c) : Z ≤ 3
```

- `Nonprimitive262802.unit_proportional` · line 708 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.unit_proportional {w Z b c : ℕ} (hw : 1 < w) (hz : 1 < Z) (hb : 2 ≤ b) (hc : b < c)
  (cop : b.Coprime c) (es : Z + 1 = w ^ (c - b)) (eqn : w ^ (b * b) + 1 = Z ^ c) : False
```

- `Nonprimitive262802.Reduced.proportional_bound` · line 749 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.proportional_bound {x z b c : ℕ} (R : Reduced x z b c) (h1 : b = 1 → ¬x ∣ z)
  (one : R.X = 1) : 2 ≤ R.D ∧ c * (c - b) < b ^ 2
```

- `Nonprimitive262802.exp_dominates` · line 795 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.exp_dominates {n : ℕ} (h : 5 ≤ n) : n ^ 2 + n < 2 ^ n
```

- `Nonprimitive262802.scaled_bound` · line 802 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.scaled_bound {d r s : ℕ} (hd : 2 ≤ d) (hrs : r < s) (gap : d * s - d * r < s) : d * s ≤ r ^ 2 + r
```

- `Nonprimitive262802.scaled_cases` · line 825 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.scaled_cases {d r s x : ℕ} (hd : 2 ≤ d) (hrs : r < s) (gap : d * s - d * r < s) (h3 : ¬3 ∣ d)
  (h4 : ¬4 ∣ d) (low : 2 ^ r ≤ x) (hi : x ≤ d * s) : d = 2 ∧ (r = 2 ∧ s = 3 ∨ r = 3 ∧ (s = 4 ∨ s = 5))
```

- `Nonprimitive262802.tiny_proportional` · line 849 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.tiny_proportional {g X x : ℕ} (hg : 1 < g) (hx : 0 < X) (ex : x = g * X) (cop : g.Coprime X)
  (h : x ≤ 4) : X = 1
```

- `Nonprimitive262802.Reduced.small_coprime_impossible` · line 858 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.small_coprime_impossible {x z b c : ℕ} (R : Reduced x z b c) (cop : b.Coprime c)
  (h1 : b = 1 → ¬x ∣ z) (h : x ≤ 4) : False
```

- `Nonprimitive262802.Reduced.c_lt_x` · line 875 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.c_lt_x {x z b c : ℕ} (R : Reduced x z b c) (h1 : b = 1 → ¬x ∣ z) (h3 : ¬3 ∣ b.gcd c)
  (h4 : ¬4 ∣ b.gcd c) (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) : c < x
```

- `Nonprimitive262802.three_growth` · line 932 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.three_growth (c : ℕ) : (c + 2) * 2 ^ c ≤ 3 ^ (c + 1)
```

- `Nonprimitive262802.odd_factor` · line 939 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.odd_factor {m : ℕ} (hm : 2 < m) (h4 : ¬4 ∣ m) : ∃ p, Nat.Prime p ∧ p ≠ 2 ∧ p ∣ m
```

- `Nonprimitive262802.two_unit_exclusion` · line 949 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.two_unit_exclusion {X Z c : ℕ} (hx : 1 < X) (hxz : X < Z) (hodd : Nat.Coprime 2 X) (hc : 0 < c)
  (hz : Z ≤ 2 ^ c) (eqn : 2 * X ^ (c + 1) + 1 = Z ^ c) : False
```

- `Nonprimitive262802.Reduced.ratio_estimate` · line 992 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.ratio_estimate {x z b c : ℕ} (R : Reduced x z b c) (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c)
  (le : z ≤ 2 * x) : x ^ (b / b.gcd c) < 2 ^ (c / b.gcd c)
```

- `Nonprimitive262802.Reduced.one_separation` · line 1007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.one_separation {x z c : ℕ} (R : Reduced x z 1 c) (h1 : ¬x ∣ z) (hxc : x < 2 ^ c)
  (le : z ≤ 2 * x) : False
```

- `Nonprimitive262802.Reduced.separation` · line 1053 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.separation {x z b c : ℕ} (R : Reduced x z b c) (h1 : b = 1 → ¬x ∣ z) (hcx : c < x)
  (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) : 2 * x < z
```

### [`core.lean`](lean/core.lean)

**verified.**

- `Nonprimitive262802.split_common` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.split_common {x z : ℕ} (hx : 0 < x) (hxz : x < z) (hn : ¬x.Coprime z)
  (hv : ∀ (p : ℕ), Nat.Prime p → p ∣ x → p ∣ z → padicValNat p x = padicValNat p z) :
  ∃ g X Z, 1 < g ∧ 0 < X ∧ X < Z ∧ x = g * X ∧ z = g * Z ∧ X.Coprime Z ∧ g.Coprime X ∧ g.Coprime Z
```

- `Nonprimitive262802.cancel_common` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.cancel_common {x z g X Z b c : ℕ} (hg : 1 < g) (ex : x = g * X) (ez : z = g * Z) (cg : g.Coprime Z)
  (hb : 0 < b) (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) :
  ∃ H D, g ^ c = H ^ b ∧ x + z = H * D ∧ x ^ b * X ^ c + D ^ b = Z ^ c ∧ g.Coprime D
```

- `Nonprimitive262802.reduce_bases` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.reduce_bases {g H x z X Z D b c : ℕ} (hg : 1 < g) (ex : x = g * X) (ez : z = g * Z) (hXZ : X < Z)
  (hb : 0 < b) (hbc : b < c) (eh : g ^ c = H ^ b) (ed : x + z = H * D) :
  ∃ w, 1 < w ∧ g = w ^ (b / b.gcd c) ∧ X + Z = w ^ (c / b.gcd c - b / b.gcd c) * D ∧ D < Z
```

- `Nonprimitive262802.power_gap` · line 89 · verified · axioms `propext`

```lean
Nonprimitive262802.power_gap {A B n : ℕ} (hab : A < B) (hn : 0 < n) : A ^ n + B ^ (n - 1) ≤ B ^ n
```

- `Nonprimitive262802.root_gap` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.root_gap {A Z D b c d s : ℕ} (hb : 0 < b) (hbc : b < c) (hd : 0 < d) (hD : 0 < D) (hDZ : D < Z)
  (ec : c = s * d) (eqn : A ^ d + D ^ b = Z ^ c) : c - b < s
```

- `Nonprimitive262802.exponent_gap` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.exponent_gap {x X Z D b c : ℕ} (hb : 0 < b) (hbc : b < c) (hD : 0 < D) (hDZ : D < Z)
  (eqn : x ^ b * X ^ c + D ^ b = Z ^ c) : c - b < c / b.gcd c
```

- `Nonprimitive262802.root_interval` · line 121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.root_interval {x X Z D b c : ℕ} (hb : 0 < b) (hbc : b < c) (hD : 0 < D) (hDZ : D < Z)
  (eqn : x ^ b * X ^ c + D ^ b = Z ^ c) : (Z - 1) ^ c < x ^ b * X ^ c ∧ x ^ b * X ^ c < Z ^ c
```

- `Nonprimitive262802.exponent_divisor_bound` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.exponent_divisor_bound {b c : ℕ} (hb : 0 < b) (hbc : b < c) (gap : c - b < c / b.gcd c) :
  b.gcd c ≤ b / b.gcd c
```

- `Nonprimitive262802.far_coprime` · line 146 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.far_coprime {b c : ℕ} (hb : 0 < b) (hfar : 2 * b ≤ c) (gap : c - b < c / b.gcd c) : b.Coprime c
```

- `Nonprimitive262802.base_bound` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.base_bound {x X Z D b c : ℕ} (hx : 1 < x) (hb : 0 < b) (hbc : b < c) (hD : 0 < D) (hDZ : D < Z)
  (eqn : x ^ b * X ^ c + D ^ b = Z ^ c) : Z ≤ x * X
```

- `Nonprimitive262802.Reduced.hg` · line 169 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hg {x z b c : ℕ} (self : Reduced x z b c) : 1 < self.g
```

- `Nonprimitive262802.Reduced.hX` · line 170 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hX {x z b c : ℕ} (self : Reduced x z b c) : 0 < self.X
```

- `Nonprimitive262802.Reduced.hXZ` · line 171 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hXZ {x z b c : ℕ} (self : Reduced x z b c) : self.X < self.Z
```

- `Nonprimitive262802.Reduced.hw` · line 172 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hw {x z b c : ℕ} (self : Reduced x z b c) : 1 < self.w
```

- `Nonprimitive262802.Reduced.hD` · line 173 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hD {x z b c : ℕ} (self : Reduced x z b c) : 0 < self.D
```

- `Nonprimitive262802.Reduced.hDZ` · line 174 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hDZ {x z b c : ℕ} (self : Reduced x z b c) : self.D < self.Z
```

- `Nonprimitive262802.Reduced.ex` · line 175 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.ex {x z b c : ℕ} (self : Reduced x z b c) : x = self.g * self.X
```

- `Nonprimitive262802.Reduced.ez` · line 176 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.ez {x z b c : ℕ} (self : Reduced x z b c) : z = self.g * self.Z
```

- `Nonprimitive262802.Reduced.cop` · line 177 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.cop {x z b c : ℕ} (self : Reduced x z b c) : self.X.Coprime self.Z
```

- `Nonprimitive262802.Reduced.cgx` · line 178 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.cgx {x z b c : ℕ} (self : Reduced x z b c) : self.g.Coprime self.X
```

- `Nonprimitive262802.Reduced.cgz` · line 179 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.cgz {x z b c : ℕ} (self : Reduced x z b c) : self.g.Coprime self.Z
```

- `Nonprimitive262802.Reduced.cgd` · line 180 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.cgd {x z b c : ℕ} (self : Reduced x z b c) : self.g.Coprime self.D
```

- `Nonprimitive262802.Reduced.eg` · line 181 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.eg {x z b c : ℕ} (self : Reduced x z b c) : self.g = self.w ^ (b / b.gcd c)
```

- `Nonprimitive262802.Reduced.sum` · line 182 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.sum {x z b c : ℕ} (self : Reduced x z b c) :
  self.X + self.Z = self.w ^ (c / b.gcd c - b / b.gcd c) * self.D
```

- `Nonprimitive262802.Reduced.eqn` · line 183 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.eqn {x z b c : ℕ} (self : Reduced x z b c) : x ^ b * self.X ^ c + self.D ^ b = self.Z ^ c
```

- `Nonprimitive262802.Reduced.hb` · line 184 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hb {x z b c : ℕ} (self : Reduced x z b c) : 0 < b
```

- `Nonprimitive262802.Reduced.hbc` · line 185 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hbc {x z b c : ℕ} (self : Reduced x z b c) : b < c
```

- `Nonprimitive262802.normalize_solution` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.normalize_solution {x z b c : ℕ} (hx : 0 < x) (hxz : x < z) (hb : 0 < b) (hbc : b < c)
  (hn : ¬x.Coprime z) (hv : ∀ (p : ℕ), Nat.Prime p → p ∣ x → p ∣ z → padicValNat p x = padicValNat p z)
  (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) : Nonempty (Reduced x z b c)
```

- `Nonprimitive262802.Reduced.gap` · line 203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.gap {x z b c : ℕ} (R : Reduced x z b c) : c - b < c / b.gcd c
```

- `Nonprimitive262802.Reduced.x_large` · line 207 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.x_large {x z b c : ℕ} (R : Reduced x z b c) : 1 < x
```

- `Nonprimitive262802.Reduced.z_bound` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.z_bound {x z b c : ℕ} (R : Reduced x z b c) : z ≤ x ^ 2
```

- `Nonprimitive262802.Reduced.sum_power` · line 216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.sum_power {x z b c : ℕ} (R : Reduced x z b c) : x + z = R.w ^ (c / b.gcd c) * R.D
```

- `Nonprimitive262802.Reduced.exponent_sizes` · line 225 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.exponent_sizes {x z b c : ℕ} (R : Reduced x z b c) :
  2 ^ (b / b.gcd c) ≤ x ∧ 2 ^ (c / b.gcd c) ≤ x + x ^ 2 ∧ b.gcd c ≤ b / b.gcd c
```

- `Nonprimitive262802.Reduced.wide_sizes` · line 236 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.wide_sizes {x z b c : ℕ} (R : Reduced x z b c) (hfar : 2 * b ≤ c) :
  R.g = R.w ^ b ∧ R.g ≤ R.X + R.Z ∧ (R.Z - 1) ^ 2 < R.g * R.X ^ 3
```

- `Nonprimitive262802.Reduced.wide_bound` · line 256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.wide_bound {x z b c : ℕ} (R : Reduced x z b c) (hfar : 2 * b ≤ c) :
  R.g < R.X ^ 3 + 2 * R.X + 2
```

- `Nonprimitive262802.Reduced.wide_nonproportional` · line 268 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.wide_nonproportional {x z b c : ℕ} (R : Reduced x z b c) (hfar : 2 * b ≤ c)
  (h1 : b = 1 → ¬x ∣ z) : 1 < R.X
```

- `Nonprimitive262802.quadratic_truncation` · line 296 · verified · axioms `propext`

```lean
Nonprimitive262802.quadratic_truncation.{u_1} {A : Type u_1} [CommRing A] {t : A} (ht : t ^ 3 = 0) (b : ℕ) :
  (1 + t) ^ b = 1 + ↑b * t + ↑(b.choose 2) * t ^ 2
```

- `Nonprimitive262802.triangle_square` · line 305 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.triangle_square (b : ℕ) : b.choose 2 + (b + 1).choose 2 = b ^ 2
```

- `Nonprimitive262802.consecutive_identity` · line 313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.consecutive_identity.{u_1} {A : Type u_1} [CommRing A] {x z : A} {b : ℕ} (hb : 0 < b) (hu : IsUnit z)
  (hx : x ^ 3 = 0) (eqn : x ^ (b + (b + 1)) + (x + z) ^ b = z ^ (b + 1)) : z + ↑((b + 1).choose 2) * x ^ 2 = 1 + ↑b * x
```

- `Nonprimitive262802.consecutive_mod` · line 340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.consecutive_mod {x z X b : ℕ} (hb : 0 < b) (div : X ∣ x) (cop : z.Coprime X)
  (eqn : x ^ (b + (b + 1)) + (x + z) ^ b = z ^ (b + 1)) : z + (b + 1).choose 2 * x ^ 2 ≡ 1 + b * x [MOD X ^ 3]
```

- `Nonprimitive262802.consecutive_size` · line 352 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.consecutive_size {x z X g b : ℕ} (hx : 1 < x) (hxz : x < z) (hz : z ≤ x ^ 2) (ex : x = g * X)
  (hm : z + (b + 1).choose 2 * x ^ 2 ≡ 1 + b * x [MOD X ^ 3]) : X < ((b + 1).choose 2 + 1) * g ^ 2
```

- `Nonprimitive262802.Reduced.consecutive_bound` · line 370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.consecutive_bound {x z b : ℕ} (R : Reduced x z b (b + 1))
  (eqn : x ^ (b + (b + 1)) + (x + z) ^ b = z ^ (b + 1)) : R.X < ((b + 1).choose 2 + 1) * R.g ^ 2
```

- `Nonprimitive262802.cube_sum_divisor` · line 380 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.cube_sum_divisor {w X Z D : ℕ} (sum : X + Z = w * D) (eqn : w ^ 4 * X ^ 5 + D ^ 2 = Z ^ 3) :
  w ∣ D ^ 2 + X ^ 3
```

- `Nonprimitive262802.small_cube_exclusion` · line 390 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.small_cube_exclusion {w Z D : ℕ} (hw : 1 < w) (hd : 0 < D) (sum : 1 + Z = w * D)
  (eqn : w ^ 4 + D ^ 2 = Z ^ 3) (est : (Z - 1) ^ 3 < w ^ 4) : False
```

- `Nonprimitive262802.Reduced.two_three` · line 414 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.two_three {x z : ℕ} (R : Reduced x z 2 3) : 1 < R.X
```

- `Nonprimitive262802.Reduced.not_proportional_two` · line 431 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.not_proportional_two {x z c : ℕ} (R : Reduced x z 2 c) : 1 < R.X
```

### [`four.lean`](lean/four.lean)

**verified.**

- `Nonprimitive262802.aux_polynomial` · line 3 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.aux_polynomial {t P Q R : ℚ} (ht : 0 < t) (hts : t ≤ 1 / 16) (hp : P = 6 + 4 * t + t ^ 2)
  (hq : Q = 108 + 136 * t + 66 * t ^ 2 + 12 * t ^ 3 + t ^ 4) (hr : R = 72 * P + t * Q) :
  6 ≤ P ∧ P ≤ 7 ∧ 0 < Q ∧ Q ≤ 128 ∧ 0 < R ∧ R ≤ 512 ∧ P ^ 3 = 216 + t * R
```

- `Nonprimitive262802.aux_identity` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.aux_identity {t u x v L M F P Q R : ℚ} (hu : u ^ 3 = x * (1 - v)) (hut : u ^ 2 * t = 1 - v)
  (hl : L = M + F * v) (hm : M = u * P) (hp : P ^ 3 = 216 + t * R) (hr : R = 72 * P + t * Q) :
  L ^ 3 - 72 * L - 216 * x = u * t * Q + v * (F * (L ^ 2 + L * M + M ^ 2 - 72) - u * R - 216 * x)
```

- `Nonprimitive262802.aux_estimate` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.aux_estimate {t u x v L F : ℚ} (ht : 0 < t) (hts : t ≤ 1 / 16) (hu1 : 1 ≤ u) (hux : u ≤ x / 16)
  (hut1 : u * t ≤ 1 / 4) (hv : 0 < v) (hf : 8 * x ≤ F) (hfv : F * v * u ^ 2 ≤ 9 / 64) (hu : u ^ 3 = x * (1 - v))
  (hut : u ^ 2 * t = 1 - v) (hl : L = u * (6 + 4 * t + t ^ 2) + F * v) :
  0 < L ^ 3 - 72 * L - 216 * x ∧ L ^ 3 - 72 * L - 216 * x < 64
```

- `Nonprimitive262802.rational_estimate` · line 87 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.rational_estimate {x z : ℚ} (hx : 64 ≤ x) (hz0 : 0 < z) (hz : z ≤ x ^ 2)
  (eqn : x ^ 10 + (x + z) ^ 4 = z ^ 6) :
  have L := 2 * (z ^ 3 - x ^ 5) - z - 4 * x;
  0 < L ^ 3 - 72 * L - 216 * x ∧ L ^ 3 - 72 * L - 216 * x < 64
```

- `Nonprimitive262802.large_multiple` · line 144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.large_multiple {w : ℕ} {E J D : ℤ} (hw : 1 < w) (he : 0 < E)
  (eqn : E = ↑w ^ 6 * J + 72 * ↑w ^ 3 * D) : 64 ≤ E
```

- `Nonprimitive262802.large_four_six` · line 159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.large_four_six {w x z X Z D : ℕ} (hw : 1 < w) (hx : 64 ≤ x) (hz0 : 0 < z) (hz : z ≤ x ^ 2)
  (ex : x = w ^ 2 * X) (ez : z = w ^ 2 * Z) (ed : x + z = w ^ 3 * D) (eqn : x ^ 10 + (x + z) ^ 4 = z ^ 6) : False
```

- `Nonprimitive262802.small_four_six` · line 183 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.small_four_six {x z : ℕ} (h4 : 4 ≤ x) (hx : x < 64) (hz : z ≤ x ^ 2)
  (eqn : x ^ 10 + (x + z) ^ 4 = z ^ 6) : False
```

### [`joined.lean`](lean/joined.lean)

**verified.**

- `Nonprimitive262802.split_common` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.split_common {x z : ℕ} (hx : 0 < x) (hxz : x < z) (hn : ¬x.Coprime z)
  (hv : ∀ (p : ℕ), Nat.Prime p → p ∣ x → p ∣ z → padicValNat p x = padicValNat p z) :
  ∃ g X Z, 1 < g ∧ 0 < X ∧ X < Z ∧ x = g * X ∧ z = g * Z ∧ X.Coprime Z ∧ g.Coprime X ∧ g.Coprime Z
```

- `Nonprimitive262802.cancel_common` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.cancel_common {x z g X Z b c : ℕ} (hg : 1 < g) (ex : x = g * X) (ez : z = g * Z) (cg : g.Coprime Z)
  (hb : 0 < b) (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) :
  ∃ H D, g ^ c = H ^ b ∧ x + z = H * D ∧ x ^ b * X ^ c + D ^ b = Z ^ c ∧ g.Coprime D
```

- `Nonprimitive262802.reduce_bases` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.reduce_bases {g H x z X Z D b c : ℕ} (hg : 1 < g) (ex : x = g * X) (ez : z = g * Z) (hXZ : X < Z)
  (hb : 0 < b) (hbc : b < c) (eh : g ^ c = H ^ b) (ed : x + z = H * D) :
  ∃ w, 1 < w ∧ g = w ^ (b / b.gcd c) ∧ X + Z = w ^ (c / b.gcd c - b / b.gcd c) * D ∧ D < Z
```

- `Nonprimitive262802.power_gap` · line 89 · verified · axioms `propext`

```lean
Nonprimitive262802.power_gap {A B n : ℕ} (hab : A < B) (hn : 0 < n) : A ^ n + B ^ (n - 1) ≤ B ^ n
```

- `Nonprimitive262802.root_gap` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.root_gap {A Z D b c d s : ℕ} (hb : 0 < b) (hbc : b < c) (hd : 0 < d) (hD : 0 < D) (hDZ : D < Z)
  (ec : c = s * d) (eqn : A ^ d + D ^ b = Z ^ c) : c - b < s
```

- `Nonprimitive262802.exponent_gap` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.exponent_gap {x X Z D b c : ℕ} (hb : 0 < b) (hbc : b < c) (hD : 0 < D) (hDZ : D < Z)
  (eqn : x ^ b * X ^ c + D ^ b = Z ^ c) : c - b < c / b.gcd c
```

- `Nonprimitive262802.root_interval` · line 121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.root_interval {x X Z D b c : ℕ} (hb : 0 < b) (hbc : b < c) (hD : 0 < D) (hDZ : D < Z)
  (eqn : x ^ b * X ^ c + D ^ b = Z ^ c) : (Z - 1) ^ c < x ^ b * X ^ c ∧ x ^ b * X ^ c < Z ^ c
```

- `Nonprimitive262802.exponent_divisor_bound` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.exponent_divisor_bound {b c : ℕ} (hb : 0 < b) (hbc : b < c) (gap : c - b < c / b.gcd c) :
  b.gcd c ≤ b / b.gcd c
```

- `Nonprimitive262802.far_coprime` · line 146 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.far_coprime {b c : ℕ} (hb : 0 < b) (hfar : 2 * b ≤ c) (gap : c - b < c / b.gcd c) : b.Coprime c
```

- `Nonprimitive262802.base_bound` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.base_bound {x X Z D b c : ℕ} (hx : 1 < x) (hb : 0 < b) (hbc : b < c) (hD : 0 < D) (hDZ : D < Z)
  (eqn : x ^ b * X ^ c + D ^ b = Z ^ c) : Z ≤ x * X
```

- `Nonprimitive262802.Reduced.hg` · line 169 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hg {x z b c : ℕ} (self : Reduced x z b c) : 1 < self.g
```

- `Nonprimitive262802.Reduced.hX` · line 170 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hX {x z b c : ℕ} (self : Reduced x z b c) : 0 < self.X
```

- `Nonprimitive262802.Reduced.hXZ` · line 171 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hXZ {x z b c : ℕ} (self : Reduced x z b c) : self.X < self.Z
```

- `Nonprimitive262802.Reduced.hw` · line 172 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hw {x z b c : ℕ} (self : Reduced x z b c) : 1 < self.w
```

- `Nonprimitive262802.Reduced.hD` · line 173 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hD {x z b c : ℕ} (self : Reduced x z b c) : 0 < self.D
```

- `Nonprimitive262802.Reduced.hDZ` · line 174 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hDZ {x z b c : ℕ} (self : Reduced x z b c) : self.D < self.Z
```

- `Nonprimitive262802.Reduced.ex` · line 175 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.ex {x z b c : ℕ} (self : Reduced x z b c) : x = self.g * self.X
```

- `Nonprimitive262802.Reduced.ez` · line 176 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.ez {x z b c : ℕ} (self : Reduced x z b c) : z = self.g * self.Z
```

- `Nonprimitive262802.Reduced.cop` · line 177 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.cop {x z b c : ℕ} (self : Reduced x z b c) : self.X.Coprime self.Z
```

- `Nonprimitive262802.Reduced.cgx` · line 178 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.cgx {x z b c : ℕ} (self : Reduced x z b c) : self.g.Coprime self.X
```

- `Nonprimitive262802.Reduced.cgz` · line 179 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.cgz {x z b c : ℕ} (self : Reduced x z b c) : self.g.Coprime self.Z
```

- `Nonprimitive262802.Reduced.cgd` · line 180 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.cgd {x z b c : ℕ} (self : Reduced x z b c) : self.g.Coprime self.D
```

- `Nonprimitive262802.Reduced.eg` · line 181 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.eg {x z b c : ℕ} (self : Reduced x z b c) : self.g = self.w ^ (b / b.gcd c)
```

- `Nonprimitive262802.Reduced.sum` · line 182 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.sum {x z b c : ℕ} (self : Reduced x z b c) :
  self.X + self.Z = self.w ^ (c / b.gcd c - b / b.gcd c) * self.D
```

- `Nonprimitive262802.Reduced.eqn` · line 183 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.eqn {x z b c : ℕ} (self : Reduced x z b c) : x ^ b * self.X ^ c + self.D ^ b = self.Z ^ c
```

- `Nonprimitive262802.Reduced.hb` · line 184 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hb {x z b c : ℕ} (self : Reduced x z b c) : 0 < b
```

- `Nonprimitive262802.Reduced.hbc` · line 185 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hbc {x z b c : ℕ} (self : Reduced x z b c) : b < c
```

- `Nonprimitive262802.normalize_solution` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.normalize_solution {x z b c : ℕ} (hx : 0 < x) (hxz : x < z) (hb : 0 < b) (hbc : b < c)
  (hn : ¬x.Coprime z) (hv : ∀ (p : ℕ), Nat.Prime p → p ∣ x → p ∣ z → padicValNat p x = padicValNat p z)
  (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) : Nonempty (Reduced x z b c)
```

- `Nonprimitive262802.Reduced.gap` · line 203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.gap {x z b c : ℕ} (R : Reduced x z b c) : c - b < c / b.gcd c
```

- `Nonprimitive262802.Reduced.x_large` · line 207 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.x_large {x z b c : ℕ} (R : Reduced x z b c) : 1 < x
```

- `Nonprimitive262802.Reduced.z_bound` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.z_bound {x z b c : ℕ} (R : Reduced x z b c) : z ≤ x ^ 2
```

- `Nonprimitive262802.Reduced.sum_power` · line 216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.sum_power {x z b c : ℕ} (R : Reduced x z b c) : x + z = R.w ^ (c / b.gcd c) * R.D
```

- `Nonprimitive262802.Reduced.exponent_sizes` · line 225 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.exponent_sizes {x z b c : ℕ} (R : Reduced x z b c) :
  2 ^ (b / b.gcd c) ≤ x ∧ 2 ^ (c / b.gcd c) ≤ x + x ^ 2 ∧ b.gcd c ≤ b / b.gcd c
```

- `Nonprimitive262802.Reduced.wide_sizes` · line 236 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.wide_sizes {x z b c : ℕ} (R : Reduced x z b c) (hfar : 2 * b ≤ c) :
  R.g = R.w ^ b ∧ R.g ≤ R.X + R.Z ∧ (R.Z - 1) ^ 2 < R.g * R.X ^ 3
```

- `Nonprimitive262802.Reduced.wide_bound` · line 256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.wide_bound {x z b c : ℕ} (R : Reduced x z b c) (hfar : 2 * b ≤ c) :
  R.g < R.X ^ 3 + 2 * R.X + 2
```

- `Nonprimitive262802.Reduced.wide_nonproportional` · line 268 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.wide_nonproportional {x z b c : ℕ} (R : Reduced x z b c) (hfar : 2 * b ≤ c)
  (h1 : b = 1 → ¬x ∣ z) : 1 < R.X
```

- `Nonprimitive262802.quadratic_truncation` · line 296 · verified · axioms `propext`

```lean
Nonprimitive262802.quadratic_truncation.{u_1} {A : Type u_1} [CommRing A] {t : A} (ht : t ^ 3 = 0) (b : ℕ) :
  (1 + t) ^ b = 1 + ↑b * t + ↑(b.choose 2) * t ^ 2
```

- `Nonprimitive262802.triangle_square` · line 305 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.triangle_square (b : ℕ) : b.choose 2 + (b + 1).choose 2 = b ^ 2
```

- `Nonprimitive262802.consecutive_identity` · line 313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.consecutive_identity.{u_1} {A : Type u_1} [CommRing A] {x z : A} {b : ℕ} (hb : 0 < b) (hu : IsUnit z)
  (hx : x ^ 3 = 0) (eqn : x ^ (b + (b + 1)) + (x + z) ^ b = z ^ (b + 1)) : z + ↑((b + 1).choose 2) * x ^ 2 = 1 + ↑b * x
```

- `Nonprimitive262802.consecutive_mod` · line 340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.consecutive_mod {x z X b : ℕ} (hb : 0 < b) (div : X ∣ x) (cop : z.Coprime X)
  (eqn : x ^ (b + (b + 1)) + (x + z) ^ b = z ^ (b + 1)) : z + (b + 1).choose 2 * x ^ 2 ≡ 1 + b * x [MOD X ^ 3]
```

- `Nonprimitive262802.consecutive_size` · line 352 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.consecutive_size {x z X g b : ℕ} (hx : 1 < x) (hxz : x < z) (hz : z ≤ x ^ 2) (ex : x = g * X)
  (hm : z + (b + 1).choose 2 * x ^ 2 ≡ 1 + b * x [MOD X ^ 3]) : X < ((b + 1).choose 2 + 1) * g ^ 2
```

- `Nonprimitive262802.Reduced.consecutive_bound` · line 370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.consecutive_bound {x z b : ℕ} (R : Reduced x z b (b + 1))
  (eqn : x ^ (b + (b + 1)) + (x + z) ^ b = z ^ (b + 1)) : R.X < ((b + 1).choose 2 + 1) * R.g ^ 2
```

- `Nonprimitive262802.cube_sum_divisor` · line 380 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.cube_sum_divisor {w X Z D : ℕ} (sum : X + Z = w * D) (eqn : w ^ 4 * X ^ 5 + D ^ 2 = Z ^ 3) :
  w ∣ D ^ 2 + X ^ 3
```

- `Nonprimitive262802.small_cube_exclusion` · line 390 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.small_cube_exclusion {w Z D : ℕ} (hw : 1 < w) (hd : 0 < D) (sum : 1 + Z = w * D)
  (eqn : w ^ 4 + D ^ 2 = Z ^ 3) (est : (Z - 1) ^ 3 < w ^ 4) : False
```

- `Nonprimitive262802.Reduced.two_three` · line 414 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.two_three {x z : ℕ} (R : Reduced x z 2 3) : 1 < R.X
```

- `Nonprimitive262802.Reduced.not_proportional_two` · line 431 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.not_proportional_two {x z c : ℕ} (R : Reduced x z 2 c) : 1 < R.X
```

- `Nonprimitive262802.aux_polynomial` · line 439 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.aux_polynomial {t P Q R : ℚ} (ht : 0 < t) (hts : t ≤ 1 / 16) (hp : P = 6 + 4 * t + t ^ 2)
  (hq : Q = 108 + 136 * t + 66 * t ^ 2 + 12 * t ^ 3 + t ^ 4) (hr : R = 72 * P + t * Q) :
  6 ≤ P ∧ P ≤ 7 ∧ 0 < Q ∧ Q ≤ 128 ∧ 0 < R ∧ R ≤ 512 ∧ P ^ 3 = 216 + t * R
```

- `Nonprimitive262802.aux_identity` · line 462 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.aux_identity {t u x v L M F P Q R : ℚ} (hu : u ^ 3 = x * (1 - v)) (hut : u ^ 2 * t = 1 - v)
  (hl : L = M + F * v) (hm : M = u * P) (hp : P ^ 3 = 216 + t * R) (hr : R = 72 * P + t * Q) :
  L ^ 3 - 72 * L - 216 * x = u * t * Q + v * (F * (L ^ 2 + L * M + M ^ 2 - 72) - u * R - 216 * x)
```

- `Nonprimitive262802.aux_estimate` · line 472 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.aux_estimate {t u x v L F : ℚ} (ht : 0 < t) (hts : t ≤ 1 / 16) (hu1 : 1 ≤ u) (hux : u ≤ x / 16)
  (hut1 : u * t ≤ 1 / 4) (hv : 0 < v) (hf : 8 * x ≤ F) (hfv : F * v * u ^ 2 ≤ 9 / 64) (hu : u ^ 3 = x * (1 - v))
  (hut : u ^ 2 * t = 1 - v) (hl : L = u * (6 + 4 * t + t ^ 2) + F * v) :
  0 < L ^ 3 - 72 * L - 216 * x ∧ L ^ 3 - 72 * L - 216 * x < 64
```

- `Nonprimitive262802.rational_estimate` · line 523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.rational_estimate {x z : ℚ} (hx : 64 ≤ x) (hz0 : 0 < z) (hz : z ≤ x ^ 2)
  (eqn : x ^ 10 + (x + z) ^ 4 = z ^ 6) :
  have L := 2 * (z ^ 3 - x ^ 5) - z - 4 * x;
  0 < L ^ 3 - 72 * L - 216 * x ∧ L ^ 3 - 72 * L - 216 * x < 64
```

- `Nonprimitive262802.large_multiple` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.large_multiple {w : ℕ} {E J D : ℤ} (hw : 1 < w) (he : 0 < E)
  (eqn : E = ↑w ^ 6 * J + 72 * ↑w ^ 3 * D) : 64 ≤ E
```

- `Nonprimitive262802.large_four_six` · line 595 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.large_four_six {w x z X Z D : ℕ} (hw : 1 < w) (hx : 64 ≤ x) (hz0 : 0 < z) (hz : z ≤ x ^ 2)
  (ex : x = w ^ 2 * X) (ez : z = w ^ 2 * Z) (ed : x + z = w ^ 3 * D) (eqn : x ^ 10 + (x + z) ^ 4 = z ^ 6) : False
```

- `Nonprimitive262802.small_four_six` · line 619 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.small_four_six {x z : ℕ} (h4 : 4 ≤ x) (hx : x < 64) (hz : z ≤ x ^ 2)
  (eqn : x ^ 10 + (x + z) ^ 4 = z ^ 6) : False
```

- `Nonprimitive262802.Reduced.no_four_six` · line 638 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.no_four_six {x z : ℕ} (R : Reduced x z 4 6) (eqn : x ^ 10 + (x + z) ^ 4 = z ^ 6) : False
```

- `Nonprimitive262802.Reduced.four_coprime` · line 652 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.four_coprime {x z c : ℕ} (R : Reduced x z 4 c) (eqn : x ^ (4 + c) + (x + z) ^ 4 = z ^ c) :
  Nat.Coprime 4 c
```

- `Nonprimitive262802.unit_gap_coprime` · line 662 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.unit_gap_coprime {x X Z b c : ℕ} (hb : 0 < b) (hc : 0 < c) (hz : 1 < Z)
  (eqn : x ^ b * X ^ c + 1 = Z ^ c) : b.Coprime c
```

- `Nonprimitive262802.difference_divisor` · line 685 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.difference_divisor {w Z t a c : ℕ} (hz : 1 < Z) (ht : 2 ≤ t) (es : Z + 1 = w ^ t)
  (eqn : w ^ a + 1 = Z ^ c) : Z ≤ 3
```

- `Nonprimitive262802.unit_proportional` · line 708 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.unit_proportional {w Z b c : ℕ} (hw : 1 < w) (hz : 1 < Z) (hb : 2 ≤ b) (hc : b < c)
  (cop : b.Coprime c) (es : Z + 1 = w ^ (c - b)) (eqn : w ^ (b * b) + 1 = Z ^ c) : False
```

- `Nonprimitive262802.Reduced.proportional_bound` · line 749 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.proportional_bound {x z b c : ℕ} (R : Reduced x z b c) (h1 : b = 1 → ¬x ∣ z)
  (one : R.X = 1) : 2 ≤ R.D ∧ c * (c - b) < b ^ 2
```

### [`ltecheck.lean`](lean/unverified/ltecheck.lean)

**unverified — fails.**

First error

> Unknown identifier `padicValNat_dvd_iff_le_of_ne_zero`

No named theorems or lemmas found.

### [`more.lean`](lean/unverified/more.lean)

**unverified — fails.**

First error

> unknown tactic

- `unit_gap_coprime` · line 1 · unverified · axioms unavailable

```lean
theorem unit_gap_coprime {x X Z b c : ℕ} (hb : 0 < b) (hc : 0 < c)
    (hz : 1 < Z) (eqn : x^b * X^c + 1 = Z^c) : b.Coprime c
```

- `difference_divisor` · line 24 · unverified · axioms unavailable

```lean
theorem difference_divisor {w Z t a c : ℕ} (hz : 1 < Z) (ht : 2 ≤ t)
    (es : Z+1 = w^t) (eqn : w^a+1 = Z^c) : Z ≤ 3
```

### [`prop.lean`](lean/prop.lean)

**verified.**

- `Nonprimitive262802.split_common` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.split_common {x z : ℕ} (hx : 0 < x) (hxz : x < z) (hn : ¬x.Coprime z)
  (hv : ∀ (p : ℕ), Nat.Prime p → p ∣ x → p ∣ z → padicValNat p x = padicValNat p z) :
  ∃ g X Z, 1 < g ∧ 0 < X ∧ X < Z ∧ x = g * X ∧ z = g * Z ∧ X.Coprime Z ∧ g.Coprime X ∧ g.Coprime Z
```

- `Nonprimitive262802.cancel_common` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.cancel_common {x z g X Z b c : ℕ} (hg : 1 < g) (ex : x = g * X) (ez : z = g * Z) (cg : g.Coprime Z)
  (hb : 0 < b) (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) :
  ∃ H D, g ^ c = H ^ b ∧ x + z = H * D ∧ x ^ b * X ^ c + D ^ b = Z ^ c ∧ g.Coprime D
```

- `Nonprimitive262802.reduce_bases` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.reduce_bases {g H x z X Z D b c : ℕ} (hg : 1 < g) (ex : x = g * X) (ez : z = g * Z) (hXZ : X < Z)
  (hb : 0 < b) (hbc : b < c) (eh : g ^ c = H ^ b) (ed : x + z = H * D) :
  ∃ w, 1 < w ∧ g = w ^ (b / b.gcd c) ∧ X + Z = w ^ (c / b.gcd c - b / b.gcd c) * D ∧ D < Z
```

- `Nonprimitive262802.power_gap` · line 89 · verified · axioms `propext`

```lean
Nonprimitive262802.power_gap {A B n : ℕ} (hab : A < B) (hn : 0 < n) : A ^ n + B ^ (n - 1) ≤ B ^ n
```

- `Nonprimitive262802.root_gap` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.root_gap {A Z D b c d s : ℕ} (hb : 0 < b) (hbc : b < c) (hd : 0 < d) (hD : 0 < D) (hDZ : D < Z)
  (ec : c = s * d) (eqn : A ^ d + D ^ b = Z ^ c) : c - b < s
```

- `Nonprimitive262802.exponent_gap` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.exponent_gap {x X Z D b c : ℕ} (hb : 0 < b) (hbc : b < c) (hD : 0 < D) (hDZ : D < Z)
  (eqn : x ^ b * X ^ c + D ^ b = Z ^ c) : c - b < c / b.gcd c
```

- `Nonprimitive262802.root_interval` · line 121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.root_interval {x X Z D b c : ℕ} (hb : 0 < b) (hbc : b < c) (hD : 0 < D) (hDZ : D < Z)
  (eqn : x ^ b * X ^ c + D ^ b = Z ^ c) : (Z - 1) ^ c < x ^ b * X ^ c ∧ x ^ b * X ^ c < Z ^ c
```

- `Nonprimitive262802.exponent_divisor_bound` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.exponent_divisor_bound {b c : ℕ} (hb : 0 < b) (hbc : b < c) (gap : c - b < c / b.gcd c) :
  b.gcd c ≤ b / b.gcd c
```

- `Nonprimitive262802.far_coprime` · line 146 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.far_coprime {b c : ℕ} (hb : 0 < b) (hfar : 2 * b ≤ c) (gap : c - b < c / b.gcd c) : b.Coprime c
```

- `Nonprimitive262802.base_bound` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.base_bound {x X Z D b c : ℕ} (hx : 1 < x) (hb : 0 < b) (hbc : b < c) (hD : 0 < D) (hDZ : D < Z)
  (eqn : x ^ b * X ^ c + D ^ b = Z ^ c) : Z ≤ x * X
```

- `Nonprimitive262802.Reduced.hg` · line 169 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hg {x z b c : ℕ} (self : Reduced x z b c) : 1 < self.g
```

- `Nonprimitive262802.Reduced.hX` · line 170 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hX {x z b c : ℕ} (self : Reduced x z b c) : 0 < self.X
```

- `Nonprimitive262802.Reduced.hXZ` · line 171 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hXZ {x z b c : ℕ} (self : Reduced x z b c) : self.X < self.Z
```

- `Nonprimitive262802.Reduced.hw` · line 172 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hw {x z b c : ℕ} (self : Reduced x z b c) : 1 < self.w
```

- `Nonprimitive262802.Reduced.hD` · line 173 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hD {x z b c : ℕ} (self : Reduced x z b c) : 0 < self.D
```

- `Nonprimitive262802.Reduced.hDZ` · line 174 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hDZ {x z b c : ℕ} (self : Reduced x z b c) : self.D < self.Z
```

- `Nonprimitive262802.Reduced.ex` · line 175 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.ex {x z b c : ℕ} (self : Reduced x z b c) : x = self.g * self.X
```

- `Nonprimitive262802.Reduced.ez` · line 176 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.ez {x z b c : ℕ} (self : Reduced x z b c) : z = self.g * self.Z
```

- `Nonprimitive262802.Reduced.cop` · line 177 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.cop {x z b c : ℕ} (self : Reduced x z b c) : self.X.Coprime self.Z
```

- `Nonprimitive262802.Reduced.cgx` · line 178 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.cgx {x z b c : ℕ} (self : Reduced x z b c) : self.g.Coprime self.X
```

- `Nonprimitive262802.Reduced.cgz` · line 179 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.cgz {x z b c : ℕ} (self : Reduced x z b c) : self.g.Coprime self.Z
```

- `Nonprimitive262802.Reduced.cgd` · line 180 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.cgd {x z b c : ℕ} (self : Reduced x z b c) : self.g.Coprime self.D
```

- `Nonprimitive262802.Reduced.eg` · line 181 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.eg {x z b c : ℕ} (self : Reduced x z b c) : self.g = self.w ^ (b / b.gcd c)
```

- `Nonprimitive262802.Reduced.sum` · line 182 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.sum {x z b c : ℕ} (self : Reduced x z b c) :
  self.X + self.Z = self.w ^ (c / b.gcd c - b / b.gcd c) * self.D
```

- `Nonprimitive262802.Reduced.eqn` · line 183 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.eqn {x z b c : ℕ} (self : Reduced x z b c) : x ^ b * self.X ^ c + self.D ^ b = self.Z ^ c
```

- `Nonprimitive262802.Reduced.hb` · line 184 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hb {x z b c : ℕ} (self : Reduced x z b c) : 0 < b
```

- `Nonprimitive262802.Reduced.hbc` · line 185 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hbc {x z b c : ℕ} (self : Reduced x z b c) : b < c
```

- `Nonprimitive262802.normalize_solution` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.normalize_solution {x z b c : ℕ} (hx : 0 < x) (hxz : x < z) (hb : 0 < b) (hbc : b < c)
  (hn : ¬x.Coprime z) (hv : ∀ (p : ℕ), Nat.Prime p → p ∣ x → p ∣ z → padicValNat p x = padicValNat p z)
  (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) : Nonempty (Reduced x z b c)
```

- `Nonprimitive262802.Reduced.gap` · line 203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.gap {x z b c : ℕ} (R : Reduced x z b c) : c - b < c / b.gcd c
```

- `Nonprimitive262802.Reduced.x_large` · line 207 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.x_large {x z b c : ℕ} (R : Reduced x z b c) : 1 < x
```

- `Nonprimitive262802.Reduced.z_bound` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.z_bound {x z b c : ℕ} (R : Reduced x z b c) : z ≤ x ^ 2
```

- `Nonprimitive262802.Reduced.sum_power` · line 216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.sum_power {x z b c : ℕ} (R : Reduced x z b c) : x + z = R.w ^ (c / b.gcd c) * R.D
```

- `Nonprimitive262802.Reduced.exponent_sizes` · line 225 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.exponent_sizes {x z b c : ℕ} (R : Reduced x z b c) :
  2 ^ (b / b.gcd c) ≤ x ∧ 2 ^ (c / b.gcd c) ≤ x + x ^ 2 ∧ b.gcd c ≤ b / b.gcd c
```

- `Nonprimitive262802.Reduced.wide_sizes` · line 236 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.wide_sizes {x z b c : ℕ} (R : Reduced x z b c) (hfar : 2 * b ≤ c) :
  R.g = R.w ^ b ∧ R.g ≤ R.X + R.Z ∧ (R.Z - 1) ^ 2 < R.g * R.X ^ 3
```

- `Nonprimitive262802.Reduced.wide_bound` · line 256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.wide_bound {x z b c : ℕ} (R : Reduced x z b c) (hfar : 2 * b ≤ c) :
  R.g < R.X ^ 3 + 2 * R.X + 2
```

- `Nonprimitive262802.Reduced.wide_nonproportional` · line 268 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.wide_nonproportional {x z b c : ℕ} (R : Reduced x z b c) (hfar : 2 * b ≤ c)
  (h1 : b = 1 → ¬x ∣ z) : 1 < R.X
```

- `Nonprimitive262802.quadratic_truncation` · line 296 · verified · axioms `propext`

```lean
Nonprimitive262802.quadratic_truncation.{u_1} {A : Type u_1} [CommRing A] {t : A} (ht : t ^ 3 = 0) (b : ℕ) :
  (1 + t) ^ b = 1 + ↑b * t + ↑(b.choose 2) * t ^ 2
```

- `Nonprimitive262802.triangle_square` · line 305 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.triangle_square (b : ℕ) : b.choose 2 + (b + 1).choose 2 = b ^ 2
```

- `Nonprimitive262802.consecutive_identity` · line 313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.consecutive_identity.{u_1} {A : Type u_1} [CommRing A] {x z : A} {b : ℕ} (hb : 0 < b) (hu : IsUnit z)
  (hx : x ^ 3 = 0) (eqn : x ^ (b + (b + 1)) + (x + z) ^ b = z ^ (b + 1)) : z + ↑((b + 1).choose 2) * x ^ 2 = 1 + ↑b * x
```

- `Nonprimitive262802.consecutive_mod` · line 340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.consecutive_mod {x z X b : ℕ} (hb : 0 < b) (div : X ∣ x) (cop : z.Coprime X)
  (eqn : x ^ (b + (b + 1)) + (x + z) ^ b = z ^ (b + 1)) : z + (b + 1).choose 2 * x ^ 2 ≡ 1 + b * x [MOD X ^ 3]
```

- `Nonprimitive262802.consecutive_size` · line 352 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.consecutive_size {x z X g b : ℕ} (hx : 1 < x) (hxz : x < z) (hz : z ≤ x ^ 2) (ex : x = g * X)
  (hm : z + (b + 1).choose 2 * x ^ 2 ≡ 1 + b * x [MOD X ^ 3]) : X < ((b + 1).choose 2 + 1) * g ^ 2
```

- `Nonprimitive262802.Reduced.consecutive_bound` · line 370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.consecutive_bound {x z b : ℕ} (R : Reduced x z b (b + 1))
  (eqn : x ^ (b + (b + 1)) + (x + z) ^ b = z ^ (b + 1)) : R.X < ((b + 1).choose 2 + 1) * R.g ^ 2
```

- `Nonprimitive262802.cube_sum_divisor` · line 380 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.cube_sum_divisor {w X Z D : ℕ} (sum : X + Z = w * D) (eqn : w ^ 4 * X ^ 5 + D ^ 2 = Z ^ 3) :
  w ∣ D ^ 2 + X ^ 3
```

- `Nonprimitive262802.small_cube_exclusion` · line 390 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.small_cube_exclusion {w Z D : ℕ} (hw : 1 < w) (hd : 0 < D) (sum : 1 + Z = w * D)
  (eqn : w ^ 4 + D ^ 2 = Z ^ 3) (est : (Z - 1) ^ 3 < w ^ 4) : False
```

- `Nonprimitive262802.Reduced.two_three` · line 414 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.two_three {x z : ℕ} (R : Reduced x z 2 3) : 1 < R.X
```

- `Nonprimitive262802.Reduced.not_proportional_two` · line 431 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.not_proportional_two {x z c : ℕ} (R : Reduced x z 2 c) : 1 < R.X
```

- `Nonprimitive262802.unit_gap_coprime` · line 439 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.unit_gap_coprime {x X Z b c : ℕ} (hb : 0 < b) (hc : 0 < c) (hz : 1 < Z)
  (eqn : x ^ b * X ^ c + 1 = Z ^ c) : b.Coprime c
```

- `Nonprimitive262802.difference_divisor` · line 462 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.difference_divisor {w Z t a c : ℕ} (hz : 1 < Z) (ht : 2 ≤ t) (es : Z + 1 = w ^ t)
  (eqn : w ^ a + 1 = Z ^ c) : Z ≤ 3
```

- `Nonprimitive262802.unit_proportional` · line 485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.unit_proportional {w Z b c : ℕ} (hw : 1 < w) (hz : 1 < Z) (hb : 2 ≤ b) (hc : b < c)
  (cop : b.Coprime c) (es : Z + 1 = w ^ (c - b)) (eqn : w ^ (b * b) + 1 = Z ^ c) : False
```

- `Nonprimitive262802.Reduced.proportional_bound` · line 526 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.proportional_bound {x z b c : ℕ} (R : Reduced x z b c) (h1 : b = 1 → ¬x ∣ z)
  (one : R.X = 1) : 2 ≤ R.D ∧ c * (c - b) < b ^ 2
```

### [`query.lean`](lean/unverified/query.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.not_coprime_iff_exists_prime_dvd`

No named theorems or lemmas found.

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `Nonprimitive262802.split_common` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.split_common {x z : ℕ} (hx : 0 < x) (hxz : x < z) (hn : ¬x.Coprime z)
  (hv : ∀ (p : ℕ), Nat.Prime p → p ∣ x → p ∣ z → padicValNat p x = padicValNat p z) :
  ∃ g X Z, 1 < g ∧ 0 < X ∧ X < Z ∧ x = g * X ∧ z = g * Z ∧ X.Coprime Z ∧ g.Coprime X ∧ g.Coprime Z
```

- `Nonprimitive262802.cancel_common` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.cancel_common {x z g X Z b c : ℕ} (hg : 1 < g) (ex : x = g * X) (ez : z = g * Z) (cg : g.Coprime Z)
  (hb : 0 < b) (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) :
  ∃ H D, g ^ c = H ^ b ∧ x + z = H * D ∧ x ^ b * X ^ c + D ^ b = Z ^ c ∧ g.Coprime D
```

- `Nonprimitive262802.reduce_bases` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.reduce_bases {g H x z X Z D b c : ℕ} (hg : 1 < g) (ex : x = g * X) (ez : z = g * Z) (hXZ : X < Z)
  (hb : 0 < b) (hbc : b < c) (eh : g ^ c = H ^ b) (ed : x + z = H * D) :
  ∃ w, 1 < w ∧ g = w ^ (b / b.gcd c) ∧ X + Z = w ^ (c / b.gcd c - b / b.gcd c) * D ∧ D < Z
```

- `Nonprimitive262802.power_gap` · line 91 · verified · axioms `propext`

```lean
Nonprimitive262802.power_gap {A B n : ℕ} (hab : A < B) (hn : 0 < n) : A ^ n + B ^ (n - 1) ≤ B ^ n
```

- `Nonprimitive262802.root_gap` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.root_gap {A Z D b c d s : ℕ} (hb : 0 < b) (hbc : b < c) (hd : 0 < d) (hD : 0 < D) (hDZ : D < Z)
  (ec : c = s * d) (eqn : A ^ d + D ^ b = Z ^ c) : c - b < s
```

- `Nonprimitive262802.exponent_gap` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.exponent_gap {x X Z D b c : ℕ} (hb : 0 < b) (hbc : b < c) (hD : 0 < D) (hDZ : D < Z)
  (eqn : x ^ b * X ^ c + D ^ b = Z ^ c) : c - b < c / b.gcd c
```

- `Nonprimitive262802.root_interval` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.root_interval {x X Z D b c : ℕ} (hb : 0 < b) (hbc : b < c) (hD : 0 < D) (hDZ : D < Z)
  (eqn : x ^ b * X ^ c + D ^ b = Z ^ c) : (Z - 1) ^ c < x ^ b * X ^ c ∧ x ^ b * X ^ c < Z ^ c
```

- `Nonprimitive262802.exponent_divisor_bound` · line 134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.exponent_divisor_bound {b c : ℕ} (hb : 0 < b) (hbc : b < c) (gap : c - b < c / b.gcd c) :
  b.gcd c ≤ b / b.gcd c
```

- `Nonprimitive262802.far_coprime` · line 149 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.far_coprime {b c : ℕ} (hb : 0 < b) (hfar : 2 * b ≤ c) (gap : c - b < c / b.gcd c) : b.Coprime c
```

- `Nonprimitive262802.base_bound` · line 158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.base_bound {x X Z D b c : ℕ} (hx : 1 < x) (hb : 0 < b) (hbc : b < c) (hD : 0 < D) (hDZ : D < Z)
  (eqn : x ^ b * X ^ c + D ^ b = Z ^ c) : Z ≤ x * X
```

- `Nonprimitive262802.Reduced.hg` · line 173 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hg {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : 1 < self.g
```

- `Nonprimitive262802.Reduced.hX` · line 174 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hX {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : 0 < self.X
```

- `Nonprimitive262802.Reduced.hXZ` · line 175 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hXZ {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : self.X < self.Z
```

- `Nonprimitive262802.Reduced.hw` · line 176 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hw {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : 1 < self.w
```

- `Nonprimitive262802.Reduced.hD` · line 177 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hD {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : 0 < self.D
```

- `Nonprimitive262802.Reduced.hDZ` · line 178 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hDZ {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : self.D < self.Z
```

- `Nonprimitive262802.Reduced.ex` · line 179 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.ex {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : x = self.g * self.X
```

- `Nonprimitive262802.Reduced.ez` · line 180 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.ez {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : z = self.g * self.Z
```

- `Nonprimitive262802.Reduced.cop` · line 181 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.cop {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : self.X.Coprime self.Z
```

- `Nonprimitive262802.Reduced.cgx` · line 182 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.cgx {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : self.g.Coprime self.X
```

- `Nonprimitive262802.Reduced.cgz` · line 183 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.cgz {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : self.g.Coprime self.Z
```

- `Nonprimitive262802.Reduced.cgd` · line 184 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.cgd {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : self.g.Coprime self.D
```

- `Nonprimitive262802.Reduced.eg` · line 185 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.eg {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) :
  self.g = self.w ^ (b / b.gcd c)
```

- `Nonprimitive262802.Reduced.sum` · line 186 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.sum {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) :
  self.X + self.Z = self.w ^ (c / b.gcd c - b / b.gcd c) * self.D
```

- `Nonprimitive262802.Reduced.eqn` · line 187 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.eqn {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) :
  x ^ b * self.X ^ c + self.D ^ b = self.Z ^ c
```

- `Nonprimitive262802.Reduced.hb` · line 188 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hb {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : 0 < b
```

- `Nonprimitive262802.Reduced.hbc` · line 189 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hbc {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : b < c
```

- `Nonprimitive262802.normalize_solution` · line 191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.normalize_solution {x z b c : ℕ} (hx : 0 < x) (hxz : x < z) (hb : 0 < b) (hbc : b < c)
  (hn : ¬x.Coprime z) (hv : ∀ (p : ℕ), Nat.Prime p → p ∣ x → p ∣ z → padicValNat p x = padicValNat p z)
  (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) : Nonempty (Nonprimitive262802.Reduced x z b c)
```

- `Nonprimitive262802.Reduced.gap` · line 207 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.gap {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) : c - b < c / b.gcd c
```

- `Nonprimitive262802.Reduced.x_large` · line 211 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.x_large {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) : 1 < x
```

- `Nonprimitive262802.Reduced.z_bound` · line 216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.z_bound {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) : z ≤ x ^ 2
```

- `Nonprimitive262802.Reduced.sum_power` · line 220 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.sum_power {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) :
  x + z = R.w ^ (c / b.gcd c) * R.D
```

- `Nonprimitive262802.Reduced.exponent_sizes` · line 229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.exponent_sizes {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) :
  2 ^ (b / b.gcd c) ≤ x ∧ 2 ^ (c / b.gcd c) ≤ x + x ^ 2 ∧ b.gcd c ≤ b / b.gcd c
```

- `Nonprimitive262802.Reduced.wide_sizes` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.wide_sizes {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) (hfar : 2 * b ≤ c) :
  R.g = R.w ^ b ∧ R.g ≤ R.X + R.Z ∧ (R.Z - 1) ^ 2 < R.g * R.X ^ 3
```

- `Nonprimitive262802.Reduced.wide_bound` · line 260 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.wide_bound {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) (hfar : 2 * b ≤ c) :
  R.g < R.X ^ 3 + 2 * R.X + 2
```

- `Nonprimitive262802.Reduced.wide_nonproportional` · line 272 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.wide_nonproportional {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c)
  (hfar : 2 * b ≤ c) (h1 : b = 1 → ¬x ∣ z) : 1 < R.X
```

- `Nonprimitive262802.quadratic_truncation` · line 300 · verified · axioms `propext`

```lean
Nonprimitive262802.quadratic_truncation.{u_1} {A : Type u_1} [CommRing A] {t : A} (ht : t ^ 3 = 0) (b : ℕ) :
  (1 + t) ^ b = 1 + ↑b * t + ↑(b.choose 2) * t ^ 2
```

- `Nonprimitive262802.triangle_square` · line 310 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.triangle_square (b : ℕ) : b.choose 2 + (b + 1).choose 2 = b ^ 2
```

- `Nonprimitive262802.consecutive_identity` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.consecutive_identity.{u_1} {A : Type u_1} [CommRing A] {x z : A} {b : ℕ} (hb : 0 < b) (hu : IsUnit z)
  (hx : x ^ 3 = 0) (eqn : x ^ (b + (b + 1)) + (x + z) ^ b = z ^ (b + 1)) : z + ↑((b + 1).choose 2) * x ^ 2 = 1 + ↑b * x
```

- `Nonprimitive262802.consecutive_mod` · line 346 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.consecutive_mod {x z X b : ℕ} (hb : 0 < b) (div : X ∣ x) (cop : z.Coprime X)
  (eqn : x ^ (b + (b + 1)) + (x + z) ^ b = z ^ (b + 1)) : z + (b + 1).choose 2 * x ^ 2 ≡ 1 + b * x [MOD X ^ 3]
```

- `Nonprimitive262802.consecutive_size` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.consecutive_size {x z X g b : ℕ} (hx : 1 < x) (hxz : x < z) (hz : z ≤ x ^ 2) (ex : x = g * X)
  (hm : z + (b + 1).choose 2 * x ^ 2 ≡ 1 + b * x [MOD X ^ 3]) : X < ((b + 1).choose 2 + 1) * g ^ 2
```

- `Nonprimitive262802.Reduced.consecutive_bound` · line 376 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.consecutive_bound {x z b : ℕ} (R : Nonprimitive262802.Reduced x z b (b + 1))
  (eqn : x ^ (b + (b + 1)) + (x + z) ^ b = z ^ (b + 1)) : R.X < ((b + 1).choose 2 + 1) * R.g ^ 2
```

- `Nonprimitive262802.cube_sum_divisor` · line 386 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.cube_sum_divisor {w X Z D : ℕ} (sum : X + Z = w * D) (eqn : w ^ 4 * X ^ 5 + D ^ 2 = Z ^ 3) :
  w ∣ D ^ 2 + X ^ 3
```

- `Nonprimitive262802.small_cube_exclusion` · line 396 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.small_cube_exclusion {w Z D : ℕ} (hw : 1 < w) (hd : 0 < D) (sum : 1 + Z = w * D)
  (eqn : w ^ 4 + D ^ 2 = Z ^ 3) (est : (Z - 1) ^ 3 < w ^ 4) : False
```

- `Nonprimitive262802.Reduced.two_three` · line 420 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.two_three {x z : ℕ} (R : Nonprimitive262802.Reduced x z 2 3) : 1 < R.X
```

- `Nonprimitive262802.Reduced.not_proportional_two` · line 437 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.not_proportional_two {x z c : ℕ} (R : Nonprimitive262802.Reduced x z 2 c) : 1 < R.X
```

- `Nonprimitive262802.aux_polynomial` · line 445 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.aux_polynomial {t P Q R : ℚ} (ht : 0 < t) (hts : t ≤ 1 / 16) (hp : P = 6 + 4 * t + t ^ 2)
  (hq : Q = 108 + 136 * t + 66 * t ^ 2 + 12 * t ^ 3 + t ^ 4) (hr : R = 72 * P + t * Q) :
  6 ≤ P ∧ P ≤ 7 ∧ 0 < Q ∧ Q ≤ 128 ∧ 0 < R ∧ R ≤ 512 ∧ P ^ 3 = 216 + t * R
```

- `Nonprimitive262802.aux_identity` · line 471 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.aux_identity {t u x v L M F P Q R : ℚ} (hu : u ^ 3 = x * (1 - v)) (hut : u ^ 2 * t = 1 - v)
  (hl : L = M + F * v) (hm : M = u * P) (hp : P ^ 3 = 216 + t * R) (hr : R = 72 * P + t * Q) :
  L ^ 3 - 72 * L - 216 * x = u * t * Q + v * (F * (L ^ 2 + L * M + M ^ 2 - 72) - u * R - 216 * x)
```

- `Nonprimitive262802.aux_estimate` · line 481 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.aux_estimate {t u x v L F : ℚ} (ht : 0 < t) (hts : t ≤ 1 / 16) (hu1 : 1 ≤ u) (hux : u ≤ x / 16)
  (hut1 : u * t ≤ 1 / 4) (hv : 0 < v) (hf : 8 * x ≤ F) (hfv : F * v * u ^ 2 ≤ 9 / 64) (hu : u ^ 3 = x * (1 - v))
  (hut : u ^ 2 * t = 1 - v) (hl : L = u * (6 + 4 * t + t ^ 2) + F * v) :
  0 < L ^ 3 - 72 * L - 216 * x ∧ L ^ 3 - 72 * L - 216 * x < 64
```

- `Nonprimitive262802.rational_estimate` · line 532 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.rational_estimate {x z : ℚ} (hx : 64 ≤ x) (hz0 : 0 < z) (hz : z ≤ x ^ 2)
  (eqn : x ^ 10 + (x + z) ^ 4 = z ^ 6) :
  have L := 2 * (z ^ 3 - x ^ 5) - z - 4 * x;
  0 < L ^ 3 - 72 * L - 216 * x ∧ L ^ 3 - 72 * L - 216 * x < 64
```

- `Nonprimitive262802.large_multiple` · line 589 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.large_multiple {w : ℕ} {E J D : ℤ} (hw : 1 < w) (he : 0 < E)
  (eqn : E = ↑w ^ 6 * J + 72 * ↑w ^ 3 * D) : 64 ≤ E
```

- `Nonprimitive262802.large_four_six` · line 605 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.large_four_six {w x z X Z D : ℕ} (hw : 1 < w) (hx : 64 ≤ x) (hz0 : 0 < z) (hz : z ≤ x ^ 2)
  (ex : x = w ^ 2 * X) (ez : z = w ^ 2 * Z) (ed : x + z = w ^ 3 * D) (eqn : x ^ 10 + (x + z) ^ 4 = z ^ 6) : False
```

- `Nonprimitive262802.small_four_six` · line 629 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.small_four_six {x z : ℕ} (h4 : 4 ≤ x) (hx : x < 64) (hz : z ≤ x ^ 2)
  (eqn : x ^ 10 + (x + z) ^ 4 = z ^ 6) : False
```

- `Nonprimitive262802.Reduced.no_four_six` · line 649 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.no_four_six {x z : ℕ} (R : Nonprimitive262802.Reduced x z 4 6)
  (eqn : x ^ 10 + (x + z) ^ 4 = z ^ 6) : False
```

- `Nonprimitive262802.Reduced.four_coprime` · line 663 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.four_coprime {x z c : ℕ} (R : Nonprimitive262802.Reduced x z 4 c)
  (eqn : x ^ (4 + c) + (x + z) ^ 4 = z ^ c) : Nat.Coprime 4 c
```

- `Nonprimitive262802.unit_gap_coprime` · line 673 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.unit_gap_coprime {x X Z b c : ℕ} (hb : 0 < b) (hc : 0 < c) (hz : 1 < Z)
  (eqn : x ^ b * X ^ c + 1 = Z ^ c) : b.Coprime c
```

- `Nonprimitive262802.difference_divisor` · line 696 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.difference_divisor {w Z t a c : ℕ} (hz : 1 < Z) (ht : 2 ≤ t) (es : Z + 1 = w ^ t)
  (eqn : w ^ a + 1 = Z ^ c) : Z ≤ 3
```

- `Nonprimitive262802.unit_proportional` · line 720 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.unit_proportional {w Z b c : ℕ} (hw : 1 < w) (hz : 1 < Z) (hb : 2 ≤ b) (hc : b < c)
  (cop : b.Coprime c) (es : Z + 1 = w ^ (c - b)) (eqn : w ^ (b * b) + 1 = Z ^ c) : False
```

- `Nonprimitive262802.Reduced.proportional_bound` · line 761 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.proportional_bound {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c)
  (h1 : b = 1 → ¬x ∣ z) (one : R.X = 1) : 2 ≤ R.D ∧ c * (c - b) < b ^ 2
```

- `Nonprimitive262802.exp_dominates` · line 807 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.exp_dominates {n : ℕ} (h : 5 ≤ n) : n ^ 2 + n < 2 ^ n
```

- `Nonprimitive262802.scaled_bound` · line 814 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.scaled_bound {d r s : ℕ} (hd : 2 ≤ d) (hrs : r < s) (gap : d * s - d * r < s) : d * s ≤ r ^ 2 + r
```

- `Nonprimitive262802.scaled_cases` · line 838 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.scaled_cases {d r s x : ℕ} (hd : 2 ≤ d) (hrs : r < s) (gap : d * s - d * r < s) (h3 : ¬3 ∣ d)
  (h4 : ¬4 ∣ d) (low : 2 ^ r ≤ x) (hi : x ≤ d * s) : d = 2 ∧ (r = 2 ∧ s = 3 ∨ r = 3 ∧ (s = 4 ∨ s = 5))
```

- `Nonprimitive262802.tiny_proportional` · line 862 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.tiny_proportional {g X x : ℕ} (hg : 1 < g) (hx : 0 < X) (ex : x = g * X) (cop : g.Coprime X)
  (h : x ≤ 4) : X = 1
```

- `Nonprimitive262802.Reduced.small_coprime_impossible` · line 871 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.small_coprime_impossible {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c)
  (cop : b.Coprime c) (h1 : b = 1 → ¬x ∣ z) (h : x ≤ 4) : False
```

- `Nonprimitive262802.Reduced.c_lt_x` · line 888 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.c_lt_x {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) (h1 : b = 1 → ¬x ∣ z)
  (h3 : ¬3 ∣ b.gcd c) (h4 : ¬4 ∣ b.gcd c) (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) : c < x
```

- `Nonprimitive262802.three_growth` · line 945 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.three_growth (c : ℕ) : (c + 2) * 2 ^ c ≤ 3 ^ (c + 1)
```

- `Nonprimitive262802.odd_factor` · line 952 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.odd_factor {m : ℕ} (hm : 2 < m) (h4 : ¬4 ∣ m) : ∃ p, Nat.Prime p ∧ p ≠ 2 ∧ p ∣ m
```

- `Nonprimitive262802.odd_power_obstruction` · line 962 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.odd_power_obstruction {Z c p : ℕ} (hz1 : 1 < Z) (hc : 0 < c) (hz : Z ≤ 2 ^ c) (hp : Nat.Prime p)
  (hne : p ≠ 2) (hpz : p ∣ Z - 1) (pp : p ^ (c + 1) ∣ Z ^ c - 1) : False
```

- `Nonprimitive262802.two_unit_exclusion` · line 986 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.two_unit_exclusion {X Z c : ℕ} (hx : 1 < X) (hxz : X < Z) (hodd : Nat.Coprime 2 X) (hc : 0 < c)
  (hz : Z ≤ 2 ^ c) (eqn : 2 * X ^ (c + 1) + 1 = Z ^ c) : False
```

- `Nonprimitive262802.Reduced.ratio_estimate` · line 1014 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.ratio_estimate {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c)
  (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) (le : z ≤ 2 * x) : x ^ (b / b.gcd c) < 2 ^ (c / b.gcd c)
```

- `Nonprimitive262802.Reduced.one_separation` · line 1029 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.one_separation {x z c : ℕ} (R : Nonprimitive262802.Reduced x z 1 c) (h1 : ¬x ∣ z)
  (hxc : x < 2 ^ c) (le : z ≤ 2 * x) : False
```

- `Nonprimitive262802.Reduced.separation` · line 1075 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.separation {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) (h1 : b = 1 → ¬x ∣ z)
  (hcx : c < x) (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) : 2 * x < z
```

- `Nonprimitive262802.Reduced.double_ratio` · line 1100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.double_ratio {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) (h : 2 * x < z) :
  2 * R.X < R.Z ∧ 2 ^ c < x ^ b
```

- `Nonprimitive262802.Reduced.not_power_two_sum` · line 1111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.not_power_two_sum {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c)
  (h1 : b = 1 → ¬x ∣ z) (sep : 2 * x < z) (hw : R.w = 2) : 1 < R.D
```

- `Nonprimitive262802.Reduced.perfect_power_restriction` · line 1164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.perfect_power_restriction {x z b c n m : ℕ} (R : Nonprimitive262802.Reduced x z b c)
  (ex : x = m ^ n) : c - b < c / (n * b).gcd c
```

- `Nonprimitive262802.Reduced.not_c_power` · line 1175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.not_c_power {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) (m : ℕ) : x ^ b ≠ m ^ c
```

- `Nonprimitive262802.Reduced.residues` · line 1185 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.residues {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c)
  (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) : R.Z ∣ x ^ c + 1 ∧ R.X ∣ z ^ (c - b) - 1 ∧ ↑x ^ b = (-1) ^ c
```

- `Nonprimitive262802.Reduced.square_separation` · line 1230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.square_separation {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) (hx : 3 ≤ x)
  (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) : R.g * x ^ 2 < z ^ 2
```

- `Nonprimitive262802.Reduced.one_bound` · line 1262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.one_bound {x z c : ℕ} (R : Nonprimitive262802.Reduced x z 1 c)
  (eqn : x ^ (1 + c) + (x + z) ^ 1 = z ^ c) : x < R.g ^ c ^ 2
```

- `Nonprimitive262802.signed_power_bound` · line 1298 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.signed_power_bound {X z k G n : ℕ} (hn : 0 < n) (hk : k < G) (hz : ↑z ^ n = 1)
  (h : ↑k * ↑z = ↑G ∨ ↑k * ↑z = -↑G) : X < 2 * G ^ n
```

- `Nonprimitive262802.Reduced.one_sharp` · line 1324 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.one_sharp {x z c : ℕ} (R : Nonprimitive262802.Reduced x z 1 c)
  (eqn : x ^ (1 + c) + (x + z) ^ 1 = z ^ c) (sep : 2 * x < z) : R.X < 2 * R.g ^ (c * (c - 1))
```

### [`scout-mo-262802.R1.H2.lean`](lean/unverified/scout-mo-262802.R1.H2.lean)

**unverified — fails.**

First error

> unsolved goals
> x z b c : ℕ
> hx : 0 < x
> hxz : x < z
> hb : 0 < b
> hbc : b < c
> hn : ¬x.Coprime z
> h3 : ¬3 ∣ b.gcd c
> h4 : ¬4 ∣ b.gcd c
> h1 : b = 1 → ¬x ∣ z
> h2 : b = 2 → Odd c
> hv :
>   ∀ (p : ℕ),
>     Nat.Prime p → p ∣ x → p ∣ z → padicValNat p x = padicValNat p z ∧ b * padicValNat p (x + z) = c * padicValNat p x
> eqn : x ^ (b + c) + (x + z) ^ b = z ^ c
> R : Nonprimitive262802.Reduced x z b c
> hcx : c < x
> hz : z ≤ x ^ 2
> hgap : c - b < c / b.gcd c
> hsizes : 2 ^ (b / b.gcd c) ≤ x ∧ 2 ^ (c / b.gcd c) ≤ x + x ^ 2 ∧ b.gcd c ≤ b / b.gcd c
> sep : 2 * x < z
> sep2 : R.g * x ^ 2 < z ^ 2
> hpow : 2 * R.X < R.Z ∧ 2 ^ c < x ^ b
> hres : R.Z ∣ x ^ c + 1 ∧ R.X ∣ z ^ (c - b) - 1 ∧ ↑x ^ b = (-1) ^ c
> hn2 : R.w = 2 → 1 < R.D
> hprop : R.X = 1 → 2 ≤ R.D ∧ c * (c - b) < b ^ 2
> ⊢ False

- `split_common` · line 6 · unverified · axioms unavailable

```lean
theorem split_common {x z : ℕ} (hx : 0 < x) (hxz : x < z) (hn : ¬x.Coprime z)
    (hv : ∀ p : ℕ, p.Prime → p ∣ x → p ∣ z → padicValNat p x = padicValNat p z) :
    ∃ g X Z : ℕ, 1 < g ∧ 0 < X ∧ X < Z ∧ x = g * X ∧ z = g * Z ∧
      X.Coprime Z ∧ g.Coprime X ∧ g.Coprime Z
```

- `cancel_common` · line 36 · unverified · axioms unavailable

```lean
theorem cancel_common {x z g X Z b c : ℕ} (hg : 1 < g) (ex : x = g * X)
    (ez : z = g * Z) (cg : g.Coprime Z) (hb : 0 < b)
    (eqn : x^(b+c) + (x+z)^b = z^c) :
    ∃ H D : ℕ, g^c = H^b ∧ x+z = H*D ∧ x^b * X^c + D^b = Z^c ∧ g.Coprime D
```

- `reduce_bases` · line 67 · unverified · axioms unavailable

```lean
theorem reduce_bases {g H x z X Z D b c : ℕ}
    (hg : 1 < g) (ex : x = g * X) (ez : z = g * Z)
    (hXZ : X < Z) (hb : 0 < b) (hbc : b < c)
    (eh : g^c = H^b) (ed : x+z = H * D) :
    ∃ w : ℕ, 1 < w ∧ g = w^(b / b.gcd c) ∧
      X + Z = w^(c / b.gcd c - b / b.gcd c) * D ∧ D < Z
```

- `power_gap` · line 92 · unverified · axioms unavailable

```lean
theorem power_gap {A B n : ℕ} (hab : A < B) (hn : 0 < n) :
    A^n + B^(n-1) ≤ B^n
```

- `root_gap` · line 102 · unverified · axioms unavailable

```lean
theorem root_gap {A Z D b c d s : ℕ} (hb : 0 < b) (hbc : b < c) (hd : 0 < d)
    (hD : 0 < D) (hDZ : D < Z) (ec : c = s*d) (eqn : A^d + D^b = Z^c) :
    c-b < s
```

- `exponent_gap` · line 116 · unverified · axioms unavailable

```lean
theorem exponent_gap {x X Z D b c : ℕ} (hb : 0 < b) (hbc : b < c)
    (hD : 0 < D) (hDZ : D < Z) (eqn : x^b * X^c + D^b = Z^c) :
    c-b < c / b.gcd c
```

- `root_interval` · line 124 · unverified · axioms unavailable

```lean
theorem root_interval {x X Z D b c : ℕ} (hb : 0 < b) (hbc : b < c)
    (hD : 0 < D) (hDZ : D < Z) (eqn : x^b * X^c + D^b = Z^c) :
    (Z-1)^c < x^b * X^c ∧ x^b * X^c < Z^c
```

- `exponent_divisor_bound` · line 134 · unverified · axioms unavailable

```lean
theorem exponent_divisor_bound {b c : ℕ} (hb : 0 < b) (hbc : b < c)
    (gap : c-b < c / b.gcd c) : b.gcd c ≤ b / b.gcd c
```

- `far_coprime` · line 149 · unverified · axioms unavailable

```lean
theorem far_coprime {b c : ℕ} (hb : 0 < b) (hfar : 2*b ≤ c)
    (gap : c-b < c / b.gcd c) : b.Coprime c
```

- `base_bound` · line 158 · unverified · axioms unavailable

```lean
theorem base_bound {x X Z D b c : ℕ} (hx : 1 < x) (hb : 0 < b) (hbc : b < c)
    (hD : 0 < D) (hDZ : D < Z) (eqn : x^b * X^c + D^b = Z^c) : Z ≤ x * X
```

- `normalize_solution` · line 191 · unverified · axioms unavailable

```lean
theorem normalize_solution {x z b c : ℕ} (hx : 0 < x) (hxz : x < z)
    (hb : 0 < b) (hbc : b < c) (hn : ¬x.Coprime z)
    (hv : ∀ p : ℕ, p.Prime → p ∣ x → p ∣ z → padicValNat p x = padicValNat p z)
    (eqn : x^(b+c) + (x+z)^b = z^c) : Nonempty (Reduced x z b c)
```

- `gap` · line 207 · unverified · axioms unavailable

```lean
theorem gap : c-b < c / b.gcd c
```

- `x_large` · line 211 · unverified · axioms unavailable

```lean
theorem x_large : 1 < x
```

- `z_bound` · line 216 · unverified · axioms unavailable

```lean
theorem z_bound : z ≤ x^2
```

- `sum_power` · line 220 · unverified · axioms unavailable

```lean
theorem sum_power : x+z = R.w^(c / b.gcd c) * R.D
```

- `exponent_sizes` · line 229 · unverified · axioms unavailable

```lean
theorem exponent_sizes :
    2^(b / b.gcd c) ≤ x ∧ 2^(c / b.gcd c) ≤ x + x^2 ∧ b.gcd c ≤ b / b.gcd c
```

- `wide_sizes` · line 240 · unverified · axioms unavailable

```lean
theorem wide_sizes (hfar : 2*b ≤ c) :
    R.g = R.w^b ∧ R.g ≤ R.X + R.Z ∧ (R.Z-1)^2 < R.g * R.X^3
```

- `wide_bound` · line 260 · unverified · axioms unavailable

```lean
theorem wide_bound (hfar : 2*b ≤ c) : R.g < R.X^3 + 2*R.X + 2
```

- `wide_nonproportional` · line 272 · unverified · axioms unavailable

```lean
theorem wide_nonproportional (hfar : 2*b ≤ c) (h1 : b = 1 → ¬ x ∣ z) :
    1 < R.X
```

- `quadratic_truncation` · line 301 · unverified · axioms unavailable

```lean
theorem quadratic_truncation {A : Type*} [CommRing A] {t : A} (ht : t^3 = 0) (b : ℕ) :
    (1+t)^b = 1 + b*t + (b.choose 2 : A)*t^2
```

- `triangle_square` · line 310 · unverified · axioms unavailable

```lean
theorem triangle_square (b : ℕ) : b.choose 2 + (b+1).choose 2 = b^2
```

- `consecutive_identity` · line 319 · unverified · axioms unavailable

```lean
theorem consecutive_identity {A : Type*} [CommRing A] {x z : A} {b : ℕ}
    (hb : 0 < b) (hu : IsUnit z) (hx : x^3 = 0)
    (eqn : x^(b+(b+1)) + (x+z)^b = z^(b+1)) :
    z + ((b+1).choose 2 : A)*x^2 = 1 + b*x
```

- `consecutive_mod` · line 346 · unverified · axioms unavailable

```lean
theorem consecutive_mod {x z X b : ℕ} (hb : 0 < b) (div : X ∣ x)
    (cop : z.Coprime X) (eqn : x^(b+(b+1)) + (x+z)^b = z^(b+1)) :
    z + (b+1).choose 2 * x^2 ≡ 1 + b*x [MOD X^3]
```

- `consecutive_size` · line 358 · unverified · axioms unavailable

```lean
theorem consecutive_size {x z X g b : ℕ} (hx : 1 < x) (hxz : x < z)
    (hz : z ≤ x^2) (ex : x = g*X)
    (hm : z + (b+1).choose 2 * x^2 ≡ 1 + b*x [MOD X^3]) :
    X < ((b+1).choose 2 + 1) * g^2
```

- `Reduced.consecutive_bound` · line 376 · unverified · axioms unavailable

```lean
theorem Reduced.consecutive_bound {x z b : ℕ} (R : Reduced x z b (b+1))
    (eqn : x^(b+(b+1)) + (x+z)^b = z^(b+1)) :
    R.X < ((b+1).choose 2 + 1) * R.g^2
```

- `cube_sum_divisor` · line 386 · unverified · axioms unavailable

```lean
theorem cube_sum_divisor {w X Z D : ℕ} (sum : X+Z = w*D)
    (eqn : w^4 * X^5 + D^2 = Z^3) : w ∣ D^2 + X^3
```

- `small_cube_exclusion` · line 396 · unverified · axioms unavailable

```lean
theorem small_cube_exclusion {w Z D : ℕ} (hw : 1 < w) (hd : 0 < D)
    (sum : 1+Z = w*D) (eqn : w^4 + D^2 = Z^3)
    (est : (Z-1)^3 < w^4) : False
```

- `Reduced.two_three` · line 420 · unverified · axioms unavailable

```lean
theorem Reduced.two_three {x z : ℕ} (R : Reduced x z 2 3) : 1 < R.X
```

- `Reduced.not_proportional_two` · line 437 · unverified · axioms unavailable

```lean
theorem Reduced.not_proportional_two {x z c : ℕ} (R : Reduced x z 2 c) :
    1 < R.X
```

- `aux_polynomial` · line 448 · unverified · axioms unavailable

```lean
theorem aux_polynomial {t P Q R : ℚ} (ht : 0 < t) (hts : t ≤ 1/16)
    (hp : P = 6 + 4*t + t^2) (hq : Q = 108 + 136*t + 66*t^2 + 12*t^3 + t^4)
    (hr : R = 72*P + t*Q) :
    6 ≤ P ∧ P ≤ 7 ∧ 0 < Q ∧ Q ≤ 128 ∧ 0 < R ∧ R ≤ 512 ∧ P^3 = 216 + t*R
```

- `aux_identity` · line 471 · unverified · axioms unavailable

```lean
theorem aux_identity {t u x v L M F P Q R : ℚ}
    (hu : u^3 = x*(1-v)) (hut : u^2*t = 1-v)
    (hl : L = M+F*v) (hm : M = u*P) (hp : P^3 = 216+t*R) (hr : R = 72*P + t*Q) :
    L^3 - 72*L - 216*x =
      u*t*Q + v*(F*(L^2+L*M+M^2-72) - u*R - 216*x)
```

- `aux_estimate` · line 481 · unverified · axioms unavailable

```lean
theorem aux_estimate {t u x v L F : ℚ} (ht : 0 < t) (hts : t ≤ 1/16)
    (hu1 : 1 ≤ u) (hux : u ≤ x/16) (hut1 : u*t ≤ 1/4)
    (hv : 0 < v) (hf : 8*x ≤ F) (hfv : F*v*u^2 ≤ 9/64)
    (hu : u^3 = x*(1-v)) (hut : u^2*t = 1-v)
    (hl : L = u*(6+4*t+t^2) + F*v) :
    0 < L^3 - 72*L - 216*x ∧ L^3 - 72*L - 216*x < 64
```

- `rational_estimate` · line 532 · unverified · axioms unavailable

```lean
theorem rational_estimate {x z : ℚ} (hx : 64 ≤ x) (hz0 : 0 < z) (hz : z ≤ x^2)
    (eqn : x^10 + (x+z)^4 = z^6) :
    let L
```

- `large_multiple` · line 590 · unverified · axioms unavailable

```lean
theorem large_multiple {w : ℕ} {E J D : ℤ} (hw : 1 < w) (he : 0 < E)
    (eqn : E = (w:ℤ)^6 * J + 72*(w:ℤ)^3 * D) : 64 ≤ E
```

- `large_four_six` · line 605 · unverified · axioms unavailable

```lean
theorem large_four_six {w x z X Z D : ℕ} (hw : 1 < w) (hx : 64 ≤ x)
    (hz0 : 0 < z) (hz : z ≤ x^2)
    (ex : x = w^2 * X) (ez : z = w^2 * Z) (ed : x+z = w^3 * D)
    (eqn : x^10 + (x+z)^4 = z^6) : False
```

- `small_four_six` · line 630 · unverified · axioms unavailable

```lean
theorem small_four_six {x z : ℕ} (h4 : 4 ≤ x) (hx : x < 64) (hz : z ≤ x^2)
    (eqn : x^10 + (x+z)^4 = z^6) : False
```

- `Reduced.no_four_six` · line 649 · unverified · axioms unavailable

```lean
theorem Reduced.no_four_six {x z : ℕ} (R : Reduced x z 4 6)
    (eqn : x^10 + (x+z)^4 = z^6) : False
```

- `Reduced.four_coprime` · line 663 · unverified · axioms unavailable

```lean
theorem Reduced.four_coprime {x z c : ℕ} (R : Reduced x z 4 c)
    (eqn : x^(4+c) + (x+z)^4 = z^c) : Nat.Coprime 4 c
```

- `unit_gap_coprime` · line 673 · unverified · axioms unavailable

```lean
theorem unit_gap_coprime {x X Z b c : ℕ} (hb : 0 < b) (hc : 0 < c)
    (hz : 1 < Z) (eqn : x^b * X^c + 1 = Z^c) : b.Coprime c
```

- `difference_divisor` · line 697 · unverified · axioms unavailable

```lean
theorem difference_divisor {w Z t a c : ℕ} (hz : 1 < Z) (ht : 2 ≤ t)
    (es : Z+1 = w^t) (eqn : w^a+1 = Z^c) : Z ≤ 3
```

- `unit_proportional` · line 720 · unverified · axioms unavailable

```lean
theorem unit_proportional {w Z b c : ℕ} (hw : 1 < w) (hz : 1 < Z) (hb : 2 ≤ b)
    (hc : b < c) (cop : b.Coprime c) (es : Z+1 = w^(c-b))
    (eqn : w^(b*b)+1 = Z^c) : False
```

- `Reduced.proportional_bound` · line 761 · unverified · axioms unavailable

```lean
theorem Reduced.proportional_bound {x z b c : ℕ} (R : Reduced x z b c)
    (h1 : b = 1 → ¬ x ∣ z) (one : R.X = 1) :
    2 ≤ R.D ∧ c*(c-b) < b^2
```

- `exp_dominates` · line 807 · unverified · axioms unavailable

```lean
theorem exp_dominates {n : ℕ} (h : 5 ≤ n) : n^2+n < 2^n
```

- `scaled_bound` · line 815 · unverified · axioms unavailable

```lean
theorem scaled_bound {d r s : ℕ} (hd : 2 ≤ d) (hrs : r < s)
    (gap : d*s - d*r < s) : d*s ≤ r^2+r
```

- `scaled_cases` · line 838 · unverified · axioms unavailable

```lean
theorem scaled_cases {d r s x : ℕ} (hd : 2 ≤ d) (hrs : r < s)
    (gap : d*s - d*r < s) (h3 : ¬3 ∣ d) (h4 : ¬4 ∣ d)
    (low : 2^r ≤ x) (hi : x ≤ d*s) :
    d = 2 ∧ ((r = 2 ∧ s = 3) ∨ (r = 3 ∧ (s = 4 ∨ s = 5)))
```

- `tiny_proportional` · line 862 · unverified · axioms unavailable

```lean
theorem tiny_proportional {g X x : ℕ} (hg : 1 < g) (hx : 0 < X) (ex : x = g*X)
    (cop : g.Coprime X) (h : x ≤ 4) : X = 1
```

- `Reduced.small_coprime_impossible` · line 871 · unverified · axioms unavailable

```lean
theorem Reduced.small_coprime_impossible {x z b c : ℕ} (R : Reduced x z b c)
    (cop : b.Coprime c) (h1 : b = 1 → ¬x ∣ z) (h : x ≤ 4) : False
```

- `Reduced.c_lt_x` · line 888 · unverified · axioms unavailable

```lean
theorem Reduced.c_lt_x {x z b c : ℕ} (R : Reduced x z b c)
    (h1 : b = 1 → ¬x ∣ z) (h3 : ¬3 ∣ b.gcd c) (h4 : ¬4 ∣ b.gcd c)
    (eqn : x^(b+c)+(x+z)^b = z^c) : c < x
```

- `three_growth` · line 945 · unverified · axioms unavailable

```lean
theorem three_growth (c : ℕ) : (c+2)*2^c ≤ 3^(c+1)
```

- `odd_factor` · line 952 · unverified · axioms unavailable

```lean
theorem odd_factor {m : ℕ} (hm : 2 < m) (h4 : ¬4 ∣ m) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ m
```

- `odd_power_obstruction` · line 963 · unverified · axioms unavailable

```lean
theorem odd_power_obstruction {Z c p : ℕ} (hz1 : 1 < Z) (hc : 0 < c)
    (hz : Z ≤ 2^c) (hp : p.Prime) (hne : p ≠ 2) (hpz : p ∣ Z-1)
    (pp : p^(c+1) ∣ Z^c-1) : False
```

- `two_unit_exclusion` · line 986 · unverified · axioms unavailable

```lean
theorem two_unit_exclusion {X Z c : ℕ} (hx : 1 < X) (hxz : X < Z)
    (hodd : Nat.Coprime 2 X) (hc : 0 < c) (hz : Z ≤ 2^c)
    (eqn : 2 * X^(c+1) + 1 = Z^c) : False
```

- `Reduced.ratio_estimate` · line 1014 · unverified · axioms unavailable

```lean
theorem Reduced.ratio_estimate {x z b c : ℕ} (R : Reduced x z b c)
    (eqn : x^(b+c)+(x+z)^b = z^c) (le : z ≤ 2*x) :
    x^(b / b.gcd c) < 2^(c / b.gcd c)
```

- `Reduced.one_separation` · line 1029 · unverified · axioms unavailable

```lean
theorem Reduced.one_separation {x z c : ℕ} (R : Reduced x z 1 c)
    (h1 : ¬ x ∣ z) (hxc : x < 2^c) (le : z ≤ 2*x) : False
```

- `Reduced.separation` · line 1076 · unverified · axioms unavailable

```lean
theorem Reduced.separation {x z b c : ℕ} (R : Reduced x z b c) (h1 : b = 1 → ¬x ∣ z)
    (hcx : c < x) (eqn : x^(b+c)+(x+z)^b = z^c) : 2*x < z
```

- `Reduced.double_ratio` · line 1100 · unverified · axioms unavailable

```lean
theorem Reduced.double_ratio {x z b c : ℕ} (R : Reduced x z b c)
    (h : 2*x < z) : 2*R.X < R.Z ∧ 2^c < x^b
```

- `Reduced.not_power_two_sum` · line 1111 · unverified · axioms unavailable

```lean
theorem Reduced.not_power_two_sum {x z b c : ℕ} (R : Reduced x z b c)
    (h1 : b = 1 → ¬x ∣ z) (sep : 2*x < z) (hw : R.w = 2) : 1 < R.D
```

- `Reduced.perfect_power_restriction` · line 1164 · unverified · axioms unavailable

```lean
theorem Reduced.perfect_power_restriction {x z b c n m : ℕ} (R : Reduced x z b c)
    (ex : x = m^n) : c-b < c / Nat.gcd (n*b) c
```

- `Reduced.not_c_power` · line 1175 · unverified · axioms unavailable

```lean
theorem Reduced.not_c_power {x z b c : ℕ} (R : Reduced x z b c)
    (m : ℕ) : x^b ≠ m^c
```

- `Reduced.residues` · line 1185 · unverified · axioms unavailable

```lean
theorem Reduced.residues {x z b c : ℕ} (R : Reduced x z b c)
    (eqn : x^(b+c)+(x+z)^b = z^c) :
    R.Z ∣ x^c+1 ∧ R.X ∣ z^(c-b)-1 ∧ (x : ZMod R.D)^b = (-1 : ZMod R.D)^c
```

- `Reduced.square_separation` · line 1231 · unverified · axioms unavailable

```lean
theorem Reduced.square_separation {x z b c : ℕ} (R : Reduced x z b c)
    (hx : 3 ≤ x) (eqn : x^(b+c)+(x+z)^b = z^c) : R.g*x^2 < z^2
```

- `Reduced.one_bound` · line 1262 · unverified · axioms unavailable

```lean
theorem Reduced.one_bound {x z c : ℕ} (R : Reduced x z 1 c)
    (eqn : x^(1+c)+(x+z)^1 = z^c) : x < R.g^(c^2)
```

- `signed_power_bound` · line 1298 · unverified · axioms unavailable

```lean
theorem signed_power_bound {X z k G n : ℕ} (hn : 0 < n) (hk : k < G)
    (hz : (z : ZMod X)^n = 1)
    (h : (k : ZMod X)*z = G ∨ (k : ZMod X)*z = -(G : ZMod X)) :
    X < 2 * G^n
```

- `Reduced.one_sharp` · line 1324 · unverified · axioms unavailable

```lean
theorem Reduced.one_sharp {x z c : ℕ} (R : Reduced x z 1 c)
    (eqn : x^(1+c)+(x+z)^1 = z^c) (sep : 2*x < z) :
    R.X < 2 * R.g^(c*(c-1))
```

- `OMA.solution` · line 1374 · unverified · axioms unavailable

```lean
theorem OMA.solution : OMA.R_mo_262802_R1.H2
```

### [`separate.lean`](lean/separate.lean)

**verified.**

- `Nonprimitive262802.three_growth` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.three_growth (c : ℕ) : (c + 2) * 2 ^ c ≤ 3 ^ (c + 1)
```

- `Nonprimitive262802.odd_factor` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.odd_factor {m : ℕ} (hm : 2 < m) (h4 : ¬4 ∣ m) : ∃ p, Nat.Prime p ∧ p ≠ 2 ∧ p ∣ m
```

- `Nonprimitive262802.two_unit_exclusion` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.two_unit_exclusion {X Z c : ℕ} (hx : 1 < X) (hxz : X < Z) (hodd : Nat.Coprime 2 X) (hc : 0 < c)
  (hz : Z ≤ 2 ^ c) (eqn : 2 * X ^ (c + 1) + 1 = Z ^ c) : False
```

### [`sharp.lean`](lean/sharp.lean)

**verified.**

- `Nonprimitive262802.split_common` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.split_common {x z : ℕ} (hx : 0 < x) (hxz : x < z) (hn : ¬x.Coprime z)
  (hv : ∀ (p : ℕ), Nat.Prime p → p ∣ x → p ∣ z → padicValNat p x = padicValNat p z) :
  ∃ g X Z, 1 < g ∧ 0 < X ∧ X < Z ∧ x = g * X ∧ z = g * Z ∧ X.Coprime Z ∧ g.Coprime X ∧ g.Coprime Z
```

- `Nonprimitive262802.cancel_common` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.cancel_common {x z g X Z b c : ℕ} (hg : 1 < g) (ex : x = g * X) (ez : z = g * Z) (cg : g.Coprime Z)
  (hb : 0 < b) (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) :
  ∃ H D, g ^ c = H ^ b ∧ x + z = H * D ∧ x ^ b * X ^ c + D ^ b = Z ^ c ∧ g.Coprime D
```

- `Nonprimitive262802.reduce_bases` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.reduce_bases {g H x z X Z D b c : ℕ} (hg : 1 < g) (ex : x = g * X) (ez : z = g * Z) (hXZ : X < Z)
  (hb : 0 < b) (hbc : b < c) (eh : g ^ c = H ^ b) (ed : x + z = H * D) :
  ∃ w, 1 < w ∧ g = w ^ (b / b.gcd c) ∧ X + Z = w ^ (c / b.gcd c - b / b.gcd c) * D ∧ D < Z
```

- `Nonprimitive262802.power_gap` · line 89 · verified · axioms `propext`

```lean
Nonprimitive262802.power_gap {A B n : ℕ} (hab : A < B) (hn : 0 < n) : A ^ n + B ^ (n - 1) ≤ B ^ n
```

- `Nonprimitive262802.root_gap` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.root_gap {A Z D b c d s : ℕ} (hb : 0 < b) (hbc : b < c) (hd : 0 < d) (hD : 0 < D) (hDZ : D < Z)
  (ec : c = s * d) (eqn : A ^ d + D ^ b = Z ^ c) : c - b < s
```

- `Nonprimitive262802.exponent_gap` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.exponent_gap {x X Z D b c : ℕ} (hb : 0 < b) (hbc : b < c) (hD : 0 < D) (hDZ : D < Z)
  (eqn : x ^ b * X ^ c + D ^ b = Z ^ c) : c - b < c / b.gcd c
```

- `Nonprimitive262802.root_interval` · line 121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.root_interval {x X Z D b c : ℕ} (hb : 0 < b) (hbc : b < c) (hD : 0 < D) (hDZ : D < Z)
  (eqn : x ^ b * X ^ c + D ^ b = Z ^ c) : (Z - 1) ^ c < x ^ b * X ^ c ∧ x ^ b * X ^ c < Z ^ c
```

- `Nonprimitive262802.exponent_divisor_bound` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.exponent_divisor_bound {b c : ℕ} (hb : 0 < b) (hbc : b < c) (gap : c - b < c / b.gcd c) :
  b.gcd c ≤ b / b.gcd c
```

- `Nonprimitive262802.far_coprime` · line 146 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.far_coprime {b c : ℕ} (hb : 0 < b) (hfar : 2 * b ≤ c) (gap : c - b < c / b.gcd c) : b.Coprime c
```

- `Nonprimitive262802.base_bound` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.base_bound {x X Z D b c : ℕ} (hx : 1 < x) (hb : 0 < b) (hbc : b < c) (hD : 0 < D) (hDZ : D < Z)
  (eqn : x ^ b * X ^ c + D ^ b = Z ^ c) : Z ≤ x * X
```

- `Nonprimitive262802.Reduced.hg` · line 169 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hg {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : 1 < self.g
```

- `Nonprimitive262802.Reduced.hX` · line 170 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hX {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : 0 < self.X
```

- `Nonprimitive262802.Reduced.hXZ` · line 171 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hXZ {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : self.X < self.Z
```

- `Nonprimitive262802.Reduced.hw` · line 172 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hw {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : 1 < self.w
```

- `Nonprimitive262802.Reduced.hD` · line 173 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hD {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : 0 < self.D
```

- `Nonprimitive262802.Reduced.hDZ` · line 174 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hDZ {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : self.D < self.Z
```

- `Nonprimitive262802.Reduced.ex` · line 175 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.ex {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : x = self.g * self.X
```

- `Nonprimitive262802.Reduced.ez` · line 176 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.ez {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : z = self.g * self.Z
```

- `Nonprimitive262802.Reduced.cop` · line 177 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.cop {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : self.X.Coprime self.Z
```

- `Nonprimitive262802.Reduced.cgx` · line 178 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.cgx {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : self.g.Coprime self.X
```

- `Nonprimitive262802.Reduced.cgz` · line 179 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.cgz {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : self.g.Coprime self.Z
```

- `Nonprimitive262802.Reduced.cgd` · line 180 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.cgd {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : self.g.Coprime self.D
```

- `Nonprimitive262802.Reduced.eg` · line 181 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.eg {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) :
  self.g = self.w ^ (b / b.gcd c)
```

- `Nonprimitive262802.Reduced.sum` · line 182 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.sum {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) :
  self.X + self.Z = self.w ^ (c / b.gcd c - b / b.gcd c) * self.D
```

- `Nonprimitive262802.Reduced.eqn` · line 183 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.eqn {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) :
  x ^ b * self.X ^ c + self.D ^ b = self.Z ^ c
```

- `Nonprimitive262802.Reduced.hb` · line 184 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hb {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : 0 < b
```

- `Nonprimitive262802.Reduced.hbc` · line 185 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hbc {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : b < c
```

- `Nonprimitive262802.normalize_solution` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.normalize_solution {x z b c : ℕ} (hx : 0 < x) (hxz : x < z) (hb : 0 < b) (hbc : b < c)
  (hn : ¬x.Coprime z) (hv : ∀ (p : ℕ), Nat.Prime p → p ∣ x → p ∣ z → padicValNat p x = padicValNat p z)
  (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) : Nonempty (Nonprimitive262802.Reduced x z b c)
```

- `Nonprimitive262802.Reduced.gap` · line 203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.gap {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) : c - b < c / b.gcd c
```

- `Nonprimitive262802.Reduced.x_large` · line 207 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.x_large {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) : 1 < x
```

- `Nonprimitive262802.Reduced.z_bound` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.z_bound {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) : z ≤ x ^ 2
```

- `Nonprimitive262802.Reduced.sum_power` · line 216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.sum_power {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) :
  x + z = R.w ^ (c / b.gcd c) * R.D
```

- `Nonprimitive262802.Reduced.exponent_sizes` · line 225 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.exponent_sizes {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) :
  2 ^ (b / b.gcd c) ≤ x ∧ 2 ^ (c / b.gcd c) ≤ x + x ^ 2 ∧ b.gcd c ≤ b / b.gcd c
```

- `Nonprimitive262802.Reduced.wide_sizes` · line 236 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.wide_sizes {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) (hfar : 2 * b ≤ c) :
  R.g = R.w ^ b ∧ R.g ≤ R.X + R.Z ∧ (R.Z - 1) ^ 2 < R.g * R.X ^ 3
```

- `Nonprimitive262802.Reduced.wide_bound` · line 256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.wide_bound {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) (hfar : 2 * b ≤ c) :
  R.g < R.X ^ 3 + 2 * R.X + 2
```

- `Nonprimitive262802.Reduced.wide_nonproportional` · line 268 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.wide_nonproportional {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c)
  (hfar : 2 * b ≤ c) (h1 : b = 1 → ¬x ∣ z) : 1 < R.X
```

- `Nonprimitive262802.quadratic_truncation` · line 296 · verified · axioms `propext`

```lean
Nonprimitive262802.quadratic_truncation.{u_1} {A : Type u_1} [CommRing A] {t : A} (ht : t ^ 3 = 0) (b : ℕ) :
  (1 + t) ^ b = 1 + ↑b * t + ↑(b.choose 2) * t ^ 2
```

- `Nonprimitive262802.triangle_square` · line 305 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.triangle_square (b : ℕ) : b.choose 2 + (b + 1).choose 2 = b ^ 2
```

- `Nonprimitive262802.consecutive_identity` · line 313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.consecutive_identity.{u_1} {A : Type u_1} [CommRing A] {x z : A} {b : ℕ} (hb : 0 < b) (hu : IsUnit z)
  (hx : x ^ 3 = 0) (eqn : x ^ (b + (b + 1)) + (x + z) ^ b = z ^ (b + 1)) : z + ↑((b + 1).choose 2) * x ^ 2 = 1 + ↑b * x
```

- `Nonprimitive262802.consecutive_mod` · line 340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.consecutive_mod {x z X b : ℕ} (hb : 0 < b) (div : X ∣ x) (cop : z.Coprime X)
  (eqn : x ^ (b + (b + 1)) + (x + z) ^ b = z ^ (b + 1)) : z + (b + 1).choose 2 * x ^ 2 ≡ 1 + b * x [MOD X ^ 3]
```

- `Nonprimitive262802.consecutive_size` · line 352 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.consecutive_size {x z X g b : ℕ} (hx : 1 < x) (hxz : x < z) (hz : z ≤ x ^ 2) (ex : x = g * X)
  (hm : z + (b + 1).choose 2 * x ^ 2 ≡ 1 + b * x [MOD X ^ 3]) : X < ((b + 1).choose 2 + 1) * g ^ 2
```

- `Nonprimitive262802.Reduced.consecutive_bound` · line 370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.consecutive_bound {x z b : ℕ} (R : Nonprimitive262802.Reduced x z b (b + 1))
  (eqn : x ^ (b + (b + 1)) + (x + z) ^ b = z ^ (b + 1)) : R.X < ((b + 1).choose 2 + 1) * R.g ^ 2
```

- `Nonprimitive262802.cube_sum_divisor` · line 380 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.cube_sum_divisor {w X Z D : ℕ} (sum : X + Z = w * D) (eqn : w ^ 4 * X ^ 5 + D ^ 2 = Z ^ 3) :
  w ∣ D ^ 2 + X ^ 3
```

- `Nonprimitive262802.small_cube_exclusion` · line 390 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.small_cube_exclusion {w Z D : ℕ} (hw : 1 < w) (hd : 0 < D) (sum : 1 + Z = w * D)
  (eqn : w ^ 4 + D ^ 2 = Z ^ 3) (est : (Z - 1) ^ 3 < w ^ 4) : False
```

- `Nonprimitive262802.Reduced.two_three` · line 414 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.two_three {x z : ℕ} (R : Nonprimitive262802.Reduced x z 2 3) : 1 < R.X
```

- `Nonprimitive262802.Reduced.not_proportional_two` · line 431 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.not_proportional_two {x z c : ℕ} (R : Nonprimitive262802.Reduced x z 2 c) : 1 < R.X
```

- `Nonprimitive262802.aux_polynomial` · line 439 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.aux_polynomial {t P Q R : ℚ} (ht : 0 < t) (hts : t ≤ 1 / 16) (hp : P = 6 + 4 * t + t ^ 2)
  (hq : Q = 108 + 136 * t + 66 * t ^ 2 + 12 * t ^ 3 + t ^ 4) (hr : R = 72 * P + t * Q) :
  6 ≤ P ∧ P ≤ 7 ∧ 0 < Q ∧ Q ≤ 128 ∧ 0 < R ∧ R ≤ 512 ∧ P ^ 3 = 216 + t * R
```

- `Nonprimitive262802.aux_identity` · line 462 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.aux_identity {t u x v L M F P Q R : ℚ} (hu : u ^ 3 = x * (1 - v)) (hut : u ^ 2 * t = 1 - v)
  (hl : L = M + F * v) (hm : M = u * P) (hp : P ^ 3 = 216 + t * R) (hr : R = 72 * P + t * Q) :
  L ^ 3 - 72 * L - 216 * x = u * t * Q + v * (F * (L ^ 2 + L * M + M ^ 2 - 72) - u * R - 216 * x)
```

- `Nonprimitive262802.aux_estimate` · line 472 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.aux_estimate {t u x v L F : ℚ} (ht : 0 < t) (hts : t ≤ 1 / 16) (hu1 : 1 ≤ u) (hux : u ≤ x / 16)
  (hut1 : u * t ≤ 1 / 4) (hv : 0 < v) (hf : 8 * x ≤ F) (hfv : F * v * u ^ 2 ≤ 9 / 64) (hu : u ^ 3 = x * (1 - v))
  (hut : u ^ 2 * t = 1 - v) (hl : L = u * (6 + 4 * t + t ^ 2) + F * v) :
  0 < L ^ 3 - 72 * L - 216 * x ∧ L ^ 3 - 72 * L - 216 * x < 64
```

- `Nonprimitive262802.rational_estimate` · line 523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.rational_estimate {x z : ℚ} (hx : 64 ≤ x) (hz0 : 0 < z) (hz : z ≤ x ^ 2)
  (eqn : x ^ 10 + (x + z) ^ 4 = z ^ 6) :
  have L := 2 * (z ^ 3 - x ^ 5) - z - 4 * x;
  0 < L ^ 3 - 72 * L - 216 * x ∧ L ^ 3 - 72 * L - 216 * x < 64
```

- `Nonprimitive262802.large_multiple` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.large_multiple {w : ℕ} {E J D : ℤ} (hw : 1 < w) (he : 0 < E)
  (eqn : E = ↑w ^ 6 * J + 72 * ↑w ^ 3 * D) : 64 ≤ E
```

- `Nonprimitive262802.large_four_six` · line 595 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.large_four_six {w x z X Z D : ℕ} (hw : 1 < w) (hx : 64 ≤ x) (hz0 : 0 < z) (hz : z ≤ x ^ 2)
  (ex : x = w ^ 2 * X) (ez : z = w ^ 2 * Z) (ed : x + z = w ^ 3 * D) (eqn : x ^ 10 + (x + z) ^ 4 = z ^ 6) : False
```

- `Nonprimitive262802.small_four_six` · line 619 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.small_four_six {x z : ℕ} (h4 : 4 ≤ x) (hx : x < 64) (hz : z ≤ x ^ 2)
  (eqn : x ^ 10 + (x + z) ^ 4 = z ^ 6) : False
```

- `Nonprimitive262802.Reduced.no_four_six` · line 638 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.no_four_six {x z : ℕ} (R : Nonprimitive262802.Reduced x z 4 6)
  (eqn : x ^ 10 + (x + z) ^ 4 = z ^ 6) : False
```

- `Nonprimitive262802.Reduced.four_coprime` · line 652 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.four_coprime {x z c : ℕ} (R : Nonprimitive262802.Reduced x z 4 c)
  (eqn : x ^ (4 + c) + (x + z) ^ 4 = z ^ c) : Nat.Coprime 4 c
```

- `Nonprimitive262802.unit_gap_coprime` · line 662 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.unit_gap_coprime {x X Z b c : ℕ} (hb : 0 < b) (hc : 0 < c) (hz : 1 < Z)
  (eqn : x ^ b * X ^ c + 1 = Z ^ c) : b.Coprime c
```

- `Nonprimitive262802.difference_divisor` · line 685 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.difference_divisor {w Z t a c : ℕ} (hz : 1 < Z) (ht : 2 ≤ t) (es : Z + 1 = w ^ t)
  (eqn : w ^ a + 1 = Z ^ c) : Z ≤ 3
```

- `Nonprimitive262802.unit_proportional` · line 708 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.unit_proportional {w Z b c : ℕ} (hw : 1 < w) (hz : 1 < Z) (hb : 2 ≤ b) (hc : b < c)
  (cop : b.Coprime c) (es : Z + 1 = w ^ (c - b)) (eqn : w ^ (b * b) + 1 = Z ^ c) : False
```

- `Nonprimitive262802.Reduced.proportional_bound` · line 749 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.proportional_bound {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c)
  (h1 : b = 1 → ¬x ∣ z) (one : R.X = 1) : 2 ≤ R.D ∧ c * (c - b) < b ^ 2
```

- `Nonprimitive262802.exp_dominates` · line 795 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.exp_dominates {n : ℕ} (h : 5 ≤ n) : n ^ 2 + n < 2 ^ n
```

- `Nonprimitive262802.scaled_bound` · line 802 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.scaled_bound {d r s : ℕ} (hd : 2 ≤ d) (hrs : r < s) (gap : d * s - d * r < s) : d * s ≤ r ^ 2 + r
```

- `Nonprimitive262802.scaled_cases` · line 825 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.scaled_cases {d r s x : ℕ} (hd : 2 ≤ d) (hrs : r < s) (gap : d * s - d * r < s) (h3 : ¬3 ∣ d)
  (h4 : ¬4 ∣ d) (low : 2 ^ r ≤ x) (hi : x ≤ d * s) : d = 2 ∧ (r = 2 ∧ s = 3 ∨ r = 3 ∧ (s = 4 ∨ s = 5))
```

- `Nonprimitive262802.tiny_proportional` · line 849 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.tiny_proportional {g X x : ℕ} (hg : 1 < g) (hx : 0 < X) (ex : x = g * X) (cop : g.Coprime X)
  (h : x ≤ 4) : X = 1
```

- `Nonprimitive262802.Reduced.small_coprime_impossible` · line 858 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.small_coprime_impossible {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c)
  (cop : b.Coprime c) (h1 : b = 1 → ¬x ∣ z) (h : x ≤ 4) : False
```

- `Nonprimitive262802.Reduced.c_lt_x` · line 875 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.c_lt_x {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) (h1 : b = 1 → ¬x ∣ z)
  (h3 : ¬3 ∣ b.gcd c) (h4 : ¬4 ∣ b.gcd c) (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) : c < x
```

- `Nonprimitive262802.three_growth` · line 932 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.three_growth (c : ℕ) : (c + 2) * 2 ^ c ≤ 3 ^ (c + 1)
```

- `Nonprimitive262802.odd_factor` · line 939 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.odd_factor {m : ℕ} (hm : 2 < m) (h4 : ¬4 ∣ m) : ∃ p, Nat.Prime p ∧ p ≠ 2 ∧ p ∣ m
```

- `Nonprimitive262802.odd_power_obstruction` · line 949 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.odd_power_obstruction {Z c p : ℕ} (hz1 : 1 < Z) (hc : 0 < c) (hz : Z ≤ 2 ^ c) (hp : Nat.Prime p)
  (hne : p ≠ 2) (hpz : p ∣ Z - 1) (pp : p ^ (c + 1) ∣ Z ^ c - 1) : False
```

- `Nonprimitive262802.two_unit_exclusion` · line 972 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.two_unit_exclusion {X Z c : ℕ} (hx : 1 < X) (hxz : X < Z) (hodd : Nat.Coprime 2 X) (hc : 0 < c)
  (hz : Z ≤ 2 ^ c) (eqn : 2 * X ^ (c + 1) + 1 = Z ^ c) : False
```

- `Nonprimitive262802.Reduced.ratio_estimate` · line 1000 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.ratio_estimate {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c)
  (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) (le : z ≤ 2 * x) : x ^ (b / b.gcd c) < 2 ^ (c / b.gcd c)
```

- `Nonprimitive262802.Reduced.one_separation` · line 1015 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.one_separation {x z c : ℕ} (R : Nonprimitive262802.Reduced x z 1 c) (h1 : ¬x ∣ z)
  (hxc : x < 2 ^ c) (le : z ≤ 2 * x) : False
```

- `Nonprimitive262802.Reduced.separation` · line 1061 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.separation {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) (h1 : b = 1 → ¬x ∣ z)
  (hcx : c < x) (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) : 2 * x < z
```

- `Nonprimitive262802.Reduced.double_ratio` · line 1085 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.double_ratio {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) (h : 2 * x < z) :
  2 * R.X < R.Z ∧ 2 ^ c < x ^ b
```

- `Nonprimitive262802.Reduced.not_power_two_sum` · line 1096 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.not_power_two_sum {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c)
  (h1 : b = 1 → ¬x ∣ z) (sep : 2 * x < z) (hw : R.w = 2) : 1 < R.D
```

- `Nonprimitive262802.Reduced.perfect_power_restriction` · line 1149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.perfect_power_restriction {x z b c n m : ℕ} (R : Nonprimitive262802.Reduced x z b c)
  (ex : x = m ^ n) : c - b < c / (n * b).gcd c
```

- `Nonprimitive262802.Reduced.not_c_power` · line 1160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.not_c_power {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) (m : ℕ) : x ^ b ≠ m ^ c
```

- `Nonprimitive262802.Reduced.residues` · line 1170 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.residues {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c)
  (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) : R.Z ∣ x ^ c + 1 ∧ R.X ∣ z ^ (c - b) - 1 ∧ ↑x ^ b = (-1) ^ c
```

- `Nonprimitive262802.Reduced.square_separation` · line 1215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.square_separation {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) (hx : 3 ≤ x)
  (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) : R.g * x ^ 2 < z ^ 2
```

- `Nonprimitive262802.Reduced.one_bound` · line 1246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.one_bound {x z c : ℕ} (R : Nonprimitive262802.Reduced x z 1 c)
  (eqn : x ^ (1 + c) + (x + z) ^ 1 = z ^ c) : x < R.g ^ c ^ 2
```

- `Nonprimitive262802.signed_power_bound` · line 1282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.signed_power_bound {X z k G n : ℕ} (hn : 0 < n) (hk : k < G) (hz : ↑z ^ n = 1)
  (h : ↑k * ↑z = ↑G ∨ ↑k * ↑z = -↑G) : X < 2 * G ^ n
```

- `Nonprimitive262802.Reduced.one_sharp` · line 1308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.one_sharp {x z c : ℕ} (R : Nonprimitive262802.Reduced x z 1 c)
  (eqn : x ^ (1 + c) + (x + z) ^ 1 = z ^ c) (sep : 2 * x < z) : R.X < 2 * R.g ^ (c * (c - 1))
```

### [`units.lean`](lean/unverified/units.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.ModEq.dvd_of_le`

No named theorems or lemmas found.

### [`updated.lean`](lean/updated.lean)

**verified.**

- `Nonprimitive262802.split_common` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.split_common {x z : ℕ} (hx : 0 < x) (hxz : x < z) (hn : ¬x.Coprime z)
  (hv : ∀ (p : ℕ), Nat.Prime p → p ∣ x → p ∣ z → padicValNat p x = padicValNat p z) :
  ∃ g X Z, 1 < g ∧ 0 < X ∧ X < Z ∧ x = g * X ∧ z = g * Z ∧ X.Coprime Z ∧ g.Coprime X ∧ g.Coprime Z
```

- `Nonprimitive262802.cancel_common` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.cancel_common {x z g X Z b c : ℕ} (hg : 1 < g) (ex : x = g * X) (ez : z = g * Z) (cg : g.Coprime Z)
  (hb : 0 < b) (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) :
  ∃ H D, g ^ c = H ^ b ∧ x + z = H * D ∧ x ^ b * X ^ c + D ^ b = Z ^ c ∧ g.Coprime D
```

- `Nonprimitive262802.reduce_bases` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.reduce_bases {g H x z X Z D b c : ℕ} (hg : 1 < g) (ex : x = g * X) (ez : z = g * Z) (hXZ : X < Z)
  (hb : 0 < b) (hbc : b < c) (eh : g ^ c = H ^ b) (ed : x + z = H * D) :
  ∃ w, 1 < w ∧ g = w ^ (b / b.gcd c) ∧ X + Z = w ^ (c / b.gcd c - b / b.gcd c) * D ∧ D < Z
```

- `Nonprimitive262802.power_gap` · line 89 · verified · axioms `propext`

```lean
Nonprimitive262802.power_gap {A B n : ℕ} (hab : A < B) (hn : 0 < n) : A ^ n + B ^ (n - 1) ≤ B ^ n
```

- `Nonprimitive262802.root_gap` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.root_gap {A Z D b c d s : ℕ} (hb : 0 < b) (hbc : b < c) (hd : 0 < d) (hD : 0 < D) (hDZ : D < Z)
  (ec : c = s * d) (eqn : A ^ d + D ^ b = Z ^ c) : c - b < s
```

- `Nonprimitive262802.exponent_gap` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.exponent_gap {x X Z D b c : ℕ} (hb : 0 < b) (hbc : b < c) (hD : 0 < D) (hDZ : D < Z)
  (eqn : x ^ b * X ^ c + D ^ b = Z ^ c) : c - b < c / b.gcd c
```

- `Nonprimitive262802.root_interval` · line 121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.root_interval {x X Z D b c : ℕ} (hb : 0 < b) (hbc : b < c) (hD : 0 < D) (hDZ : D < Z)
  (eqn : x ^ b * X ^ c + D ^ b = Z ^ c) : (Z - 1) ^ c < x ^ b * X ^ c ∧ x ^ b * X ^ c < Z ^ c
```

- `Nonprimitive262802.exponent_divisor_bound` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.exponent_divisor_bound {b c : ℕ} (hb : 0 < b) (hbc : b < c) (gap : c - b < c / b.gcd c) :
  b.gcd c ≤ b / b.gcd c
```

- `Nonprimitive262802.far_coprime` · line 146 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.far_coprime {b c : ℕ} (hb : 0 < b) (hfar : 2 * b ≤ c) (gap : c - b < c / b.gcd c) : b.Coprime c
```

- `Nonprimitive262802.base_bound` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.base_bound {x X Z D b c : ℕ} (hx : 1 < x) (hb : 0 < b) (hbc : b < c) (hD : 0 < D) (hDZ : D < Z)
  (eqn : x ^ b * X ^ c + D ^ b = Z ^ c) : Z ≤ x * X
```

- `Nonprimitive262802.Reduced.hg` · line 169 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hg {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : 1 < self.g
```

- `Nonprimitive262802.Reduced.hX` · line 170 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hX {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : 0 < self.X
```

- `Nonprimitive262802.Reduced.hXZ` · line 171 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hXZ {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : self.X < self.Z
```

- `Nonprimitive262802.Reduced.hw` · line 172 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hw {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : 1 < self.w
```

- `Nonprimitive262802.Reduced.hD` · line 173 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hD {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : 0 < self.D
```

- `Nonprimitive262802.Reduced.hDZ` · line 174 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hDZ {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : self.D < self.Z
```

- `Nonprimitive262802.Reduced.ex` · line 175 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.ex {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : x = self.g * self.X
```

- `Nonprimitive262802.Reduced.ez` · line 176 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.ez {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : z = self.g * self.Z
```

- `Nonprimitive262802.Reduced.cop` · line 177 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.cop {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : self.X.Coprime self.Z
```

- `Nonprimitive262802.Reduced.cgx` · line 178 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.cgx {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : self.g.Coprime self.X
```

- `Nonprimitive262802.Reduced.cgz` · line 179 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.cgz {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : self.g.Coprime self.Z
```

- `Nonprimitive262802.Reduced.cgd` · line 180 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.cgd {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : self.g.Coprime self.D
```

- `Nonprimitive262802.Reduced.eg` · line 181 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.eg {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) :
  self.g = self.w ^ (b / b.gcd c)
```

- `Nonprimitive262802.Reduced.sum` · line 182 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.sum {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) :
  self.X + self.Z = self.w ^ (c / b.gcd c - b / b.gcd c) * self.D
```

- `Nonprimitive262802.Reduced.eqn` · line 183 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.eqn {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) :
  x ^ b * self.X ^ c + self.D ^ b = self.Z ^ c
```

- `Nonprimitive262802.Reduced.hb` · line 184 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hb {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : 0 < b
```

- `Nonprimitive262802.Reduced.hbc` · line 185 · verified · axioms `propext`

```lean
Nonprimitive262802.Reduced.hbc {x z b c : ℕ} (self : Nonprimitive262802.Reduced x z b c) : b < c
```

- `Nonprimitive262802.normalize_solution` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.normalize_solution {x z b c : ℕ} (hx : 0 < x) (hxz : x < z) (hb : 0 < b) (hbc : b < c)
  (hn : ¬x.Coprime z) (hv : ∀ (p : ℕ), Nat.Prime p → p ∣ x → p ∣ z → padicValNat p x = padicValNat p z)
  (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) : Nonempty (Nonprimitive262802.Reduced x z b c)
```

- `Nonprimitive262802.Reduced.gap` · line 203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.gap {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) : c - b < c / b.gcd c
```

- `Nonprimitive262802.Reduced.x_large` · line 207 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.x_large {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) : 1 < x
```

- `Nonprimitive262802.Reduced.z_bound` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.z_bound {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) : z ≤ x ^ 2
```

- `Nonprimitive262802.Reduced.sum_power` · line 216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.sum_power {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) :
  x + z = R.w ^ (c / b.gcd c) * R.D
```

- `Nonprimitive262802.Reduced.exponent_sizes` · line 225 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.exponent_sizes {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) :
  2 ^ (b / b.gcd c) ≤ x ∧ 2 ^ (c / b.gcd c) ≤ x + x ^ 2 ∧ b.gcd c ≤ b / b.gcd c
```

- `Nonprimitive262802.Reduced.wide_sizes` · line 236 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.wide_sizes {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) (hfar : 2 * b ≤ c) :
  R.g = R.w ^ b ∧ R.g ≤ R.X + R.Z ∧ (R.Z - 1) ^ 2 < R.g * R.X ^ 3
```

- `Nonprimitive262802.Reduced.wide_bound` · line 256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.wide_bound {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) (hfar : 2 * b ≤ c) :
  R.g < R.X ^ 3 + 2 * R.X + 2
```

- `Nonprimitive262802.Reduced.wide_nonproportional` · line 268 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.wide_nonproportional {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c)
  (hfar : 2 * b ≤ c) (h1 : b = 1 → ¬x ∣ z) : 1 < R.X
```

- `Nonprimitive262802.quadratic_truncation` · line 296 · verified · axioms `propext`

```lean
Nonprimitive262802.quadratic_truncation.{u_1} {A : Type u_1} [CommRing A] {t : A} (ht : t ^ 3 = 0) (b : ℕ) :
  (1 + t) ^ b = 1 + ↑b * t + ↑(b.choose 2) * t ^ 2
```

- `Nonprimitive262802.triangle_square` · line 305 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.triangle_square (b : ℕ) : b.choose 2 + (b + 1).choose 2 = b ^ 2
```

- `Nonprimitive262802.consecutive_identity` · line 313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.consecutive_identity.{u_1} {A : Type u_1} [CommRing A] {x z : A} {b : ℕ} (hb : 0 < b) (hu : IsUnit z)
  (hx : x ^ 3 = 0) (eqn : x ^ (b + (b + 1)) + (x + z) ^ b = z ^ (b + 1)) : z + ↑((b + 1).choose 2) * x ^ 2 = 1 + ↑b * x
```

- `Nonprimitive262802.consecutive_mod` · line 340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.consecutive_mod {x z X b : ℕ} (hb : 0 < b) (div : X ∣ x) (cop : z.Coprime X)
  (eqn : x ^ (b + (b + 1)) + (x + z) ^ b = z ^ (b + 1)) : z + (b + 1).choose 2 * x ^ 2 ≡ 1 + b * x [MOD X ^ 3]
```

- `Nonprimitive262802.consecutive_size` · line 352 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.consecutive_size {x z X g b : ℕ} (hx : 1 < x) (hxz : x < z) (hz : z ≤ x ^ 2) (ex : x = g * X)
  (hm : z + (b + 1).choose 2 * x ^ 2 ≡ 1 + b * x [MOD X ^ 3]) : X < ((b + 1).choose 2 + 1) * g ^ 2
```

- `Nonprimitive262802.Reduced.consecutive_bound` · line 370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.consecutive_bound {x z b : ℕ} (R : Nonprimitive262802.Reduced x z b (b + 1))
  (eqn : x ^ (b + (b + 1)) + (x + z) ^ b = z ^ (b + 1)) : R.X < ((b + 1).choose 2 + 1) * R.g ^ 2
```

- `Nonprimitive262802.cube_sum_divisor` · line 380 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.cube_sum_divisor {w X Z D : ℕ} (sum : X + Z = w * D) (eqn : w ^ 4 * X ^ 5 + D ^ 2 = Z ^ 3) :
  w ∣ D ^ 2 + X ^ 3
```

- `Nonprimitive262802.small_cube_exclusion` · line 390 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.small_cube_exclusion {w Z D : ℕ} (hw : 1 < w) (hd : 0 < D) (sum : 1 + Z = w * D)
  (eqn : w ^ 4 + D ^ 2 = Z ^ 3) (est : (Z - 1) ^ 3 < w ^ 4) : False
```

- `Nonprimitive262802.Reduced.two_three` · line 414 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.two_three {x z : ℕ} (R : Nonprimitive262802.Reduced x z 2 3) : 1 < R.X
```

- `Nonprimitive262802.Reduced.not_proportional_two` · line 431 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.not_proportional_two {x z c : ℕ} (R : Nonprimitive262802.Reduced x z 2 c) : 1 < R.X
```

- `Nonprimitive262802.aux_polynomial` · line 439 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.aux_polynomial {t P Q R : ℚ} (ht : 0 < t) (hts : t ≤ 1 / 16) (hp : P = 6 + 4 * t + t ^ 2)
  (hq : Q = 108 + 136 * t + 66 * t ^ 2 + 12 * t ^ 3 + t ^ 4) (hr : R = 72 * P + t * Q) :
  6 ≤ P ∧ P ≤ 7 ∧ 0 < Q ∧ Q ≤ 128 ∧ 0 < R ∧ R ≤ 512 ∧ P ^ 3 = 216 + t * R
```

- `Nonprimitive262802.aux_identity` · line 462 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.aux_identity {t u x v L M F P Q R : ℚ} (hu : u ^ 3 = x * (1 - v)) (hut : u ^ 2 * t = 1 - v)
  (hl : L = M + F * v) (hm : M = u * P) (hp : P ^ 3 = 216 + t * R) (hr : R = 72 * P + t * Q) :
  L ^ 3 - 72 * L - 216 * x = u * t * Q + v * (F * (L ^ 2 + L * M + M ^ 2 - 72) - u * R - 216 * x)
```

- `Nonprimitive262802.aux_estimate` · line 472 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.aux_estimate {t u x v L F : ℚ} (ht : 0 < t) (hts : t ≤ 1 / 16) (hu1 : 1 ≤ u) (hux : u ≤ x / 16)
  (hut1 : u * t ≤ 1 / 4) (hv : 0 < v) (hf : 8 * x ≤ F) (hfv : F * v * u ^ 2 ≤ 9 / 64) (hu : u ^ 3 = x * (1 - v))
  (hut : u ^ 2 * t = 1 - v) (hl : L = u * (6 + 4 * t + t ^ 2) + F * v) :
  0 < L ^ 3 - 72 * L - 216 * x ∧ L ^ 3 - 72 * L - 216 * x < 64
```

- `Nonprimitive262802.rational_estimate` · line 523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.rational_estimate {x z : ℚ} (hx : 64 ≤ x) (hz0 : 0 < z) (hz : z ≤ x ^ 2)
  (eqn : x ^ 10 + (x + z) ^ 4 = z ^ 6) :
  have L := 2 * (z ^ 3 - x ^ 5) - z - 4 * x;
  0 < L ^ 3 - 72 * L - 216 * x ∧ L ^ 3 - 72 * L - 216 * x < 64
```

- `Nonprimitive262802.large_multiple` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.large_multiple {w : ℕ} {E J D : ℤ} (hw : 1 < w) (he : 0 < E)
  (eqn : E = ↑w ^ 6 * J + 72 * ↑w ^ 3 * D) : 64 ≤ E
```

- `Nonprimitive262802.large_four_six` · line 595 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.large_four_six {w x z X Z D : ℕ} (hw : 1 < w) (hx : 64 ≤ x) (hz0 : 0 < z) (hz : z ≤ x ^ 2)
  (ex : x = w ^ 2 * X) (ez : z = w ^ 2 * Z) (ed : x + z = w ^ 3 * D) (eqn : x ^ 10 + (x + z) ^ 4 = z ^ 6) : False
```

- `Nonprimitive262802.small_four_six` · line 619 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.small_four_six {x z : ℕ} (h4 : 4 ≤ x) (hx : x < 64) (hz : z ≤ x ^ 2)
  (eqn : x ^ 10 + (x + z) ^ 4 = z ^ 6) : False
```

- `Nonprimitive262802.Reduced.no_four_six` · line 638 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.no_four_six {x z : ℕ} (R : Nonprimitive262802.Reduced x z 4 6)
  (eqn : x ^ 10 + (x + z) ^ 4 = z ^ 6) : False
```

- `Nonprimitive262802.Reduced.four_coprime` · line 652 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.four_coprime {x z c : ℕ} (R : Nonprimitive262802.Reduced x z 4 c)
  (eqn : x ^ (4 + c) + (x + z) ^ 4 = z ^ c) : Nat.Coprime 4 c
```

- `Nonprimitive262802.unit_gap_coprime` · line 662 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.unit_gap_coprime {x X Z b c : ℕ} (hb : 0 < b) (hc : 0 < c) (hz : 1 < Z)
  (eqn : x ^ b * X ^ c + 1 = Z ^ c) : b.Coprime c
```

- `Nonprimitive262802.difference_divisor` · line 685 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.difference_divisor {w Z t a c : ℕ} (hz : 1 < Z) (ht : 2 ≤ t) (es : Z + 1 = w ^ t)
  (eqn : w ^ a + 1 = Z ^ c) : Z ≤ 3
```

- `Nonprimitive262802.unit_proportional` · line 708 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.unit_proportional {w Z b c : ℕ} (hw : 1 < w) (hz : 1 < Z) (hb : 2 ≤ b) (hc : b < c)
  (cop : b.Coprime c) (es : Z + 1 = w ^ (c - b)) (eqn : w ^ (b * b) + 1 = Z ^ c) : False
```

- `Nonprimitive262802.Reduced.proportional_bound` · line 749 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.proportional_bound {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c)
  (h1 : b = 1 → ¬x ∣ z) (one : R.X = 1) : 2 ≤ R.D ∧ c * (c - b) < b ^ 2
```

- `Nonprimitive262802.exp_dominates` · line 795 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.exp_dominates {n : ℕ} (h : 5 ≤ n) : n ^ 2 + n < 2 ^ n
```

- `Nonprimitive262802.scaled_bound` · line 802 · verified · axioms `Quot.sound`, `propext`

```lean
Nonprimitive262802.scaled_bound {d r s : ℕ} (hd : 2 ≤ d) (hrs : r < s) (gap : d * s - d * r < s) : d * s ≤ r ^ 2 + r
```

- `Nonprimitive262802.scaled_cases` · line 825 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.scaled_cases {d r s x : ℕ} (hd : 2 ≤ d) (hrs : r < s) (gap : d * s - d * r < s) (h3 : ¬3 ∣ d)
  (h4 : ¬4 ∣ d) (low : 2 ^ r ≤ x) (hi : x ≤ d * s) : d = 2 ∧ (r = 2 ∧ s = 3 ∨ r = 3 ∧ (s = 4 ∨ s = 5))
```

- `Nonprimitive262802.tiny_proportional` · line 849 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.tiny_proportional {g X x : ℕ} (hg : 1 < g) (hx : 0 < X) (ex : x = g * X) (cop : g.Coprime X)
  (h : x ≤ 4) : X = 1
```

- `Nonprimitive262802.Reduced.small_coprime_impossible` · line 858 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.small_coprime_impossible {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c)
  (cop : b.Coprime c) (h1 : b = 1 → ¬x ∣ z) (h : x ≤ 4) : False
```

- `Nonprimitive262802.Reduced.c_lt_x` · line 875 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.c_lt_x {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) (h1 : b = 1 → ¬x ∣ z)
  (h3 : ¬3 ∣ b.gcd c) (h4 : ¬4 ∣ b.gcd c) (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) : c < x
```

- `Nonprimitive262802.three_growth` · line 932 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.three_growth (c : ℕ) : (c + 2) * 2 ^ c ≤ 3 ^ (c + 1)
```

- `Nonprimitive262802.odd_factor` · line 939 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.odd_factor {m : ℕ} (hm : 2 < m) (h4 : ¬4 ∣ m) : ∃ p, Nat.Prime p ∧ p ≠ 2 ∧ p ∣ m
```

- `Nonprimitive262802.odd_power_obstruction` · line 949 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.odd_power_obstruction {Z c p : ℕ} (hz1 : 1 < Z) (hc : 0 < c) (hz : Z ≤ 2 ^ c) (hp : Nat.Prime p)
  (hne : p ≠ 2) (hpz : p ∣ Z - 1) (pp : p ^ (c + 1) ∣ Z ^ c - 1) : False
```

- `Nonprimitive262802.two_unit_exclusion` · line 972 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.two_unit_exclusion {X Z c : ℕ} (hx : 1 < X) (hxz : X < Z) (hodd : Nat.Coprime 2 X) (hc : 0 < c)
  (hz : Z ≤ 2 ^ c) (eqn : 2 * X ^ (c + 1) + 1 = Z ^ c) : False
```

- `Nonprimitive262802.Reduced.ratio_estimate` · line 1000 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.ratio_estimate {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c)
  (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) (le : z ≤ 2 * x) : x ^ (b / b.gcd c) < 2 ^ (c / b.gcd c)
```

- `Nonprimitive262802.Reduced.one_separation` · line 1015 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.one_separation {x z c : ℕ} (R : Nonprimitive262802.Reduced x z 1 c) (h1 : ¬x ∣ z)
  (hxc : x < 2 ^ c) (le : z ≤ 2 * x) : False
```

- `Nonprimitive262802.Reduced.separation` · line 1061 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.separation {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) (h1 : b = 1 → ¬x ∣ z)
  (hcx : c < x) (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) : 2 * x < z
```

- `Nonprimitive262802.Reduced.double_ratio` · line 1085 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.double_ratio {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) (h : 2 * x < z) :
  2 * R.X < R.Z ∧ 2 ^ c < x ^ b
```

- `Nonprimitive262802.Reduced.not_power_two_sum` · line 1096 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.not_power_two_sum {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c)
  (h1 : b = 1 → ¬x ∣ z) (sep : 2 * x < z) (hw : R.w = 2) : 1 < R.D
```

- `Nonprimitive262802.Reduced.perfect_power_restriction` · line 1149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.perfect_power_restriction {x z b c n m : ℕ} (R : Nonprimitive262802.Reduced x z b c)
  (ex : x = m ^ n) : c - b < c / (n * b).gcd c
```

- `Nonprimitive262802.Reduced.not_c_power` · line 1160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.not_c_power {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) (m : ℕ) : x ^ b ≠ m ^ c
```

- `Nonprimitive262802.Reduced.residues` · line 1170 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.residues {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c)
  (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) : R.Z ∣ x ^ c + 1 ∧ R.X ∣ z ^ (c - b) - 1 ∧ ↑x ^ b = (-1) ^ c
```

- `Nonprimitive262802.Reduced.square_separation` · line 1215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.square_separation {x z b c : ℕ} (R : Nonprimitive262802.Reduced x z b c) (hx : 3 ≤ x)
  (eqn : x ^ (b + c) + (x + z) ^ b = z ^ c) : R.g * x ^ 2 < z ^ 2
```

- `Nonprimitive262802.Reduced.one_bound` · line 1246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Nonprimitive262802.Reduced.one_bound {x z c : ℕ} (R : Nonprimitive262802.Reduced x z 1 c)
  (eqn : x ^ (1 + c) + (x + z) ^ 1 = z ^ c) : x < R.g ^ c ^ 2
```
