# oeis-a401895

A401895: Number of distinct decimal digits in the product of n and its digit reversal.

[Left to Solve](https://lefttosolve.com/p/oeis-a401895) · [OEIS A401895](https://oeis.org/A401895)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T13:09:46Z
- Time spent · 106 min
- Outcome · capacity → released

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** Unrecorded.

**Dead-end summary.**

No surviving summary.

**Logged details.**

- 2026-12-09T13:09:51Z · released · 106m

**Lean files.** [`Bulk.lean`](lean/unverified/Bulk.lean), [`Cert48.lean`](lean/unverified/Cert48.lean), [`Combined.lean`](lean/unverified/Combined.lean), [`Cubic.lean`](lean/unverified/Cubic.lean), [`Cut.lean`](lean/unverified/Cut.lean), [`CutReflect.lean`](lean/unverified/CutReflect.lean), [`Cyclic.lean`](lean/unverified/Cyclic.lean), [`Dense.lean`](lean/unverified/Dense.lean), [`ExactLocal.lean`](lean/unverified/ExactLocal.lean), [`Fallback.lean`](lean/unverified/Fallback.lean), [`Farey180.lean`](lean/unverified/Farey180.lean), [`FastRatio.lean`](lean/unverified/FastRatio.lean), [`FullOrder.lean`](lean/unverified/FullOrder.lean), [`Lift.lean`](lean/unverified/Lift.lean), [`Local.lean`](lean/unverified/Local.lean), [`Look.lean`](lean/unverified/Look.lean), [`Order.lean`](lean/unverified/Order.lean), [`Plus.lean`](lean/unverified/Plus.lean), [`Probe.lean`](lean/unverified/Probe.lean), [`Ratio.lean`](lean/unverified/Ratio.lean), [`RatioCert.lean`](lean/unverified/RatioCert.lean), [`Reflect.lean`](lean/unverified/Reflect.lean), [`Reflect120.lean`](lean/unverified/Reflect120.lean), [`Third.lean`](lean/unverified/Third.lean), [`Trial.lean`](lean/unverified/Trial.lean), [`front.lean`](lean/unverified/front.lean), [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Bulk.lean`](lean/unverified/Bulk.lean)

**unverified (not standalone, imports `Cut.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Cut'

- `frontier_shift` · line 71 · unverified · axioms unavailable

```lean
theorem frontier_shift (n j : ℕ) : extendAt n (j+1) (frontier j) = frontier (j+n)
```

### [`Cert48.lean`](lean/unverified/Cert48.lean)

**unverified (not standalone, imports `front.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'front'

- `finite_purity48` · line 6 · unverified · axioms unavailable

```lean
theorem finite_purity48 : (frontier 47).all (fun p => pureBlocks 8 p.u p.v ||
    !(alive 155 (10^48) p)) = true
```

### [`Combined.lean`](lean/unverified/Combined.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `value_append` · line 8 · unverified · axioms unavailable

```lean
theorem value_append (u v : List ℕ) :
    value (u ++ v) = value u + 10 ^ u.length * value v
```

- `rotation_mod` · line 12 · unverified · axioms unavailable

```lean
theorem rotation_mod (a b : List ℕ) :
    value (b ++ a) ≡ 10 ^ b.length * value (a ++ b)
      [ZMOD (10 : ℤ) ^ (a.length + b.length) - 1]
```

- `rotated_multiple` · line 20 · unverified · axioms unavailable

```lean
theorem rotated_multiple {s t : List ℕ} (h : s.IsRotated t) :
    ∃ m : ℤ, value t ≡ m * value s [ZMOD (10 : ℤ) ^ s.length - 1]
```

- `product_mod` · line 28 · unverified · axioms unavailable

```lean
theorem product_mod {s : List ℕ}
    (h : 3 * value s * value s.reverse + 2 = 2 * 10 ^ (2 * s.length)) :
    3 * value s * value s.reverse ≡ 0 [ZMOD (10 : ℤ) ^ s.length - 1]
```

- `rotated_product_mod` · line 36 · unverified · axioms unavailable

```lean
theorem rotated_product_mod {s u v : List ℕ}
    (hw : 3 * value s * value s.reverse + 2 = 2 * 10 ^ (2 * s.length))
    (hu : s.IsRotated u) (hv : s.reverse.IsRotated v) :
    3 * value u * value v ≡ 0 [ZMOD (10 : ℤ) ^ s.length - 1]
```

- `common_block_dvd` · line 53 · unverified · axioms unavailable

```lean
theorem common_block_dvd {s u v c : List ℕ}
    (hw : 3 * value s * value s.reverse + 2 = 2 * 10 ^ (2 * s.length))
    (hu : s.IsRotated (u ++ c)) (hv : s.IsRotated (v ++ c)) :
    (10 : ℤ) ^ s.length - 1 ∣
      3 * (value u - value v) * (value u.reverse - value v.reverse)
```

- `abs_value_sub_lt` · line 72 · unverified · axioms unavailable

```lean
theorem abs_value_sub_lt {u v : List ℕ} (hlen : u.length = v.length)
    (hu : ∀ d ∈ u, d < 10) (hv : ∀ d ∈ v, d < 10) :
    |value u - value v| < (10 : ℤ) ^ u.length
```

- `majority_block_unique` · line 86 · unverified · axioms unavailable

```lean
theorem majority_block_unique {s u v c : List ℕ}
    (small : ∀ d ∈ s, d < 10)
    (hw : 3 * value s * value s.reverse + 2 = 2 * 10 ^ (2 * s.length))
    (hu : s.IsRotated (u ++ c)) (hv : s.IsRotated (v ++ c))
    (large : u.length < c.length) : u = v
```

- `period_of_fixed_rotation` · line 127 · unverified · axioms unavailable

```lean
theorem period_of_fixed_rotation {s : List ℕ} {k : ℕ}
    (hk : 0 < k) (hk' : k < s.length) (fix : s.rotate k = s) :
    ∃ p, 0 < p ∧ p < s.length ∧ p ∣ s.length ∧ s.rotate p = s
```

- `fixed_rotation_dvd` · line 149 · unverified · axioms unavailable

```lean
theorem fixed_rotation_dvd {s : List ℕ} {k : ℕ} (hk : k ≤ s.length) (fix : s.rotate k = s) :
    (10 : ℤ)^s.length - 1 ∣ (10^k-1) * value s
```

- `reverse_fixed_rotation` · line 162 · unverified · axioms unavailable

```lean
theorem reverse_fixed_rotation {s : List ℕ} {k : ℕ} (hk : k ≤ s.length) (fix : s.rotate k = s) :
    s.reverse.rotate k = s.reverse
```

- `no_common_geometric_factor` · line 179 · unverified · axioms unavailable

```lean
theorem no_common_geometric_factor {B x y : ℤ} {m : ℕ} (hB : 10 ≤ B) (hm : 2 ≤ m)
    (hx : B^m-1 ∣ (B-1)*x) (hy : B^m-1 ∣ (B-1)*y) :
    3*x*y+2 ≠ 2*(B^m)^2
```

- `no_fixed_rotation` · line 220 · unverified · axioms unavailable

```lean
theorem no_fixed_rotation {s : List ℕ}
    (hw : 3 * value s * value s.reverse + 2 = 2 * 10 ^ (2 * s.length))
    {k : ℕ} (hk : 0 < k) (hk' : k < s.length) : s.rotate k ≠ s
```

- `injective_majority_suffix` · line 241 · unverified · axioms unavailable

```lean
theorem injective_majority_suffix {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (hw : 3 * value s * value s.reverse + 2 = 2 * 10 ^ (2 * s.length))
    {j : ℕ} (hj : 2*j < s.length) :
    Function.Injective (fun i : Fin s.length => (s.rotate i.val).drop j)
```

- `sixes_equation_of_digits` · line 269 · unverified · axioms unavailable

```lean
theorem sixes_equation_of_digits (s : List ℕ)
    (h : Nat.digits 10 (Nat.ofDigits 10 s * Nat.ofDigits 10 s.reverse) =
      List.replicate (2*s.length) 6) :
    3 * value s * value s.reverse + 2 = 2 * 10 ^ (2 * s.length)
```

- `all_sixes_distinct_substrings` · line 286 · unverified · axioms unavailable

```lean
theorem all_sixes_distinct_substrings (n : ℕ)
    (h : Nat.digits 10 (n * Nat.ofDigits 10 (Nat.digits 10 n).reverse) =
      List.replicate (2*(Nat.digits 10 n).length) 6)
    (j : ℕ) (short : 2*j < (Nat.digits 10 n).length) :
    Function.Injective (fun i : Fin (Nat.digits 10 n).length =>
      ((Nat.digits 10 n).rotate i.val).drop j)
```

- `value_nonneg` · line 299 · unverified · axioms unavailable

```lean
theorem value_nonneg (s : List ℕ) : 0 ≤ value s
```

- `value_lt_pow` · line 301 · unverified · axioms unavailable

```lean
theorem value_lt_pow {s : List ℕ} (ok : ∀ d ∈ s, d < 10) : value s < (10 : ℤ)^s.length
```

- `reverse_rotation_dvd` · line 306 · unverified · axioms unavailable

```lean
theorem reverse_rotation_dvd {s : List ℕ} {k : ℕ} (hk : k ≤ s.length)
    (ok : ∀ d ∈ s, d < 10) (low : 0 < value s) (high : value s < (10 : ℤ)^s.length-1)
    (dvd : (10 : ℤ)^s.length-1 ∣ (10^k-1)*value s) :
    (10 : ℤ)^s.length-1 ∣ (10^k-1)*value s.reverse
```

- `value_nines` · line 344 · unverified · axioms unavailable

```lean
theorem value_nines {s : List ℕ} (ok : ∀ d ∈ s, d < 10) :
    value (nines s) = (10 : ℤ)^s.length-1-value s
```

- `nines_reverse` · line 356 · unverified · axioms unavailable

```lean
theorem nines_reverse (s : List ℕ) : (nines s).reverse = nines s.reverse
```

- `nines_ok` · line 359 · unverified · axioms unavailable

```lean
theorem nines_ok {s : List ℕ} : ∀ d ∈ nines s, d < 10
```

- `value_cons` · line 364 · unverified · axioms unavailable

```lean
private theorem value_cons (d : ℕ) (s : List ℕ) : value (d::s) = d+10*value s
```

- `value_reverse_cons` · line 367 · unverified · axioms unavailable

```lean
private theorem value_reverse_cons (d : ℕ) (s : List ℕ) :
    value (d::s).reverse = value s.reverse + 10^s.length*d
```

- `plus_period_transfer` · line 373 · unverified · axioms unavailable

```lean
theorem plus_period_transfer {s : List ℕ} (ok : ∀ d ∈ s, d < 10)
    (unit : value s % 10 ≠ 0)
    {k : ℕ} (hk : k ≤ 2*s.length)
    (dvd : (10 : ℤ)^s.length+1 ∣ (10^k-1)*value s) :
    (10 : ℤ)^s.length+1 ∣ (10^k-1)*(10*value s.reverse+11)
```

- `plus_factor_bound` · line 457 · unverified · axioms unavailable

```lean
theorem plus_factor_bound {Q F g x y : ℤ} (hf : 0 < F) (hg : 0 < g)
    (factor : Q+1 = g*F) (pos : 0 < x) (lt : x < Q+1)
    (prod : 3*x*y+2 = 2*Q^2) (dx : F ∣ x) (dy : F ∣ 10*y+11) :
    F < 40*g
```

- `alternating_factor` · line 481 · unverified · axioms unavailable

```lean
private theorem alternating_factor {T : ℤ} (j : ℕ) :
    T^(2*j+1)+1 = (T+1)*(1+(T-1)*T*∑ i ∈ Finset.range j, (T^2)^i)
```

- `alternating_dvd` · line 489 · unverified · axioms unavailable

```lean
private theorem alternating_dvd {T z : ℤ} (ht : 0 < T) (j : ℕ)
    (h : T^(2*j+1)+1 ∣ (T^2-1)*z) :
    (1+(T-1)*T*∑ i ∈ Finset.range j, (T^2)^i) ∣ z
```

- `no_odd_quotient_period` · line 508 · unverified · axioms unavailable

```lean
theorem no_odd_quotient_period {s : List ℕ} (ok : ∀ d ∈ s, d < 10)
    (unit : value s % 10 ≠ 0) (leng : 6 ≤ s.length)
    (prod : 3*value s*value s.reverse+2 = 2*10^(2*s.length))
    {r j : ℕ} (hr : 0 < r) (hj : 0 < j) (decomp : s.length = r*(2*j+1)) :
    ¬ ((10 : ℤ)^s.length+1 ∣ (10^(2*r)-1)*value s)
```

- `linear_period_gcd` · line 565 · unverified · axioms unavailable

```lean
private theorem linear_period_gcd {M x : ℤ} {a b : ℕ}
    (ha : M ∣ ((10:ℤ)^a-1)*x) (hb : M ∣ ((10:ℤ)^b-1)*x) :
    M ∣ ((10:ℤ)^(a.gcd b)-1)*x
```

- `no_half_period` · line 579 · unverified · axioms unavailable

```lean
private theorem no_half_period {s : List ℕ} (ok : ∀ d ∈ s, d < 10)
    (unit : value s % 10 ≠ 0) (pos : 0 < s.length) :
    ¬ ((10 : ℤ)^s.length+1 ∣ (10^s.length-1)*value s)
```

- `no_proper_divisor_period` · line 600 · unverified · axioms unavailable

```lean
private theorem no_proper_divisor_period {s : List ℕ} (ok : ∀ d ∈ s, d < 10)
    (unit : value s % 10 ≠ 0) (leng : 6 ≤ s.length)
    (prod : 3*value s*value s.reverse+2 = 2*10^(2*s.length))
    {k : ℕ} (kp : 0 < k) (lt : k < 2*s.length) (div : k ∣ 2*s.length) :
    ¬ ((10 : ℤ)^s.length+1 ∣ (10^k-1)*value s)
```

- `plus_full_period` · line 635 · unverified · axioms unavailable

```lean
theorem plus_full_period {s : List ℕ} (ok : ∀ d ∈ s, d < 10)
    (unit : value s % 10 ≠ 0) (leng : 6 ≤ s.length)
    (prod : 3*value s*value s.reverse+2 = 2*10^(2*s.length))
    {k : ℕ} (kp : 0 < k) (lt : k < 2*s.length) :
    ¬ ((10 : ℤ)^s.length+1 ∣ (10^k-1)*value s)
```

- `no_three_completions` · line 653 · unverified · axioms unavailable

```lean
theorem no_three_completions {q x₁ x₂ x₃ y₁ y₂ y₃ a b c d : ℤ}
    (qpos : 0 < q) (ap : 0 < a) (bp : 0 < b) (width : a+b < q)
    (xlarge : q^3 ≤ 2*x₂) (ypos : 0 < y₁) (ysmall : y₁ < q^3)
    (cop : IsCoprime q (x₂*x₃))
    (g1 : x₂ = x₁+q*a) (g2 : x₃ = x₂+q*b)
    (g3 : y₁ = y₂+q*c) (g4 : y₂ = y₃+q*d)
    (h12 : x₁*y₁ = x₂*y₂) (h23 : x₂*y₂ = x₃*y₃) : False
```

- `ends` · line 702 · unverified · axioms unavailable

```lean
lemma ends (s : List ℕ) (small : ∀ x ∈ s, x < 10) (k : ℕ) (hk : k ≤ s.length) :
    let a
```

- `prefix_tests` · line 730 · unverified · axioms unavailable

```lean
lemma prefix_tests (B P x y u v a b : ℕ) (hp : 0 < P) (eqn : 3*x*y+2 = 2*(B*P)^2)
    (hx : u*P ≤ x) (hx' : x < (u+1)*P) (hy : v*P ≤ y) (hy' : y < (v+1)*P)
    (ha : y ≡ a [MOD B]) (hb : x ≡ b [MOD B]) :
    3*u*v < 2*B^2 ∧ 2*B^2 ≤ 3*(u+1)*(v+1) ∧ (3*a*b+2) % B = 0
```

- `prefix_extend` · line 750 · unverified · axioms unavailable

```lean
lemma prefix_extend (s : List ℕ) (k : ℕ) (hk : k < s.length) :
    Nat.ofDigits 10 (s.take (k+1)).reverse = 10*Nat.ofDigits 10 (s.take k).reverse + s[k] ∧
    Nat.ofDigits 10 (s.take (k+1)) = Nat.ofDigits 10 (s.take k) + 10^k*s[k]
```

- `forced_digit` · line 760 · unverified · axioms unavailable

```lean
lemma forced_digit {B a b c d : ℕ} (hB : 0 < B) (h10 : 10 ∣ B)
    (ha : a % 10 = 7) (hb : b % 10 = 8) (hd : d < 10)
    (fine : (3*(a+B*c)*(b+B*d)+2) % (10*B) = 0) :
    d = (9*((3*a*b+2)/B+4*c)) % 10
```

- `first_digit` · line 790 · unverified · axioms unavailable

```lean
lemma first_digit {s : List ℕ} {d : ℕ} (small : ∀ z ∈ s, z < 10)
    (hd : 0 < d) (he : Nat.ofDigits 10 s % 10 = d) : s.take 1 = [d]
```

- `edge_ok` · line 822 · unverified · axioms unavailable

```lean
theorem edge_ok {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    (k : ℕ) (hk : k ≤ s.length) :
    let p
```

- `edge_mem_next` · line 835 · unverified · axioms unavailable

```lean
theorem edge_mem_next {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    {k : ℕ} (positive : 0 < k) (hk : k < s.length) :
    edge s (k+1) ∈ next (10^k) (edge s k)
```

- `edge_mem` · line 875 · unverified · axioms unavailable

```lean
theorem edge_mem {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length)) :
    ∀ j, j+1 ≤ s.length → edge s (j+1) ∈ frontier j
```

- `alive_of_solution` · line 898 · unverified · axioms unavailable

```lean
theorem alive_of_solution {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    (fuel k : ℕ) (hk : 0 < k) (len : k ≤ s.length) :
    alive fuel (10^k) (edge s k) = true
```

- `pure_of_certificate` · line 927 · unverified · axioms unavailable

```lean
theorem pure_of_certificate {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    (j r fuel : ℕ) (len : j+1 ≤ s.length)
    (cert : ∀ p ∈ frontier j, pureBlocks r p.u p.v = false →
      alive fuel (10^(j+1)) p = false) :
    pureBlocks r (edge s (j+1)).u (edge s (j+1)).v = true
```

- `runSteps_add` · line 955 · unverified · axioms unavailable

```lean
theorem runSteps_add (a b : ℕ) (f : Option Frame) :
    runSteps (a+b) f = runSteps b (runSteps a f)
```

- `pure_of_run` · line 964 · unverified · axioms unavailable

```lean
theorem pure_of_run {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    (j r fuel k : ℕ) (len : j+1 ≤ s.length)
    (check : runSteps fuel (some (badFrame j r)) = some ⟨k, []⟩) :
    pureBlocks r (edge s (j+1)).u (edge s (j+1)).v = true
```

- `denominator_bound` · line 1039 · unverified · axioms unavailable

```lean
theorem denominator_bound {center scale bound num den : ℤ} {e : Interval}
    (check : separated center scale bound e = true)
    (pos : 0 < den) (scalePos : 0 < scale)
    (lo : (center-2)*den ≤ scale*num) (hi : scale*num ≤ (center+2)*den) :
    bound ≤ den
```

- `two_ends_ratio` · line 1072 · unverified · axioms unavailable

```lean
theorem two_ends_ratio {q p x u z a b sign : ℤ}
    (hp : 1 ≤ p) (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b)
    (sg : sign = 1 ∨ sign = -1)
    (low : x ≡ z [ZMOD q]) (left : u*p ≤ x) (right : x < (u+1)*p)
    (ratio : b*x = a*(q*p-sign)) :
    ∃ t : ℤ, (q*z+sign*u-2)*b ≤ q^2*t ∧ q^2*t ≤ (q*z+sign*u+2)*b
```

- `pairChecks_sound` · line 1104 · unverified · axioms unavailable

```lean
theorem pairChecks_sound {q p x a b bound sign : ℤ} {u z : ℕ}
    (checked : pairChecks q bound u z = true)
    (qpos : 0 < q) (ppos : 1 ≤ p)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) (sg : sign = 1 ∨ sign = -1)
    (low : x ≡ z [ZMOD q]) (left : u*p ≤ x) (right : x < (u+1)*p)
    (ratio : b*x = a*(q*p-sign)) : bound ≤ b
```

- `denominator_from_edges` · line 1115 · unverified · axioms unavailable

```lean
theorem denominator_from_edges {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    {j : ℕ} (len : j+1 ≤ s.length) {bound : ℤ}
    (check : (frontier j).all (edgeChecks (10^(j+1)) bound) = true)
    (x a b sign : ℤ)
    (orientation : x = (Nat.ofDigits 10 s : ℕ) ∨ x = (Nat.ofDigits 10 s.reverse : ℕ))
    (hb : 0 < b) (ha : 0 ≤ a) (sg : sign = 1 ∨ sign = -1)
    (ratio : b*x = a*(10^s.length-sign)) : bound ≤ b
```

- `denominatorCheck120` · line 1234 · unverified · axioms unavailable

```lean
theorem denominatorCheck120 : (frontier 119).all (edgeChecks (10^120) (10^118)) = true
```

- `pure120` · line 1243 · unverified · axioms unavailable

```lean
theorem pure120 {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (prod : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    (len : 120 ≤ s.length) :
    pureBlocks 20 (edge s 120).u (edge s 120).v = true
```

- `denominator120` · line 1252 · unverified · axioms unavailable

```lean
theorem denominator120 {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (prod : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    (len : 120 ≤ s.length) (x a b sign : ℤ)
    (orientation : x = (Nat.ofDigits 10 s : ℕ) ∨ x = (Nat.ofDigits 10 s.reverse : ℕ))
    (hb : 0 < b) (ha : 0 ≤ a) (sg : sign = 1 ∨ sign = -1)
    (ratio : b*x = a*(10^s.length-sign)) : 10^118 ≤ b
```

### [`Cubic.lean`](lean/unverified/Cubic.lean)

**unverified (not standalone, imports `Lift.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Lift'

- `cube_coeffs` · line 9 · unverified · axioms unavailable

```lean
theorem cube_coeffs (a b c d : ℤ) (i : ℕ) :
    (cubePoly a b c d).coeff i =
      (if 3 = i then a else 0)+(if 2=i then b else 0)+
      (if 1=i then c else 0)+(if 0=i then d else 0)
```

- `cube_deg` · line 15 · unverified · axioms unavailable

```lean
theorem cube_deg (a b c d : ℤ) : (cubePoly a b c d).natDegree ≤ 3
```

- `cube_eval` · line 20 · unverified · axioms unavailable

```lean
theorem cube_eval (a b c d q : ℤ) :
    (cubePoly a b c d).eval q = a*q^3+b*q^2+c*q+d
```

- `cube_leading` · line 23 · unverified · axioms unavailable

```lean
theorem cube_leading {a b c d : ℤ} (ha : a ≠ 0) : (cubePoly a b c d).leadingCoeff = a
```

- `cube_bound` · line 27 · unverified · axioms unavailable

```lean
private theorem cube_bound {a b c d M : ℤ} (ha : |a| ≤ M) (hb : |b| ≤ M)
    (hc : |c| ≤ M) (hd : |d| ≤ M) (i : ℕ) : |(cubePoly a b c d).coeff i| ≤ M
```

- `cube_product_bound` · line 34 · unverified · axioms unavailable

```lean
theorem cube_product_bound {U V : ℤ[X]} {K M : ℤ}
    (ud : U.natDegree ≤ 3) (vd : V.natDegree ≤ 3)
    (hu : ∀ i, |U.coeff i| ≤ M) (hv : ∀ i, |V.coeff i| ≤ M) (i : ℕ) :
    |(U*V - C K*(X^6-1)).coeff i| ≤ 7*M^2+|K|
```

- `canonical_no_middle` · line 60 · unverified · axioms unavailable

```lean
theorem canonical_no_middle {q A B X Y u v x y : ℤ}
    (qbig : 10^54 ≤ q)
    (Apre : 2331*A=2000*(q-1)) (Bpre : 1000*B=777*q)
    (Xpre : X=777) (Ypre : 2331*Y=2*(q-1))
    (up : 0 ≤ u) (ul : u < q) (vp : 0 ≤ v) (vl : v < q)
    (xx : x=A*q^2+u*q+X) (yy : y=B*q^2+v*q+Y)
    (lo : 3*(B*u+A*v) ≤ 2*q^2) (hi : 2*q^2-3*(q+A+B) ≤ 3*(B*u+A*v))
    (cong : q ∣ 2+3*X*v+3*Y*u) : 3*x*y+2 ≠ 2*q^6
```

### [`Cut.lean`](lean/unverified/Cut.lean)

**unverified (not standalone, imports `front.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'front'

- `noSq_sound` · line 17 · unverified · axioms unavailable

```lean
theorem noSq_sound {V r : ℤ} (test : noSq V r = true) (z : ℤ) : z*z ≠ V
```

- `rejectLines_sound` · line 33 · unverified · axioms unavailable

```lean
theorem rejectLines_sound {D : ℤ → ℤ} {j n : ℤ} {rs : List ℤ}
    (test : rejectLines D j rs = true) (lo : j ≤ n) (hi : n < j+rs.length) (z : ℤ) :
    z*z ≠ D n
```

- `coeff_interval` · line 65 · unverified · axioms unavailable

```lean
private theorem coeff_interval {a u l h : ℤ} (left : l ≤ u) (right : u ≤ h) :
    min (a*l) (a*h) ≤ a*u ∧ a*u ≤ max (a*l) (a*h)
```

- `cutCheck_sound` · line 73 · unverified · axioms unavailable

```lean
theorem cutCheck_sound {q : ℤ} {p : Edge} {w : Cut} (test : cutCheck q p w = true)
    (qp : 0 < q) (u v x y : ℤ)
    (up : 0 ≤ u) (ul : u < q) (vp : 0 ≤ v) (vl : v < q)
    (xx : x = (p.v:ℤ)*q^2+u*q+p.a) (yy : y = (p.u:ℤ)*q^2+v*q+p.b)
    (lo : 3*((p.v:ℤ)*q+u)*(p.u*q+v) < 2*q^4)
    (hi : 2*q^4 ≤ 3*((p.v:ℤ)*q+u+1)*(p.u*q+v+1)) :
    3*x*y+2 ≠ 2*q^6
```

- `validCuts_mem` · line 158 · unverified · axioms unavailable

```lean
theorem validCuts_mem {q : ℤ} {ps : List Edge} {ws : List Cut}
    (check : validCuts q ps ws = true) {p : Edge} (mem : p ∈ ps) :
    ∃ w, cutCheck q p w = true
```

- `split_middle` · line 172 · unverified · axioms unavailable

```lean
private theorem split_middle {x q A X : ℤ} (qp : 0 < q)
    (l : A*q^2 ≤ x) (h : x < (A+1)*q^2) (zpos : 0 ≤ X) (zlt : X < q)
    (res : x ≡ X [ZMOD q]) :
    ∃ u : ℤ, 0 ≤ u ∧ u < q ∧ x = A*q^2+u*q+X
```

- `excluded_by_cuts` · line 188 · unverified · axioms unavailable

```lean
theorem excluded_by_cuts {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    {j : ℕ} (len : s.length = 3*(j+1)) {ws : List Cut}
    (checked : validCuts (10^(j+1)) (frontier j) ws = true) :
    3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 ≠ 2*10^(2*s.length)
```

### [`CutReflect.lean`](lean/unverified/CutReflect.lean)

**unverified (not standalone, imports `Cut.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Cut'

- `no_width363` · line 69 · unverified · axioms unavailable

```lean
theorem no_width363 {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (len : s.length = 363) :
    3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 ≠ 2*10^(2*s.length)
```

### [`Cyclic.lean`](lean/unverified/Cyclic.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `value_append` · line 8 · unverified · axioms unavailable

```lean
theorem value_append (u v : List ℕ) :
    value (u ++ v) = value u + 10 ^ u.length * value v
```

- `rotation_mod` · line 12 · unverified · axioms unavailable

```lean
theorem rotation_mod (a b : List ℕ) :
    value (b ++ a) ≡ 10 ^ b.length * value (a ++ b)
      [ZMOD (10 : ℤ) ^ (a.length + b.length) - 1]
```

- `rotated_multiple` · line 20 · unverified · axioms unavailable

```lean
theorem rotated_multiple {s t : List ℕ} (h : s.IsRotated t) :
    ∃ m : ℤ, value t ≡ m * value s [ZMOD (10 : ℤ) ^ s.length - 1]
```

- `product_mod` · line 28 · unverified · axioms unavailable

```lean
theorem product_mod {s : List ℕ}
    (h : 3 * value s * value s.reverse + 2 = 2 * 10 ^ (2 * s.length)) :
    3 * value s * value s.reverse ≡ 0 [ZMOD (10 : ℤ) ^ s.length - 1]
```

- `rotated_product_mod` · line 36 · unverified · axioms unavailable

```lean
theorem rotated_product_mod {s u v : List ℕ}
    (hw : 3 * value s * value s.reverse + 2 = 2 * 10 ^ (2 * s.length))
    (hu : s.IsRotated u) (hv : s.reverse.IsRotated v) :
    3 * value u * value v ≡ 0 [ZMOD (10 : ℤ) ^ s.length - 1]
```

- `common_block_dvd` · line 53 · unverified · axioms unavailable

```lean
theorem common_block_dvd {s u v c : List ℕ}
    (hw : 3 * value s * value s.reverse + 2 = 2 * 10 ^ (2 * s.length))
    (hu : s.IsRotated (u ++ c)) (hv : s.IsRotated (v ++ c)) :
    (10 : ℤ) ^ s.length - 1 ∣
      3 * (value u - value v) * (value u.reverse - value v.reverse)
```

- `abs_value_sub_lt` · line 72 · unverified · axioms unavailable

```lean
theorem abs_value_sub_lt {u v : List ℕ} (hlen : u.length = v.length)
    (hu : ∀ d ∈ u, d < 10) (hv : ∀ d ∈ v, d < 10) :
    |value u - value v| < (10 : ℤ) ^ u.length
```

- `majority_block_unique` · line 86 · unverified · axioms unavailable

```lean
theorem majority_block_unique {s u v c : List ℕ}
    (small : ∀ d ∈ s, d < 10)
    (hw : 3 * value s * value s.reverse + 2 = 2 * 10 ^ (2 * s.length))
    (hu : s.IsRotated (u ++ c)) (hv : s.IsRotated (v ++ c))
    (large : u.length < c.length) : u = v
```

- `period_of_fixed_rotation` · line 127 · unverified · axioms unavailable

```lean
theorem period_of_fixed_rotation {s : List ℕ} {k : ℕ}
    (hk : 0 < k) (hk' : k < s.length) (fix : s.rotate k = s) :
    ∃ p, 0 < p ∧ p < s.length ∧ p ∣ s.length ∧ s.rotate p = s
```

- `fixed_rotation_dvd` · line 149 · unverified · axioms unavailable

```lean
theorem fixed_rotation_dvd {s : List ℕ} {k : ℕ} (hk : k ≤ s.length) (fix : s.rotate k = s) :
    (10 : ℤ)^s.length - 1 ∣ (10^k-1) * value s
```

- `reverse_fixed_rotation` · line 162 · unverified · axioms unavailable

```lean
theorem reverse_fixed_rotation {s : List ℕ} {k : ℕ} (hk : k ≤ s.length) (fix : s.rotate k = s) :
    s.reverse.rotate k = s.reverse
```

- `no_common_geometric_factor` · line 179 · unverified · axioms unavailable

```lean
theorem no_common_geometric_factor {B x y : ℤ} {m : ℕ} (hB : 10 ≤ B) (hm : 2 ≤ m)
    (hx : B^m-1 ∣ (B-1)*x) (hy : B^m-1 ∣ (B-1)*y) :
    3*x*y+2 ≠ 2*(B^m)^2
```

- `no_fixed_rotation` · line 220 · unverified · axioms unavailable

```lean
theorem no_fixed_rotation {s : List ℕ}
    (hw : 3 * value s * value s.reverse + 2 = 2 * 10 ^ (2 * s.length))
    {k : ℕ} (hk : 0 < k) (hk' : k < s.length) : s.rotate k ≠ s
```

- `injective_majority_suffix` · line 241 · unverified · axioms unavailable

```lean
theorem injective_majority_suffix {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (hw : 3 * value s * value s.reverse + 2 = 2 * 10 ^ (2 * s.length))
    {j : ℕ} (hj : 2*j < s.length) :
    Function.Injective (fun i : Fin s.length => (s.rotate i.val).drop j)
```

- `sixes_equation_of_digits` · line 269 · unverified · axioms unavailable

```lean
theorem sixes_equation_of_digits (s : List ℕ)
    (h : Nat.digits 10 (Nat.ofDigits 10 s * Nat.ofDigits 10 s.reverse) =
      List.replicate (2*s.length) 6) :
    3 * value s * value s.reverse + 2 = 2 * 10 ^ (2 * s.length)
```

- `all_sixes_distinct_substrings` · line 286 · unverified · axioms unavailable

```lean
theorem all_sixes_distinct_substrings (n : ℕ)
    (h : Nat.digits 10 (n * Nat.ofDigits 10 (Nat.digits 10 n).reverse) =
      List.replicate (2*(Nat.digits 10 n).length) 6)
    (j : ℕ) (short : 2*j < (Nat.digits 10 n).length) :
    Function.Injective (fun i : Fin (Nat.digits 10 n).length =>
      ((Nat.digits 10 n).rotate i.val).drop j)
```

### [`Dense.lean`](lean/unverified/Dense.lean)

**unverified (not standalone, imports `ExactLocal.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'ExactLocal'

- `dense_factorizations` · line 8 · unverified · axioms unavailable

```lean
theorem dense_factorizations (k minimum : ℕ) {lo hi : ℝ}
    (lop : 0 < lo) (lh : lo < hi) (one : hi ≤ 1) :
    ∃ L : ℕ, minimum ≤ L ∧ k ≤ L ∧ 297 ∣ L ∧
      ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ 3*x*y+2=2*(10:ℤ)^(2*L) ∧
        x ≡ 777 [ZMOD (10:ℤ)^k] ∧ 2331*y ≡ -2 [ZMOD (10:ℤ)^k] ∧
        lo < (x:ℝ)/((10:ℝ)^L+1) ∧ (x:ℝ)/((10:ℝ)^L+1) < hi
```

### [`ExactLocal.lean`](lean/unverified/ExactLocal.lean)

**unverified (not standalone, imports `Local.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Local'

- `local_factors` · line 6 · unverified · axioms unavailable

```lean
theorem local_factors {T q : ℕ} (tp : 1 < T) (ev : Even T)
    (base : (2331:ℤ) ∣ (T:ℤ)-1) (low : q ∣ T) (p : ℕ) :
    ∃ h : ℕ, Odd h ∧ 0 < h ∧ ∃ x y : ℤ, 0 < x ∧ 0 < y ∧
      3*x*y+2=2*((T:ℤ)^h)^2 ∧
      (T+1:ℤ)^(2*p)*x = 777*(T-1:ℤ)^(2*p)*((T:ℤ)^h+1) ∧
      x ≡ 777 [ZMOD (q:ℤ)] ∧ 2331*y ≡ -2 [ZMOD (q:ℤ)]
```

### [`Fallback.lean`](lean/unverified/Fallback.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `value_append` · line 8 · unverified · axioms unavailable

```lean
theorem value_append (u v : List ℕ) :
    value (u ++ v) = value u + 10 ^ u.length * value v
```

- `rotation_mod` · line 12 · unverified · axioms unavailable

```lean
theorem rotation_mod (a b : List ℕ) :
    value (b ++ a) ≡ 10 ^ b.length * value (a ++ b)
      [ZMOD (10 : ℤ) ^ (a.length + b.length) - 1]
```

- `rotated_multiple` · line 20 · unverified · axioms unavailable

```lean
theorem rotated_multiple {s t : List ℕ} (h : s.IsRotated t) :
    ∃ m : ℤ, value t ≡ m * value s [ZMOD (10 : ℤ) ^ s.length - 1]
```

- `product_mod` · line 28 · unverified · axioms unavailable

```lean
theorem product_mod {s : List ℕ}
    (h : 3 * value s * value s.reverse + 2 = 2 * 10 ^ (2 * s.length)) :
    3 * value s * value s.reverse ≡ 0 [ZMOD (10 : ℤ) ^ s.length - 1]
```

- `rotated_product_mod` · line 36 · unverified · axioms unavailable

```lean
theorem rotated_product_mod {s u v : List ℕ}
    (hw : 3 * value s * value s.reverse + 2 = 2 * 10 ^ (2 * s.length))
    (hu : s.IsRotated u) (hv : s.reverse.IsRotated v) :
    3 * value u * value v ≡ 0 [ZMOD (10 : ℤ) ^ s.length - 1]
```

- `common_block_dvd` · line 53 · unverified · axioms unavailable

```lean
theorem common_block_dvd {s u v c : List ℕ}
    (hw : 3 * value s * value s.reverse + 2 = 2 * 10 ^ (2 * s.length))
    (hu : s.IsRotated (u ++ c)) (hv : s.IsRotated (v ++ c)) :
    (10 : ℤ) ^ s.length - 1 ∣
      3 * (value u - value v) * (value u.reverse - value v.reverse)
```

- `abs_value_sub_lt` · line 72 · unverified · axioms unavailable

```lean
theorem abs_value_sub_lt {u v : List ℕ} (hlen : u.length = v.length)
    (hu : ∀ d ∈ u, d < 10) (hv : ∀ d ∈ v, d < 10) :
    |value u - value v| < (10 : ℤ) ^ u.length
```

- `majority_block_unique` · line 86 · unverified · axioms unavailable

```lean
theorem majority_block_unique {s u v c : List ℕ}
    (small : ∀ d ∈ s, d < 10)
    (hw : 3 * value s * value s.reverse + 2 = 2 * 10 ^ (2 * s.length))
    (hu : s.IsRotated (u ++ c)) (hv : s.IsRotated (v ++ c))
    (large : u.length < c.length) : u = v
```

- `period_of_fixed_rotation` · line 127 · unverified · axioms unavailable

```lean
theorem period_of_fixed_rotation {s : List ℕ} {k : ℕ}
    (hk : 0 < k) (hk' : k < s.length) (fix : s.rotate k = s) :
    ∃ p, 0 < p ∧ p < s.length ∧ p ∣ s.length ∧ s.rotate p = s
```

- `fixed_rotation_dvd` · line 149 · unverified · axioms unavailable

```lean
theorem fixed_rotation_dvd {s : List ℕ} {k : ℕ} (hk : k ≤ s.length) (fix : s.rotate k = s) :
    (10 : ℤ)^s.length - 1 ∣ (10^k-1) * value s
```

- `reverse_fixed_rotation` · line 162 · unverified · axioms unavailable

```lean
theorem reverse_fixed_rotation {s : List ℕ} {k : ℕ} (hk : k ≤ s.length) (fix : s.rotate k = s) :
    s.reverse.rotate k = s.reverse
```

- `no_common_geometric_factor` · line 179 · unverified · axioms unavailable

```lean
theorem no_common_geometric_factor {B x y : ℤ} {m : ℕ} (hB : 10 ≤ B) (hm : 2 ≤ m)
    (hx : B^m-1 ∣ (B-1)*x) (hy : B^m-1 ∣ (B-1)*y) :
    3*x*y+2 ≠ 2*(B^m)^2
```

- `no_fixed_rotation` · line 220 · unverified · axioms unavailable

```lean
theorem no_fixed_rotation {s : List ℕ}
    (hw : 3 * value s * value s.reverse + 2 = 2 * 10 ^ (2 * s.length))
    {k : ℕ} (hk : 0 < k) (hk' : k < s.length) : s.rotate k ≠ s
```

- `injective_majority_suffix` · line 241 · unverified · axioms unavailable

```lean
theorem injective_majority_suffix {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (hw : 3 * value s * value s.reverse + 2 = 2 * 10 ^ (2 * s.length))
    {j : ℕ} (hj : 2*j < s.length) :
    Function.Injective (fun i : Fin s.length => (s.rotate i.val).drop j)
```

- `sixes_equation_of_digits` · line 269 · unverified · axioms unavailable

```lean
theorem sixes_equation_of_digits (s : List ℕ)
    (h : Nat.digits 10 (Nat.ofDigits 10 s * Nat.ofDigits 10 s.reverse) =
      List.replicate (2*s.length) 6) :
    3 * value s * value s.reverse + 2 = 2 * 10 ^ (2 * s.length)
```

- `all_sixes_distinct_substrings` · line 286 · unverified · axioms unavailable

```lean
theorem all_sixes_distinct_substrings (n : ℕ)
    (h : Nat.digits 10 (n * Nat.ofDigits 10 (Nat.digits 10 n).reverse) =
      List.replicate (2*(Nat.digits 10 n).length) 6)
    (j : ℕ) (short : 2*j < (Nat.digits 10 n).length) :
    Function.Injective (fun i : Fin (Nat.digits 10 n).length =>
      ((Nat.digits 10 n).rotate i.val).drop j)
```

- `value_nonneg` · line 299 · unverified · axioms unavailable

```lean
theorem value_nonneg (s : List ℕ) : 0 ≤ value s
```

- `value_lt_pow` · line 301 · unverified · axioms unavailable

```lean
theorem value_lt_pow {s : List ℕ} (ok : ∀ d ∈ s, d < 10) : value s < (10 : ℤ)^s.length
```

- `reverse_rotation_dvd` · line 306 · unverified · axioms unavailable

```lean
theorem reverse_rotation_dvd {s : List ℕ} {k : ℕ} (hk : k ≤ s.length)
    (ok : ∀ d ∈ s, d < 10) (low : 0 < value s) (high : value s < (10 : ℤ)^s.length-1)
    (dvd : (10 : ℤ)^s.length-1 ∣ (10^k-1)*value s) :
    (10 : ℤ)^s.length-1 ∣ (10^k-1)*value s.reverse
```

- `value_nines` · line 344 · unverified · axioms unavailable

```lean
theorem value_nines {s : List ℕ} (ok : ∀ d ∈ s, d < 10) :
    value (nines s) = (10 : ℤ)^s.length-1-value s
```

- `nines_reverse` · line 356 · unverified · axioms unavailable

```lean
theorem nines_reverse (s : List ℕ) : (nines s).reverse = nines s.reverse
```

- `nines_ok` · line 359 · unverified · axioms unavailable

```lean
theorem nines_ok {s : List ℕ} : ∀ d ∈ nines s, d < 10
```

- `value_cons` · line 364 · unverified · axioms unavailable

```lean
private theorem value_cons (d : ℕ) (s : List ℕ) : value (d::s) = d+10*value s
```

- `value_reverse_cons` · line 367 · unverified · axioms unavailable

```lean
private theorem value_reverse_cons (d : ℕ) (s : List ℕ) :
    value (d::s).reverse = value s.reverse + 10^s.length*d
```

- `plus_period_transfer` · line 373 · unverified · axioms unavailable

```lean
theorem plus_period_transfer {s : List ℕ} (ok : ∀ d ∈ s, d < 10)
    (unit : value s % 10 ≠ 0)
    {k : ℕ} (hk : k ≤ 2*s.length)
    (dvd : (10 : ℤ)^s.length+1 ∣ (10^k-1)*value s) :
    (10 : ℤ)^s.length+1 ∣ (10^k-1)*(10*value s.reverse+11)
```

- `plus_factor_bound` · line 457 · unverified · axioms unavailable

```lean
theorem plus_factor_bound {Q F g x y : ℤ} (hf : 0 < F) (hg : 0 < g)
    (factor : Q+1 = g*F) (pos : 0 < x) (lt : x < Q+1)
    (prod : 3*x*y+2 = 2*Q^2) (dx : F ∣ x) (dy : F ∣ 10*y+11) :
    F < 40*g
```

- `alternating_factor` · line 481 · unverified · axioms unavailable

```lean
private theorem alternating_factor {T : ℤ} (j : ℕ) :
    T^(2*j+1)+1 = (T+1)*(1+(T-1)*T*∑ i ∈ Finset.range j, (T^2)^i)
```

- `alternating_dvd` · line 489 · unverified · axioms unavailable

```lean
private theorem alternating_dvd {T z : ℤ} (ht : 0 < T) (j : ℕ)
    (h : T^(2*j+1)+1 ∣ (T^2-1)*z) :
    (1+(T-1)*T*∑ i ∈ Finset.range j, (T^2)^i) ∣ z
```

- `no_odd_quotient_period` · line 508 · unverified · axioms unavailable

```lean
theorem no_odd_quotient_period {s : List ℕ} (ok : ∀ d ∈ s, d < 10)
    (unit : value s % 10 ≠ 0) (leng : 6 ≤ s.length)
    (prod : 3*value s*value s.reverse+2 = 2*10^(2*s.length))
    {r j : ℕ} (hr : 0 < r) (hj : 0 < j) (decomp : s.length = r*(2*j+1)) :
    ¬ ((10 : ℤ)^s.length+1 ∣ (10^(2*r)-1)*value s)
```

- `linear_period_gcd` · line 565 · unverified · axioms unavailable

```lean
private theorem linear_period_gcd {M x : ℤ} {a b : ℕ}
    (ha : M ∣ ((10:ℤ)^a-1)*x) (hb : M ∣ ((10:ℤ)^b-1)*x) :
    M ∣ ((10:ℤ)^(a.gcd b)-1)*x
```

- `no_half_period` · line 579 · unverified · axioms unavailable

```lean
private theorem no_half_period {s : List ℕ} (ok : ∀ d ∈ s, d < 10)
    (unit : value s % 10 ≠ 0) (pos : 0 < s.length) :
    ¬ ((10 : ℤ)^s.length+1 ∣ (10^s.length-1)*value s)
```

- `no_proper_divisor_period` · line 600 · unverified · axioms unavailable

```lean
private theorem no_proper_divisor_period {s : List ℕ} (ok : ∀ d ∈ s, d < 10)
    (unit : value s % 10 ≠ 0) (leng : 6 ≤ s.length)
    (prod : 3*value s*value s.reverse+2 = 2*10^(2*s.length))
    {k : ℕ} (kp : 0 < k) (lt : k < 2*s.length) (div : k ∣ 2*s.length) :
    ¬ ((10 : ℤ)^s.length+1 ∣ (10^k-1)*value s)
```

- `plus_full_period` · line 635 · unverified · axioms unavailable

```lean
theorem plus_full_period {s : List ℕ} (ok : ∀ d ∈ s, d < 10)
    (unit : value s % 10 ≠ 0) (leng : 6 ≤ s.length)
    (prod : 3*value s*value s.reverse+2 = 2*10^(2*s.length))
    {k : ℕ} (kp : 0 < k) (lt : k < 2*s.length) :
    ¬ ((10 : ℤ)^s.length+1 ∣ (10^k-1)*value s)
```

- `no_three_completions` · line 653 · unverified · axioms unavailable

```lean
theorem no_three_completions {q x₁ x₂ x₃ y₁ y₂ y₃ a b c d : ℤ}
    (qpos : 0 < q) (ap : 0 < a) (bp : 0 < b) (width : a+b < q)
    (xlarge : q^3 ≤ 2*x₂) (ypos : 0 < y₁) (ysmall : y₁ < q^3)
    (cop : IsCoprime q (x₂*x₃))
    (g1 : x₂ = x₁+q*a) (g2 : x₃ = x₂+q*b)
    (g3 : y₁ = y₂+q*c) (g4 : y₂ = y₃+q*d)
    (h12 : x₁*y₁ = x₂*y₂) (h23 : x₂*y₂ = x₃*y₃) : False
```

- `ends` · line 702 · unverified · axioms unavailable

```lean
lemma ends (s : List ℕ) (small : ∀ x ∈ s, x < 10) (k : ℕ) (hk : k ≤ s.length) :
    let a
```

- `prefix_tests` · line 730 · unverified · axioms unavailable

```lean
lemma prefix_tests (B P x y u v a b : ℕ) (hp : 0 < P) (eqn : 3*x*y+2 = 2*(B*P)^2)
    (hx : u*P ≤ x) (hx' : x < (u+1)*P) (hy : v*P ≤ y) (hy' : y < (v+1)*P)
    (ha : y ≡ a [MOD B]) (hb : x ≡ b [MOD B]) :
    3*u*v < 2*B^2 ∧ 2*B^2 ≤ 3*(u+1)*(v+1) ∧ (3*a*b+2) % B = 0
```

- `prefix_extend` · line 750 · unverified · axioms unavailable

```lean
lemma prefix_extend (s : List ℕ) (k : ℕ) (hk : k < s.length) :
    Nat.ofDigits 10 (s.take (k+1)).reverse = 10*Nat.ofDigits 10 (s.take k).reverse + s[k] ∧
    Nat.ofDigits 10 (s.take (k+1)) = Nat.ofDigits 10 (s.take k) + 10^k*s[k]
```

- `forced_digit` · line 760 · unverified · axioms unavailable

```lean
lemma forced_digit {B a b c d : ℕ} (hB : 0 < B) (h10 : 10 ∣ B)
    (ha : a % 10 = 7) (hb : b % 10 = 8) (hd : d < 10)
    (fine : (3*(a+B*c)*(b+B*d)+2) % (10*B) = 0) :
    d = (9*((3*a*b+2)/B+4*c)) % 10
```

- `first_digit` · line 790 · unverified · axioms unavailable

```lean
lemma first_digit {s : List ℕ} {d : ℕ} (small : ∀ z ∈ s, z < 10)
    (hd : 0 < d) (he : Nat.ofDigits 10 s % 10 = d) : s.take 1 = [d]
```

- `edge_ok` · line 822 · unverified · axioms unavailable

```lean
theorem edge_ok {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    (k : ℕ) (hk : k ≤ s.length) :
    let p
```

- `edge_mem_next` · line 835 · unverified · axioms unavailable

```lean
theorem edge_mem_next {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    {k : ℕ} (positive : 0 < k) (hk : k < s.length) :
    edge s (k+1) ∈ next (10^k) (edge s k)
```

- `edge_mem` · line 875 · unverified · axioms unavailable

```lean
theorem edge_mem {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length)) :
    ∀ j, j+1 ≤ s.length → edge s (j+1) ∈ frontier j
```

- `alive_of_solution` · line 898 · unverified · axioms unavailable

```lean
theorem alive_of_solution {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    (fuel k : ℕ) (hk : 0 < k) (len : k ≤ s.length) :
    alive fuel (10^k) (edge s k) = true
```

- `pure_of_certificate` · line 927 · unverified · axioms unavailable

```lean
theorem pure_of_certificate {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    (j r fuel : ℕ) (len : j+1 ≤ s.length)
    (cert : ∀ p ∈ frontier j, pureBlocks r p.u p.v = false →
      alive fuel (10^(j+1)) p = false) :
    pureBlocks r (edge s (j+1)).u (edge s (j+1)).v = true
```

- `runSteps_add` · line 955 · unverified · axioms unavailable

```lean
theorem runSteps_add (a b : ℕ) (f : Option Frame) :
    runSteps (a+b) f = runSteps b (runSteps a f)
```

- `pure_of_run` · line 964 · unverified · axioms unavailable

```lean
theorem pure_of_run {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    (j r fuel k : ℕ) (len : j+1 ≤ s.length)
    (check : runSteps fuel (some (badFrame j r)) = some ⟨k, []⟩) :
    pureBlocks r (edge s (j+1)).u (edge s (j+1)).v = true
```

- `denominator_bound` · line 1039 · unverified · axioms unavailable

```lean
theorem denominator_bound {center scale bound num den : ℤ} {e : Interval}
    (check : separated center scale bound e = true)
    (pos : 0 < den) (scalePos : 0 < scale)
    (lo : (center-2)*den ≤ scale*num) (hi : scale*num ≤ (center+2)*den) :
    bound ≤ den
```

- `two_ends_ratio` · line 1072 · unverified · axioms unavailable

```lean
theorem two_ends_ratio {q p x u z a b sign : ℤ}
    (hp : 1 ≤ p) (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b)
    (sg : sign = 1 ∨ sign = -1)
    (low : x ≡ z [ZMOD q]) (left : u*p ≤ x) (right : x < (u+1)*p)
    (ratio : b*x = a*(q*p-sign)) :
    ∃ t : ℤ, (q*z+sign*u-2)*b ≤ q^2*t ∧ q^2*t ≤ (q*z+sign*u+2)*b
```

- `pairChecks_sound` · line 1104 · unverified · axioms unavailable

```lean
theorem pairChecks_sound {q p x a b bound sign : ℤ} {u z : ℕ}
    (checked : pairChecks q bound u z = true)
    (qpos : 0 < q) (ppos : 1 ≤ p)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) (sg : sign = 1 ∨ sign = -1)
    (low : x ≡ z [ZMOD q]) (left : u*p ≤ x) (right : x < (u+1)*p)
    (ratio : b*x = a*(q*p-sign)) : bound ≤ b
```

- `denominator_from_edges` · line 1115 · unverified · axioms unavailable

```lean
theorem denominator_from_edges {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    {j : ℕ} (len : j+1 ≤ s.length) {bound : ℤ}
    (check : (frontier j).all (edgeChecks (10^(j+1)) bound) = true)
    (x a b sign : ℤ)
    (orientation : x = (Nat.ofDigits 10 s : ℕ) ∨ x = (Nat.ofDigits 10 s.reverse : ℕ))
    (hb : 0 < b) (ha : 0 ≤ a) (sg : sign = 1 ∨ sign = -1)
    (ratio : b*x = a*(10^s.length-sign)) : bound ≤ b
```

- `denominatorCheck48` · line 1234 · unverified · axioms unavailable

```lean
theorem denominatorCheck48 : (frontier 47).all (edgeChecks (10^48) (10^46)) = true
```

- `pure48` · line 1243 · unverified · axioms unavailable

```lean
theorem pure48 {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (prod : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    (len : 48 ≤ s.length) :
    pureBlocks 8 (edge s 48).u (edge s 48).v = true
```

- `denominator48` · line 1252 · unverified · axioms unavailable

```lean
theorem denominator48 {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (prod : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    (len : 48 ≤ s.length) (x a b sign : ℤ)
    (orientation : x = (Nat.ofDigits 10 s : ℕ) ∨ x = (Nat.ofDigits 10 s.reverse : ℕ))
    (hb : 0 < b) (ha : 0 ≤ a) (sg : sign = 1 ∨ sign = -1)
    (ratio : b*x = a*(10^s.length-sign)) : 10^46 ≤ b
```

### [`Farey180.lean`](lean/unverified/Farey180.lean)

**unverified (not standalone, imports `FastRatio.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'FastRatio'

- `denominator180` · line 25 · unverified · axioms unavailable

```lean
theorem denominator180 {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (prod : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    (len : 180 ≤ s.length) (x a b sign : ℤ)
    (orientation : x = (Nat.ofDigits 10 s : ℕ) ∨ x = (Nat.ofDigits 10 s.reverse : ℕ))
    (hb : 0 < b) (ha : 0 ≤ a) (sg : sign = 1 ∨ sign = -1)
    (ratio : b*x = a*(10^s.length-sign)) : 10^177 ≤ b
```

### [`FastRatio.lean`](lean/unverified/FastRatio.lean)

**unverified (not standalone, imports `Ratio.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Ratio'

- `testFour_mem` · line 19 · unverified · axioms unavailable

```lean
theorem testFour_mem {q M : ℤ} {es : List Edge} {ws : List Four}
    (h : testFourList q M es ws = true) {p : Edge} (hp : p ∈ es) : ∃ w, testFour q M p w = true
```

- `single_witness` · line 32 · unverified · axioms unavailable

```lean
theorem single_witness {q p x a b bound sign : ℤ} {u z : ℕ} {s t : Interval}
    (plus : separated (q*z+u) (q^2) bound s = true)
    (minus : separated (q*z-u) (q^2) bound t = true)
    (qpos : 0 < q) (ppos : 1 ≤ p)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) (sg : sign = 1 ∨ sign = -1)
    (low : x ≡ z [ZMOD q]) (left : u*p ≤ x) (right : x < (u+1)*p)
    (ratio : b*x = a*(q*p-sign)) : bound ≤ b
```

- `denominator_from_witnesses` · line 45 · unverified · axioms unavailable

```lean
theorem denominator_from_witnesses {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    {j : ℕ} (len : j+1 ≤ s.length) {bound : ℤ}
    {ws : List Four} (check : testFourList (10^(j+1)) bound (frontier j) ws = true)
    (x a b sign : ℤ)
    (orientation : x = (Nat.ofDigits 10 s : ℕ) ∨ x = (Nat.ofDigits 10 s.reverse : ℕ))
    (hb : 0 < b) (ha : 0 ≤ a) (sg : sign = 1 ∨ sign = -1)
    (ratio : b*x = a*(10^s.length-sign)) : bound ≤ b
```

### [`FullOrder.lean`](lean/unverified/FullOrder.lean)

**unverified (not standalone, imports `Order.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Order'

- `linear_period_gcd` · line 4 · unverified · axioms unavailable

```lean
private theorem linear_period_gcd {M x : ℤ} {a b : ℕ}
    (ha : M ∣ ((10:ℤ)^a-1)*x) (hb : M ∣ ((10:ℤ)^b-1)*x) :
    M ∣ ((10:ℤ)^(a.gcd b)-1)*x
```

- `no_half_period` · line 18 · unverified · axioms unavailable

```lean
private theorem no_half_period {s : List ℕ} (ok : ∀ d ∈ s, d < 10)
    (unit : value s % 10 ≠ 0) (pos : 0 < s.length) :
    ¬ ((10 : ℤ)^s.length+1 ∣ (10^s.length-1)*value s)
```

- `no_proper_divisor_period` · line 39 · unverified · axioms unavailable

```lean
private theorem no_proper_divisor_period {s : List ℕ} (ok : ∀ d ∈ s, d < 10)
    (unit : value s % 10 ≠ 0) (leng : 6 ≤ s.length)
    (prod : 3*value s*value s.reverse+2 = 2*10^(2*s.length))
    {k : ℕ} (kp : 0 < k) (lt : k < 2*s.length) (div : k ∣ 2*s.length) :
    ¬ ((10 : ℤ)^s.length+1 ∣ (10^k-1)*value s)
```

- `plus_full_period` · line 74 · unverified · axioms unavailable

```lean
theorem plus_full_period {s : List ℕ} (ok : ∀ d ∈ s, d < 10)
    (unit : value s % 10 ≠ 0) (leng : 6 ≤ s.length)
    (prod : 3*value s*value s.reverse+2 = 2*10^(2*s.length))
    {k : ℕ} (kp : 0 < k) (lt : k < 2*s.length) :
    ¬ ((10 : ℤ)^s.length+1 ∣ (10^k-1)*value s)
```

### [`Lift.lean`](lean/unverified/Lift.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `poly_radix_injective` · line 7 · unverified · axioms unavailable

```lean
theorem poly_radix_injective {f : ℤ[X]} {q : ℤ} (qp : 1 < q)
    (bound : ∀ i, |f.coeff i| < q) (zero : f.eval q = 0) : f = 0
```

- `equal_factor_abs` · line 27 · unverified · axioms unavailable

```lean
private theorem equal_factor_abs {a b c d : ℤ} (prod : |a| * |b|=|c| * |d|)
    (apos : a ≠ 0) (bpos : b ≠ 0) (ca : c ∣ a) (db : d ∣ b) : |c|=|a|
```

- `geometric_factor_ends` · line 39 · unverified · axioms unavailable

```lean
theorem geometric_factor_ends {u v : ℤ[X]} {c : ℤ} {m : ℕ} (mp : 0 < m) (cp : c ≠ 0)
    (fact : u*v=C c*(X^m-1)) : |u.coeff 0|=|u.leadingCoeff|
```

- `bounded_factor_ends` · line 60 · unverified · axioms unavailable

```lean
theorem bounded_factor_ends {u v : ℤ[X]} {c q : ℤ} {m : ℕ} (mp : 0 < m) (cp : c ≠ 0)
    (qp : 1 < q) (bound : ∀ i, |(u*v-C c*(X^m-1)).coeff i| < q)
    (product : u.eval q*v.eval q=c*(q^m-1)) : |u.coeff 0|=|u.leadingCoeff|
```

### [`Local.lean`](lean/unverified/Local.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `lift_divisor` · line 5 · unverified · axioms unavailable

```lean
theorem lift_divisor {m : ℕ} {z : ℤ} (base : (m:ℤ) ∣ z-1) (k : ℕ) :
    (m:ℤ)^(k+1) ∣ z^(m^k)-1
```

- `raise_divisor` · line 19 · unverified · axioms unavailable

```lean
private theorem raise_divisor {z D : ℤ} {k : ℕ} (h : D ∣ z^k-1) (v : ℕ) :
    D ∣ z^(k*v)-1
```

- `odd_lift` · line 26 · unverified · axioms unavailable

```lean
theorem odd_lift {T : ℕ} (tp : 1 ≤ T) (ev : Even T) (n : ℕ) :
    ∃ h : ℕ, Odd h ∧ (T-1:ℤ)^(n+1) ∣ (T:ℤ)^h-1 ∧ (T+1:ℤ)^(n+1) ∣ (T:ℤ)^h+1
```

- `geometric_interval` · line 48 · unverified · axioms unavailable

```lean
theorem geometric_interval {z r lo hi : ℝ} (zl : hi ≤ z) (pos : 0 < lo)
    (bounds : lo < hi) (rpos : 0 < r) (rlt : r < 1) (step : lo < hi*r) :
    ∃ p : ℕ, lo < z*r^p ∧ z*r^p < hi
```

### [`Look.lean`](lean/unverified/Look.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

No named theorems or lemmas found.

### [`Order.lean`](lean/unverified/Order.lean)

**unverified (not standalone, imports `Plus.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Plus'

- `alternating_factor` · line 4 · unverified · axioms unavailable

```lean
private theorem alternating_factor {T : ℤ} (j : ℕ) :
    T^(2*j+1)+1 = (T+1)*(1+(T-1)*T*∑ i ∈ Finset.range j, (T^2)^i)
```

- `alternating_dvd` · line 12 · unverified · axioms unavailable

```lean
private theorem alternating_dvd {T z : ℤ} (ht : 0 < T) (j : ℕ)
    (h : T^(2*j+1)+1 ∣ (T^2-1)*z) :
    (1+(T-1)*T*∑ i ∈ Finset.range j, (T^2)^i) ∣ z
```

- `no_odd_quotient_period` · line 31 · unverified · axioms unavailable

```lean
theorem no_odd_quotient_period {s : List ℕ} (ok : ∀ d ∈ s, d < 10)
    (unit : value s % 10 ≠ 0) (leng : 6 ≤ s.length)
    (prod : 3*value s*value s.reverse+2 = 2*10^(2*s.length))
    {r j : ℕ} (hr : 0 < r) (hj : 0 < j) (decomp : s.length = r*(2*j+1)) :
    ¬ ((10 : ℤ)^s.length+1 ∣ (10^(2*r)-1)*value s)
```

### [`Plus.lean`](lean/unverified/Plus.lean)

**unverified (not standalone, imports `Cyclic.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Cyclic'

- `value_nonneg` · line 4 · unverified · axioms unavailable

```lean
theorem value_nonneg (s : List ℕ) : 0 ≤ value s
```

- `value_lt_pow` · line 6 · unverified · axioms unavailable

```lean
theorem value_lt_pow {s : List ℕ} (ok : ∀ d ∈ s, d < 10) : value s < (10 : ℤ)^s.length
```

- `reverse_rotation_dvd` · line 11 · unverified · axioms unavailable

```lean
theorem reverse_rotation_dvd {s : List ℕ} {k : ℕ} (hk : k ≤ s.length)
    (ok : ∀ d ∈ s, d < 10) (low : 0 < value s) (high : value s < (10 : ℤ)^s.length-1)
    (dvd : (10 : ℤ)^s.length-1 ∣ (10^k-1)*value s) :
    (10 : ℤ)^s.length-1 ∣ (10^k-1)*value s.reverse
```

- `value_nines` · line 49 · unverified · axioms unavailable

```lean
theorem value_nines {s : List ℕ} (ok : ∀ d ∈ s, d < 10) :
    value (nines s) = (10 : ℤ)^s.length-1-value s
```

- `nines_reverse` · line 61 · unverified · axioms unavailable

```lean
theorem nines_reverse (s : List ℕ) : (nines s).reverse = nines s.reverse
```

- `nines_ok` · line 64 · unverified · axioms unavailable

```lean
theorem nines_ok {s : List ℕ} : ∀ d ∈ nines s, d < 10
```

- `value_cons` · line 69 · unverified · axioms unavailable

```lean
private theorem value_cons (d : ℕ) (s : List ℕ) : value (d::s) = d+10*value s
```

- `value_reverse_cons` · line 72 · unverified · axioms unavailable

```lean
private theorem value_reverse_cons (d : ℕ) (s : List ℕ) :
    value (d::s).reverse = value s.reverse + 10^s.length*d
```

- `plus_period_transfer` · line 78 · unverified · axioms unavailable

```lean
theorem plus_period_transfer {s : List ℕ} (ok : ∀ d ∈ s, d < 10)
    (unit : value s % 10 ≠ 0)
    {k : ℕ} (hk : k ≤ 2*s.length)
    (dvd : (10 : ℤ)^s.length+1 ∣ (10^k-1)*value s) :
    (10 : ℤ)^s.length+1 ∣ (10^k-1)*(10*value s.reverse+11)
```

- `plus_factor_bound` · line 162 · unverified · axioms unavailable

```lean
theorem plus_factor_bound {Q F g x y : ℤ} (hf : 0 < F) (hg : 0 < g)
    (factor : Q+1 = g*F) (pos : 0 < x) (lt : x < Q+1)
    (prod : 3*x*y+2 = 2*Q^2) (dx : F ∣ x) (dy : F ∣ 10*y+11) :
    F < 40*g
```

### [`Probe.lean`](lean/unverified/Probe.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

No named theorems or lemmas found.

### [`Ratio.lean`](lean/unverified/Ratio.lean)

**unverified (not standalone, imports `front.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'front'

- `denominator_bound` · line 31 · unverified · axioms unavailable

```lean
theorem denominator_bound {center scale bound num den : ℤ} {e : Interval}
    (check : separated center scale bound e = true)
    (pos : 0 < den) (scalePos : 0 < scale)
    (lo : (center-2)*den ≤ scale*num) (hi : scale*num ≤ (center+2)*den) :
    bound ≤ den
```

- `two_ends_ratio` · line 64 · unverified · axioms unavailable

```lean
theorem two_ends_ratio {q p x u z a b sign : ℤ}
    (hp : 1 ≤ p) (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b)
    (sg : sign = 1 ∨ sign = -1)
    (low : x ≡ z [ZMOD q]) (left : u*p ≤ x) (right : x < (u+1)*p)
    (ratio : b*x = a*(q*p-sign)) :
    ∃ t : ℤ, (q*z+sign*u-2)*b ≤ q^2*t ∧ q^2*t ≤ (q*z+sign*u+2)*b
```

- `pairChecks_sound` · line 96 · unverified · axioms unavailable

```lean
theorem pairChecks_sound {q p x a b bound sign : ℤ} {u z : ℕ}
    (checked : pairChecks q bound u z = true)
    (qpos : 0 < q) (ppos : 1 ≤ p)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) (sg : sign = 1 ∨ sign = -1)
    (low : x ≡ z [ZMOD q]) (left : u*p ≤ x) (right : x < (u+1)*p)
    (ratio : b*x = a*(q*p-sign)) : bound ≤ b
```

- `denominator_from_edges` · line 107 · unverified · axioms unavailable

```lean
theorem denominator_from_edges {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    {j : ℕ} (len : j+1 ≤ s.length) {bound : ℤ}
    (check : (frontier j).all (edgeChecks (10^(j+1)) bound) = true)
    (x a b sign : ℤ)
    (orientation : x = (Nat.ofDigits 10 s : ℕ) ∨ x = (Nat.ofDigits 10 s.reverse : ℕ))
    (hb : 0 < b) (ha : 0 ≤ a) (sg : sign = 1 ∨ sign = -1)
    (ratio : b*x = a*(10^s.length-sign)) : bound ≤ b
```

### [`RatioCert.lean`](lean/unverified/RatioCert.lean)

**unverified (not standalone, imports `Ratio.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Ratio'

- `denominatorCheck120` · line 5 · unverified · axioms unavailable

```lean
theorem denominatorCheck120 : (frontier 119).all (edgeChecks (10^120) (10^118)) = true
```

### [`Reflect.lean`](lean/unverified/Reflect.lean)

**unverified (not standalone, imports `front.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'front'

No named theorems or lemmas found.

### [`Reflect120.lean`](lean/unverified/Reflect120.lean)

**unverified (not standalone, imports `front.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'front'

No named theorems or lemmas found.

### [`Third.lean`](lean/unverified/Third.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `no_three_completions` · line 6 · unverified · axioms unavailable

```lean
theorem no_three_completions {q x₁ x₂ x₃ y₁ y₂ y₃ a b c d : ℤ}
    (qpos : 0 < q) (ap : 0 < a) (bp : 0 < b) (width : a+b < q)
    (xlarge : q^3 ≤ 2*x₂) (ypos : 0 < y₁) (ysmall : y₁ < q^3)
    (cop : IsCoprime q (x₂*x₃))
    (g1 : x₂ = x₁+q*a) (g2 : x₃ = x₂+q*b)
    (g3 : y₁ = y₂+q*c) (g4 : y₂ = y₃+q*d)
    (h12 : x₁*y₁ = x₂*y₂) (h23 : x₂*y₂ = x₃*y₃) : False
```

### [`Trial.lean`](lean/unverified/Trial.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `ends` · line 6 · unverified · axioms unavailable

```lean
lemma ends (s : List ℕ) (small : ∀ x ∈ s, x < 10) (k : ℕ) (hk : k ≤ s.length) :
    let a
```

- `prefix_tests` · line 34 · unverified · axioms unavailable

```lean
lemma prefix_tests (B P x y u v a b : ℕ) (hp : 0 < P) (eqn : 3*x*y+2 = 2*(B*P)^2)
    (hx : u*P ≤ x) (hx' : x < (u+1)*P) (hy : v*P ≤ y) (hy' : y < (v+1)*P)
    (ha : y ≡ a [MOD B]) (hb : x ≡ b [MOD B]) :
    3*u*v < 2*B^2 ∧ 2*B^2 ≤ 3*(u+1)*(v+1) ∧ (3*a*b+2) % B = 0
```

- `prefix_extend` · line 54 · unverified · axioms unavailable

```lean
lemma prefix_extend (s : List ℕ) (k : ℕ) (hk : k < s.length) :
    Nat.ofDigits 10 (s.take (k+1)).reverse = 10*Nat.ofDigits 10 (s.take k).reverse + s[k] ∧
    Nat.ofDigits 10 (s.take (k+1)) = Nat.ofDigits 10 (s.take k) + 10^k*s[k]
```

- `forced_digit` · line 64 · unverified · axioms unavailable

```lean
lemma forced_digit {B a b c d : ℕ} (hB : 0 < B) (h10 : 10 ∣ B)
    (ha : a % 10 = 7) (hb : b % 10 = 8) (hd : d < 10)
    (fine : (3*(a+B*c)*(b+B*d)+2) % (10*B) = 0) :
    d = (9*((3*a*b+2)/B+4*c)) % 10
```

- `first_digit` · line 94 · unverified · axioms unavailable

```lean
lemma first_digit {s : List ℕ} {d : ℕ} (small : ∀ z ∈ s, z < 10)
    (hd : 0 < d) (he : Nat.ofDigits 10 s % 10 = d) : s.take 1 = [d]
```

- `edge_ok` · line 126 · unverified · axioms unavailable

```lean
theorem edge_ok {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    (k : ℕ) (hk : k ≤ s.length) :
    let p
```

- `edge_mem_next` · line 139 · unverified · axioms unavailable

```lean
theorem edge_mem_next {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    {k : ℕ} (positive : 0 < k) (hk : k < s.length) :
    edge s (k+1) ∈ next (10^k) (edge s k)
```

- `edge_mem` · line 179 · unverified · axioms unavailable

```lean
theorem edge_mem {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length)) :
    ∀ j, j+1 ≤ s.length → edge s (j+1) ∈ frontier j
```

- `alive_of_solution` · line 202 · unverified · axioms unavailable

```lean
theorem alive_of_solution {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    (fuel k : ℕ) (hk : 0 < k) (len : k ≤ s.length) :
    alive fuel (10^k) (edge s k) = true
```

- `pure_of_certificate` · line 231 · unverified · axioms unavailable

```lean
theorem pure_of_certificate {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    (j r fuel : ℕ) (len : j+1 ≤ s.length)
    (cert : ∀ p ∈ frontier j, pureBlocks r p.u p.v = false →
      alive fuel (10^(j+1)) p = false) :
    pureBlocks r (edge s (j+1)).u (edge s (j+1)).v = true
```

- `finite_purity24` · line 249 · unverified · axioms unavailable

```lean
theorem finite_purity24 : (frontier 23).all (fun p => pureBlocks 4 p.u p.v ||
    !(alive 68 (10^24) p)) = true
```

### [`front.lean`](lean/unverified/front.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `ends` · line 6 · unverified · axioms unavailable

```lean
lemma ends (s : List ℕ) (small : ∀ x ∈ s, x < 10) (k : ℕ) (hk : k ≤ s.length) :
    let a
```

- `prefix_tests` · line 34 · unverified · axioms unavailable

```lean
lemma prefix_tests (B P x y u v a b : ℕ) (hp : 0 < P) (eqn : 3*x*y+2 = 2*(B*P)^2)
    (hx : u*P ≤ x) (hx' : x < (u+1)*P) (hy : v*P ≤ y) (hy' : y < (v+1)*P)
    (ha : y ≡ a [MOD B]) (hb : x ≡ b [MOD B]) :
    3*u*v < 2*B^2 ∧ 2*B^2 ≤ 3*(u+1)*(v+1) ∧ (3*a*b+2) % B = 0
```

- `prefix_extend` · line 54 · unverified · axioms unavailable

```lean
lemma prefix_extend (s : List ℕ) (k : ℕ) (hk : k < s.length) :
    Nat.ofDigits 10 (s.take (k+1)).reverse = 10*Nat.ofDigits 10 (s.take k).reverse + s[k] ∧
    Nat.ofDigits 10 (s.take (k+1)) = Nat.ofDigits 10 (s.take k) + 10^k*s[k]
```

- `forced_digit` · line 64 · unverified · axioms unavailable

```lean
lemma forced_digit {B a b c d : ℕ} (hB : 0 < B) (h10 : 10 ∣ B)
    (ha : a % 10 = 7) (hb : b % 10 = 8) (hd : d < 10)
    (fine : (3*(a+B*c)*(b+B*d)+2) % (10*B) = 0) :
    d = (9*((3*a*b+2)/B+4*c)) % 10
```

- `first_digit` · line 94 · unverified · axioms unavailable

```lean
lemma first_digit {s : List ℕ} {d : ℕ} (small : ∀ z ∈ s, z < 10)
    (hd : 0 < d) (he : Nat.ofDigits 10 s % 10 = d) : s.take 1 = [d]
```

- `edge_ok` · line 126 · unverified · axioms unavailable

```lean
theorem edge_ok {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    (k : ℕ) (hk : k ≤ s.length) :
    let p
```

- `edge_mem_next` · line 139 · unverified · axioms unavailable

```lean
theorem edge_mem_next {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    {k : ℕ} (positive : 0 < k) (hk : k < s.length) :
    edge s (k+1) ∈ next (10^k) (edge s k)
```

- `edge_mem` · line 179 · unverified · axioms unavailable

```lean
theorem edge_mem {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length)) :
    ∀ j, j+1 ≤ s.length → edge s (j+1) ∈ frontier j
```

- `alive_of_solution` · line 202 · unverified · axioms unavailable

```lean
theorem alive_of_solution {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    (fuel k : ℕ) (hk : 0 < k) (len : k ≤ s.length) :
    alive fuel (10^k) (edge s k) = true
```

- `pure_of_certificate` · line 231 · unverified · axioms unavailable

```lean
theorem pure_of_certificate {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    (j r fuel : ℕ) (len : j+1 ≤ s.length)
    (cert : ∀ p ∈ frontier j, pureBlocks r p.u p.v = false →
      alive fuel (10^(j+1)) p = false) :
    pureBlocks r (edge s (j+1)).u (edge s (j+1)).v = true
```

- `runSteps_add` · line 259 · unverified · axioms unavailable

```lean
theorem runSteps_add (a b : ℕ) (f : Option Frame) :
    runSteps (a+b) f = runSteps b (runSteps a f)
```

- `pure_of_run` · line 268 · unverified · axioms unavailable

```lean
theorem pure_of_run {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    (j r fuel k : ℕ) (len : j+1 ≤ s.length)
    (check : runSteps fuel (some (badFrame j r)) = some ⟨k, []⟩) :
    pureBlocks r (edge s (j+1)).u (edge s (j+1)).v = true
```

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `A401895.value_append` · line 8 · verified · axioms `propext`

```lean
A401895.value_append (u v : List ℕ) : A401895.value (u ++ v) = A401895.value u + 10 ^ u.length * A401895.value v
```

- `A401895.rotation_mod` · line 12 · verified · axioms `Quot.sound`, `propext`

```lean
A401895.rotation_mod (a b : List ℕ) :
  A401895.value (b ++ a) ≡ 10 ^ b.length * A401895.value (a ++ b) [ZMOD 10 ^ (a.length + b.length) - 1]
```

- `A401895.rotated_multiple` · line 20 · verified · axioms `Quot.sound`, `propext`

```lean
A401895.rotated_multiple {s t : List ℕ} (h : s ~r t) :
  ∃ m, A401895.value t ≡ m * A401895.value s [ZMOD 10 ^ s.length - 1]
```

- `A401895.product_mod` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.product_mod {s : List ℕ} (h : 3 * A401895.value s * A401895.value s.reverse + 2 = 2 * 10 ^ (2 * s.length)) :
  3 * A401895.value s * A401895.value s.reverse ≡ 0 [ZMOD 10 ^ s.length - 1]
```

- `A401895.rotated_product_mod` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.rotated_product_mod {s u v : List ℕ}
  (hw : 3 * A401895.value s * A401895.value s.reverse + 2 = 2 * 10 ^ (2 * s.length)) (hu : s ~r u)
  (hv : s.reverse ~r v) : 3 * A401895.value u * A401895.value v ≡ 0 [ZMOD 10 ^ s.length - 1]
```

- `A401895.common_block_dvd` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.common_block_dvd {s u v c : List ℕ}
  (hw : 3 * A401895.value s * A401895.value s.reverse + 2 = 2 * 10 ^ (2 * s.length)) (hu : s ~r u ++ c)
  (hv : s ~r v ++ c) :
  10 ^ s.length - 1 ∣ 3 * (A401895.value u - A401895.value v) * (A401895.value u.reverse - A401895.value v.reverse)
```

- `A401895.abs_value_sub_lt` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.abs_value_sub_lt {u v : List ℕ} (hlen : u.length = v.length) (hu : ∀ d ∈ u, d < 10) (hv : ∀ d ∈ v, d < 10) :
  |A401895.value u - A401895.value v| < 10 ^ u.length
```

- `A401895.majority_block_unique` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.majority_block_unique {s u v c : List ℕ} (small : ∀ d ∈ s, d < 10)
  (hw : 3 * A401895.value s * A401895.value s.reverse + 2 = 2 * 10 ^ (2 * s.length)) (hu : s ~r u ++ c)
  (hv : s ~r v ++ c) (large : u.length < c.length) : u = v
```

- `A401895.period_of_fixed_rotation` · line 126 · verified · axioms `Quot.sound`, `propext`

```lean
A401895.period_of_fixed_rotation {s : List ℕ} {k : ℕ} (hk : 0 < k) (hk' : k < s.length) (fix : s.rotate k = s) :
  ∃ p, 0 < p ∧ p < s.length ∧ p ∣ s.length ∧ s.rotate p = s
```

- `A401895.fixed_rotation_dvd` · line 149 · verified · axioms `Quot.sound`, `propext`

```lean
A401895.fixed_rotation_dvd {s : List ℕ} {k : ℕ} (hk : k ≤ s.length) (fix : s.rotate k = s) :
  10 ^ s.length - 1 ∣ (10 ^ k - 1) * A401895.value s
```

- `A401895.reverse_fixed_rotation` · line 162 · verified · axioms `Quot.sound`, `propext`

```lean
A401895.reverse_fixed_rotation {s : List ℕ} {k : ℕ} (hk : k ≤ s.length) (fix : s.rotate k = s) :
  s.reverse.rotate k = s.reverse
```

- `A401895.no_common_geometric_factor` · line 177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.no_common_geometric_factor {B x y : ℤ} {m : ℕ} (hB : 10 ≤ B) (hm : 2 ≤ m) (hx : B ^ m - 1 ∣ (B - 1) * x)
  (hy : B ^ m - 1 ∣ (B - 1) * y) : 3 * x * y + 2 ≠ 2 * (B ^ m) ^ 2
```

- `A401895.no_fixed_rotation` · line 219 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.no_fixed_rotation {s : List ℕ}
  (hw : 3 * A401895.value s * A401895.value s.reverse + 2 = 2 * 10 ^ (2 * s.length)) {k : ℕ} (hk : 0 < k)
  (hk' : k < s.length) : s.rotate k ≠ s
```

- `A401895.injective_majority_suffix` · line 239 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.injective_majority_suffix {s : List ℕ} (small : ∀ d ∈ s, d < 10)
  (hw : 3 * A401895.value s * A401895.value s.reverse + 2 = 2 * 10 ^ (2 * s.length)) {j : ℕ} (hj : 2 * j < s.length) :
  Function.Injective fun i => List.drop j (s.rotate ↑i)
```

- `A401895.sixes_equation_of_digits` · line 269 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.sixes_equation_of_digits (s : List ℕ)
  (h : Nat.digits 10 (Nat.ofDigits 10 s * Nat.ofDigits 10 s.reverse) = List.replicate (2 * s.length) 6) :
  3 * A401895.value s * A401895.value s.reverse + 2 = 2 * 10 ^ (2 * s.length)
```

- `A401895.all_sixes_distinct_substrings` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.all_sixes_distinct_substrings (n : ℕ)
  (h : Nat.digits 10 (n * Nat.ofDigits 10 (Nat.digits 10 n).reverse) = List.replicate (2 * (Nat.digits 10 n).length) 6)
  (j : ℕ) (short : 2 * j < (Nat.digits 10 n).length) :
  Function.Injective fun i => List.drop j ((Nat.digits 10 n).rotate ↑i)
```

- `A401895.value_nonneg` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.value_nonneg (s : List ℕ) : 0 ≤ A401895.value s
```

- `A401895.value_lt_pow` · line 301 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.value_lt_pow {s : List ℕ} (ok : ∀ d ∈ s, d < 10) : A401895.value s < 10 ^ s.length
```

- `A401895.reverse_rotation_dvd` · line 305 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.reverse_rotation_dvd {s : List ℕ} {k : ℕ} (hk : k ≤ s.length) (ok : ∀ d ∈ s, d < 10) (low : 0 < A401895.value s)
  (high : A401895.value s < 10 ^ s.length - 1) (dvd : 10 ^ s.length - 1 ∣ (10 ^ k - 1) * A401895.value s) :
  10 ^ s.length - 1 ∣ (10 ^ k - 1) * A401895.value s.reverse
```

- `A401895.value_nines` · line 344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.value_nines {s : List ℕ} (ok : ∀ d ∈ s, d < 10) :
  A401895.value (A401895.nines s) = 10 ^ s.length - 1 - A401895.value s
```

- `A401895.nines_reverse` · line 356 · verified · axioms `propext`

```lean
A401895.nines_reverse (s : List ℕ) : (A401895.nines s).reverse = A401895.nines s.reverse
```

- `A401895.nines_ok` · line 359 · verified · axioms `Quot.sound`, `propext`

```lean
A401895.nines_ok {s : List ℕ} (d : ℕ) : d ∈ A401895.nines s → d < 10
```

- `A401895.value_cons` · line 364 · verified · axioms `propext`

```lean
A401895.value_cons (d : ℕ) (s : List ℕ) : A401895.value (d :: s) = ↑d + 10 * A401895.value s
```

- `A401895.value_reverse_cons` · line 367 · verified · axioms `propext`

```lean
A401895.value_reverse_cons (d : ℕ) (s : List ℕ) :
  A401895.value (d :: s).reverse = A401895.value s.reverse + 10 ^ s.length * ↑d
```

- `A401895.plus_period_transfer` · line 372 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.plus_period_transfer {s : List ℕ} (ok : ∀ d ∈ s, d < 10) (unit : A401895.value s % 10 ≠ 0) {k : ℕ}
  (hk : k ≤ 2 * s.length) (dvd : 10 ^ s.length + 1 ∣ (10 ^ k - 1) * A401895.value s) :
  10 ^ s.length + 1 ∣ (10 ^ k - 1) * (10 * A401895.value s.reverse + 11)
```

- `A401895.plus_factor_bound` · line 455 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.plus_factor_bound {Q F g x y : ℤ} (hf : 0 < F) (hg : 0 < g) (factor : Q + 1 = g * F) (pos : 0 < x)
  (lt : x < Q + 1) (prod : 3 * x * y + 2 = 2 * Q ^ 2) (dx : F ∣ x) (dy : F ∣ 10 * y + 11) : F < 40 * g
```

- `A401895.alternating_factor` · line 481 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.alternating_factor {T : ℤ} (j : ℕ) :
  T ^ (2 * j + 1) + 1 = (T + 1) * (1 + (T - 1) * T * ∑ i ∈ Finset.range j, (T ^ 2) ^ i)
```

- `A401895.alternating_dvd` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.alternating_dvd {T z : ℤ} (ht : 0 < T) (j : ℕ) (h : T ^ (2 * j + 1) + 1 ∣ (T ^ 2 - 1) * z) :
  1 + (T - 1) * T * ∑ i ∈ Finset.range j, (T ^ 2) ^ i ∣ z
```

- `A401895.no_odd_quotient_period` · line 506 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.no_odd_quotient_period {s : List ℕ} (ok : ∀ d ∈ s, d < 10) (unit : A401895.value s % 10 ≠ 0)
  (leng : 6 ≤ s.length) (prod : 3 * A401895.value s * A401895.value s.reverse + 2 = 2 * 10 ^ (2 * s.length)) {r j : ℕ}
  (hr : 0 < r) (hj : 0 < j) (decomp : s.length = r * (2 * j + 1)) :
  ¬10 ^ s.length + 1 ∣ (10 ^ (2 * r) - 1) * A401895.value s
```

- `A401895.linear_period_gcd` · line 565 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.linear_period_gcd {M x : ℤ} {a b : ℕ} (ha : M ∣ (10 ^ a - 1) * x) (hb : M ∣ (10 ^ b - 1) * x) :
  M ∣ (10 ^ a.gcd b - 1) * x
```

- `A401895.no_half_period` · line 579 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.no_half_period {s : List ℕ} (ok : ∀ d ∈ s, d < 10) (unit : A401895.value s % 10 ≠ 0) (pos : 0 < s.length) :
  ¬10 ^ s.length + 1 ∣ (10 ^ s.length - 1) * A401895.value s
```

- `A401895.no_proper_divisor_period` · line 600 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.no_proper_divisor_period {s : List ℕ} (ok : ∀ d ∈ s, d < 10) (unit : A401895.value s % 10 ≠ 0)
  (leng : 6 ≤ s.length) (prod : 3 * A401895.value s * A401895.value s.reverse + 2 = 2 * 10 ^ (2 * s.length)) {k : ℕ}
  (kp : 0 < k) (lt : k < 2 * s.length) (div : k ∣ 2 * s.length) : ¬10 ^ s.length + 1 ∣ (10 ^ k - 1) * A401895.value s
```

- `A401895.plus_full_period` · line 633 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.plus_full_period {s : List ℕ} (ok : ∀ d ∈ s, d < 10) (unit : A401895.value s % 10 ≠ 0) (leng : 6 ≤ s.length)
  (prod : 3 * A401895.value s * A401895.value s.reverse + 2 = 2 * 10 ^ (2 * s.length)) {k : ℕ} (kp : 0 < k)
  (lt : k < 2 * s.length) : ¬10 ^ s.length + 1 ∣ (10 ^ k - 1) * A401895.value s
```

- `A401895.no_three_completions` · line 651 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.no_three_completions {q x₁ x₂ x₃ y₁ y₂ y₃ a b c d : ℤ} (qpos : 0 < q) (ap : 0 < a) (bp : 0 < b)
  (width : a + b < q) (xlarge : q ^ 3 ≤ 2 * x₂) (ypos : 0 < y₁) (ysmall : y₁ < q ^ 3) (cop : IsCoprime q (x₂ * x₃))
  (g1 : x₂ = x₁ + q * a) (g2 : x₃ = x₂ + q * b) (g3 : y₁ = y₂ + q * c) (g4 : y₂ = y₃ + q * d) (h12 : x₁ * y₁ = x₂ * y₂)
  (h23 : x₂ * y₂ = x₃ * y₃) : False
```

- `A401895.Prefix.ends` · line 702 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.Prefix.ends (s : List ℕ) (small : ∀ x ∈ s, x < 10) (k : ℕ) (hk : k ≤ s.length) :
  have a := Nat.ofDigits 10 (List.take k s);
  have A := Nat.ofDigits 10 (List.take k s).reverse;
  have P := 10 ^ (s.length - k);
  Nat.ofDigits 10 s ≡ a [MOD 10 ^ k] ∧ A * P ≤ Nat.ofDigits 10 s.reverse ∧ Nat.ofDigits 10 s.reverse < (A + 1) * P
```

- `A401895.Prefix.prefix_tests` · line 730 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.Prefix.prefix_tests (B P x y u v a b : ℕ) (hp : 0 < P) (eqn : 3 * x * y + 2 = 2 * (B * P) ^ 2) (hx : u * P ≤ x)
  (hx' : x < (u + 1) * P) (hy : v * P ≤ y) (hy' : y < (v + 1) * P) (ha : y ≡ a [MOD B]) (hb : x ≡ b [MOD B]) :
  3 * u * v < 2 * B ^ 2 ∧ 2 * B ^ 2 ≤ 3 * (u + 1) * (v + 1) ∧ (3 * a * b + 2) % B = 0
```

- `A401895.Prefix.prefix_extend` · line 750 · verified · axioms `propext`

```lean
A401895.Prefix.prefix_extend (s : List ℕ) (k : ℕ) (hk : k < s.length) :
  Nat.ofDigits 10 (List.take (k + 1) s).reverse = 10 * Nat.ofDigits 10 (List.take k s).reverse + s[k] ∧
    Nat.ofDigits 10 (List.take (k + 1) s) = Nat.ofDigits 10 (List.take k s) + 10 ^ k * s[k]
```

- `A401895.Prefix.forced_digit` · line 760 · verified · axioms `Quot.sound`, `propext`

```lean
A401895.Prefix.forced_digit {B a b c d : ℕ} (hB : 0 < B) (h10 : 10 ∣ B) (ha : a % 10 = 7) (hb : b % 10 = 8)
  (hd : d < 10) (fine : (3 * (a + B * c) * (b + B * d) + 2) % (10 * B) = 0) : d = 9 * ((3 * a * b + 2) / B + 4 * c) % 10
```

- `A401895.Prefix.first_digit` · line 790 · verified · axioms `Quot.sound`, `propext`

```lean
A401895.Prefix.first_digit {s : List ℕ} {d : ℕ} (small : ∀ z ∈ s, z < 10) (hd : 0 < d)
  (he : Nat.ofDigits 10 s % 10 = d) : List.take 1 s = [d]
```

- `A401895.Prefix.edge_ok` · line 822 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.Prefix.edge_ok {s : List ℕ} (small : ∀ d ∈ s, d < 10)
  (product : 3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 = 2 * 10 ^ (2 * s.length)) (k : ℕ)
  (hk : k ≤ s.length) :
  have p := A401895.Prefix.edge s k;
  3 * p.u * p.v < 2 * (10 ^ k) ^ 2 ∧ 2 * (10 ^ k) ^ 2 ≤ 3 * (p.u + 1) * (p.v + 1) ∧ (3 * p.a * p.b + 2) % 10 ^ k = 0
```

- `A401895.Prefix.edge_mem_next` · line 835 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.Prefix.edge_mem_next {s : List ℕ} (small : ∀ d ∈ s, d < 10) (h7 : Nat.ofDigits 10 s % 10 = 7)
  (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
  (product : 3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 = 2 * 10 ^ (2 * s.length)) {k : ℕ} (positive : 0 < k)
  (hk : k < s.length) : A401895.Prefix.edge s (k + 1) ∈ A401895.Prefix.next (10 ^ k) (A401895.Prefix.edge s k)
```

- `A401895.Prefix.edge_mem` · line 875 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.Prefix.edge_mem {s : List ℕ} (small : ∀ d ∈ s, d < 10) (h7 : Nat.ofDigits 10 s % 10 = 7)
  (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
  (product : 3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 = 2 * 10 ^ (2 * s.length)) (j : ℕ) :
  j + 1 ≤ s.length → A401895.Prefix.edge s (j + 1) ∈ A401895.Prefix.frontier j
```

- `A401895.Prefix.alive_of_solution` · line 898 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.Prefix.alive_of_solution {s : List ℕ} (small : ∀ d ∈ s, d < 10) (h7 : Nat.ofDigits 10 s % 10 = 7)
  (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
  (product : 3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 = 2 * 10 ^ (2 * s.length)) (fuel k : ℕ) (hk : 0 < k)
  (len : k ≤ s.length) : A401895.Prefix.alive fuel (10 ^ k) (A401895.Prefix.edge s k) = true
```

- `A401895.Prefix.pure_of_certificate` · line 926 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.Prefix.pure_of_certificate {s : List ℕ} (small : ∀ d ∈ s, d < 10) (h7 : Nat.ofDigits 10 s % 10 = 7)
  (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
  (product : 3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 = 2 * 10 ^ (2 * s.length)) (j r fuel : ℕ)
  (len : j + 1 ≤ s.length)
  (cert :
    ∀ p ∈ A401895.Prefix.frontier j,
      A401895.Prefix.pureBlocks r p.u p.v = false → A401895.Prefix.alive fuel (10 ^ (j + 1)) p = false) :
  A401895.Prefix.pureBlocks r (A401895.Prefix.edge s (j + 1)).u (A401895.Prefix.edge s (j + 1)).v = true
```

- `A401895.Prefix.runSteps_add` · line 955 · verified · axioms `propext`

```lean
A401895.Prefix.runSteps_add (a b : ℕ) (f : Option A401895.Prefix.Frame) :
  A401895.Prefix.runSteps (a + b) f = A401895.Prefix.runSteps b (A401895.Prefix.runSteps a f)
```

- `A401895.Prefix.pure_of_run` · line 964 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.Prefix.pure_of_run {s : List ℕ} (small : ∀ d ∈ s, d < 10) (h7 : Nat.ofDigits 10 s % 10 = 7)
  (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
  (product : 3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 = 2 * 10 ^ (2 * s.length)) (j r fuel k : ℕ)
  (len : j + 1 ≤ s.length)
  (check : A401895.Prefix.runSteps fuel (some (A401895.Prefix.badFrame j r)) = some { depth := k, edges := [] }) :
  A401895.Prefix.pureBlocks r (A401895.Prefix.edge s (j + 1)).u (A401895.Prefix.edge s (j + 1)).v = true
```

- `A401895.Prefix.denominator_bound` · line 1039 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.Prefix.denominator_bound {center scale bound num den : ℤ} {e : A401895.Prefix.Interval}
  (check : A401895.Prefix.separated center scale bound e = true) (pos : 0 < den) (scalePos : 0 < scale)
  (lo : (center - 2) * den ≤ scale * num) (hi : scale * num ≤ (center + 2) * den) : bound ≤ den
```

- `A401895.Prefix.two_ends_ratio` · line 1070 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.Prefix.two_ends_ratio {q p x u z a b sign : ℤ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b)
  (sg : sign = 1 ∨ sign = -1) (low : x ≡ z [ZMOD q]) (left : u * p ≤ x) (right : x < (u + 1) * p)
  (ratio : b * x = a * (q * p - sign)) :
  ∃ t, (q * z + sign * u - 2) * b ≤ q ^ 2 * t ∧ q ^ 2 * t ≤ (q * z + sign * u + 2) * b
```

- `A401895.Prefix.pairChecks_sound` · line 1104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.Prefix.pairChecks_sound {q p x a b bound sign : ℤ} {u z : ℕ}
  (checked : A401895.Prefix.pairChecks q bound u z = true) (qpos : 0 < q) (ppos : 1 ≤ p) (ha : 0 ≤ a) (hab : a ≤ b)
  (hb : 0 < b) (sg : sign = 1 ∨ sign = -1) (low : x ≡ ↑z [ZMOD q]) (left : ↑u * p ≤ x) (right : x < (↑u + 1) * p)
  (ratio : b * x = a * (q * p - sign)) : bound ≤ b
```

- `A401895.Prefix.denominator_from_edges` · line 1115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.Prefix.denominator_from_edges {s : List ℕ} (small : ∀ d ∈ s, d < 10) (h7 : Nat.ofDigits 10 s % 10 = 7)
  (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
  (product : 3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 = 2 * 10 ^ (2 * s.length)) {j : ℕ}
  (len : j + 1 ≤ s.length) {bound : ℤ}
  (check : (A401895.Prefix.frontier j).all (A401895.Prefix.edgeChecks (10 ^ (j + 1)) bound) = true) (x a b sign : ℤ)
  (orientation : x = ↑(Nat.ofDigits 10 s) ∨ x = ↑(Nat.ofDigits 10 s.reverse)) (hb : 0 < b) (ha : 0 ≤ a)
  (sg : sign = 1 ∨ sign = -1) (ratio : b * x = a * (10 ^ s.length - sign)) : bound ≤ b
```

- `A401895.Prefix.purityCheck48` · line 1226 · verified · axioms `propext`

```lean
A401895.Prefix.purityCheck48 :
  A401895.Prefix.runSteps 155 (some (A401895.Prefix.badFrame 47 8)) = some { depth := 203, edges := [] }
```

- `A401895.Prefix.prefixChain48_0` · line 1226 · verified · axioms `propext`

```lean
A401895.Prefix.prefixChain48_0 :
  A401895.Prefix.runSteps 0 (some (A401895.Prefix.badFrame 47 8)) = some A401895.Prefix.prefixFrame48_0
```

- `A401895.Prefix.prefixChain48_1` · line 1226 · verified · axioms `propext`

```lean
A401895.Prefix.prefixChain48_1 :
  A401895.Prefix.runSteps 7 (some (A401895.Prefix.badFrame 47 8)) = some A401895.Prefix.prefixFrame48_1
```

- `A401895.Prefix.prefixChain48_2` · line 1226 · verified · axioms `propext`

```lean
A401895.Prefix.prefixChain48_2 :
  A401895.Prefix.runSteps 16 (some (A401895.Prefix.badFrame 47 8)) = some A401895.Prefix.prefixFrame48_2
```

- `A401895.Prefix.prefixChain48_3` · line 1226 · verified · axioms `propext`

```lean
A401895.Prefix.prefixChain48_3 :
  A401895.Prefix.runSteps 28 (some (A401895.Prefix.badFrame 47 8)) = some A401895.Prefix.prefixFrame48_3
```

- `A401895.Prefix.prefixChain48_4` · line 1226 · verified · axioms `propext`

```lean
A401895.Prefix.prefixChain48_4 :
  A401895.Prefix.runSteps 46 (some (A401895.Prefix.badFrame 47 8)) = some A401895.Prefix.prefixFrame48_4
```

- `A401895.Prefix.prefixChain48_5` · line 1226 · verified · axioms `propext`

```lean
A401895.Prefix.prefixChain48_5 :
  A401895.Prefix.runSteps 59 (some (A401895.Prefix.badFrame 47 8)) = some A401895.Prefix.prefixFrame48_5
```

- `A401895.Prefix.prefixChain48_6` · line 1226 · verified · axioms `propext`

```lean
A401895.Prefix.prefixChain48_6 :
  A401895.Prefix.runSteps 74 (some (A401895.Prefix.badFrame 47 8)) = some A401895.Prefix.prefixFrame48_6
```

- `A401895.Prefix.prefixChain48_7` · line 1226 · verified · axioms `propext`

```lean
A401895.Prefix.prefixChain48_7 :
  A401895.Prefix.runSteps 115 (some (A401895.Prefix.badFrame 47 8)) = some A401895.Prefix.prefixFrame48_7
```

- `A401895.Prefix.prefixChain48_8` · line 1226 · verified · axioms `propext`

```lean
A401895.Prefix.prefixChain48_8 :
  A401895.Prefix.runSteps 155 (some (A401895.Prefix.badFrame 47 8)) = some A401895.Prefix.prefixFrame48_8
```

- `A401895.Prefix.prefixStep48_1` · line 1226 · verified · axioms `propext`

```lean
A401895.Prefix.prefixStep48_1 :
  A401895.Prefix.runSteps 7 (some A401895.Prefix.prefixFrame48_0) = some A401895.Prefix.prefixFrame48_1
```

- `A401895.Prefix.prefixStep48_2` · line 1226 · verified · axioms `propext`

```lean
A401895.Prefix.prefixStep48_2 :
  A401895.Prefix.runSteps 9 (some A401895.Prefix.prefixFrame48_1) = some A401895.Prefix.prefixFrame48_2
```

- `A401895.Prefix.prefixStep48_3` · line 1226 · verified · axioms `propext`

```lean
A401895.Prefix.prefixStep48_3 :
  A401895.Prefix.runSteps 12 (some A401895.Prefix.prefixFrame48_2) = some A401895.Prefix.prefixFrame48_3
```

- `A401895.Prefix.prefixStep48_4` · line 1226 · verified · axioms `propext`

```lean
A401895.Prefix.prefixStep48_4 :
  A401895.Prefix.runSteps 18 (some A401895.Prefix.prefixFrame48_3) = some A401895.Prefix.prefixFrame48_4
```

- `A401895.Prefix.prefixStep48_5` · line 1226 · verified · axioms `propext`

```lean
A401895.Prefix.prefixStep48_5 :
  A401895.Prefix.runSteps 13 (some A401895.Prefix.prefixFrame48_4) = some A401895.Prefix.prefixFrame48_5
```

- `A401895.Prefix.prefixStep48_6` · line 1226 · verified · axioms `propext`

```lean
A401895.Prefix.prefixStep48_6 :
  A401895.Prefix.runSteps 15 (some A401895.Prefix.prefixFrame48_5) = some A401895.Prefix.prefixFrame48_6
```

- `A401895.Prefix.prefixStep48_7` · line 1226 · verified · axioms `propext`

```lean
A401895.Prefix.prefixStep48_7 :
  A401895.Prefix.runSteps 41 (some A401895.Prefix.prefixFrame48_6) = some A401895.Prefix.prefixFrame48_7
```

- `A401895.Prefix.prefixStep48_8` · line 1226 · verified · axioms `propext`

```lean
A401895.Prefix.prefixStep48_8 :
  A401895.Prefix.runSteps 40 (some A401895.Prefix.prefixFrame48_7) = some A401895.Prefix.prefixFrame48_8
```

- `A401895.Prefix.denominatorCheck48` · line 1234 · verified · axioms `propext`

```lean
A401895.Prefix.denominatorCheck48 :
  (A401895.Prefix.frontier 47).all (A401895.Prefix.edgeChecks (10 ^ 48) (10 ^ 46)) = true
```

- `A401895.Prefix.pure48` · line 1241 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.Prefix.pure48 {s : List ℕ} (small : ∀ d ∈ s, d < 10) (h7 : Nat.ofDigits 10 s % 10 = 7)
  (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
  (prod : 3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 = 2 * 10 ^ (2 * s.length)) (len : 48 ≤ s.length) :
  A401895.Prefix.pureBlocks 8 (A401895.Prefix.edge s 48).u (A401895.Prefix.edge s 48).v = true
```

- `A401895.Prefix.denominator48` · line 1250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A401895.Prefix.denominator48 {s : List ℕ} (small : ∀ d ∈ s, d < 10) (h7 : Nat.ofDigits 10 s % 10 = 7)
  (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
  (prod : 3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 = 2 * 10 ^ (2 * s.length)) (len : 48 ≤ s.length)
  (x a b sign : ℤ) (orientation : x = ↑(Nat.ofDigits 10 s) ∨ x = ↑(Nat.ofDigits 10 s.reverse)) (hb : 0 < b) (ha : 0 ≤ a)
  (sg : sign = 1 ∨ sign = -1) (ratio : b * x = a * (10 ^ s.length - sign)) : 10 ^ 46 ≤ b
```
