# oeis-a270516

A270516: Number of ordered ways to write n = x^3*(x+1) + y*(y+1)/2 + z*(3z+2), where x and y are nonnegative integers, and z is an integer.

[Left to Solve](https://lefttosolve.com/p/oeis-a270516) · [OEIS A270516](https://oeis.org/A270516)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-14T11:22:11Z
- Time spent · 37 min
- Outcome · capacity → released

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** Unrecorded.

**Dead-end summary.**

No surviving summary.

**Logged details.**

- 2026-12-14T11:22:15Z · released · 37m

**Lean files.** [`Lemmas.lean`](lean/unverified/Lemmas.lean), [`base.lean`](lean/unverified/base.lean), [`large.lean`](lean/unverified/large.lean), [`names.lean`](lean/unverified/names.lean), [`part.lean`](lean/part.lean), [`pre.lean`](lean/unverified/pre.lean), [`Salvage.lean`](lean/Salvage.lean), [`test.lean`](lean/unverified/test.lean), [`try.lean`](lean/unverified/try.lean)

## Lemma index

### [`Lemmas.lean`](lean/unverified/Lemmas.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `z_bounds` · line 37 · unverified · axioms unavailable

```lean
lemma z_bounds (z : ℤ) : z ≤ z * (3 * z + 2) ∧ -z ≤ z * (3 * z + 2)
```

- `cast_R` · line 43 · unverified · axioms unavailable

```lean
lemma cast_R (z : ℤ) : (R z : ℤ) = z * (3 * z + 2)
```

- `mem_reps_iff` · line 47 · unverified · axioms unavailable

```lean
lemma mem_reps_iff (n x y : ℕ) (z : ℤ) :
    (x, y, z) ∈ reps n ↔ n = Q x + T y + R z
```

- `reps_finite` · line 52 · unverified · axioms unavailable

```lean
lemma reps_finite (n : ℕ) : (reps n).Finite
```

- `small_bounds` · line 67 · unverified · axioms unavailable

```lean
lemma small_bounds {n x y : ℕ} {z : ℤ} (hn : n ≤ 78610) (h : (x, y, z) ∈ reps n) :
    x < 17 ∧ y < 397 ∧ -162 ≤ z ∧ z ≤ 162
```

- `certificate` · line 116 · unverified · axioms unavailable

```lean
lemma certificate :
    xm.1 &&& low 78611 = low 78611 ∧
    (xm.2 ||| low 1429) &&& low 78611 = low 78611 ^^^ exceptions
```

- `Valid.congr` · line 127 · unverified · axioms unavailable

```lean
lemma Valid.congr {p : Masks} {n : ℕ} {S U : α → Prop} (h : Valid p n S)
    (e : ∀ a, S a ↔ U a) : Valid p n U
```

- `valid_merge` · line 131 · unverified · axioms unavailable

```lean
lemma valid_merge {p q : Masks} {n : ℕ} {S U : α → Prop}
    (hp : Valid p n S) (hq : Valid q n U) (hd : ∀ a, S a → U a → False) :
    Valid (merge p q) n (fun a => S a ∨ U a)
```

- `valid_collect` · line 149 · unverified · axioms unavailable

```lean
lemma valid_collect {f : ℕ → Masks} {n : ℕ} {S : ℕ → α → Prop}
    (h : ∀ i, Valid (f i) n (S i))
    (hd : ∀ i j a, S i a → S j a → i = j) (k : ℕ) :
    Valid (collect f k) n (fun a => ∃ i < k, S i a)
```

- `valid_zbox` · line 170 · unverified · axioms unavailable

```lean
lemma valid_zbox (r n : ℕ) :
    Valid (zbox r) n (fun z : ℤ => -(r : ℤ) ≤ z ∧ z ≤ (r : ℤ) ∧ n = R z)
```

- `valid_shift` · line 188 · unverified · axioms unavailable

```lean
lemma valid_shift {p : Masks} {S : α → Prop} {v : α → ℕ}
    (h : ∀ m, Valid p m (fun a => S a ∧ m = v a)) (i k n : ℕ) :
    Valid (shift p k) n
      (fun t : ℕ × α => t.1 = i ∧ S t.2 ∧ n = k + v t.2)
```

- `valid_step` · line 207 · unverified · axioms unavailable

```lean
lemma valid_step {p : Masks} {S : α → Prop} {v : α → ℕ}
    (h : ∀ m, Valid p m (fun a => S a ∧ m = v a)) (u : ℕ → ℕ) (k n : ℕ) :
    Valid (collect (fun i => shift p (u i)) k) n
      (fun t : ℕ × α => (t.1 < k ∧ S t.2) ∧ n = u t.1 + v t.2)
```

- `valid_ybox` · line 216 · unverified · axioms unavailable

```lean
lemma valid_ybox (r y n : ℕ) :
    Valid (ybox r y) n (fun t : ℕ × ℤ =>
      (t.1 < y ∧ -(r : ℤ) ≤ t.2 ∧ t.2 ≤ (r : ℤ)) ∧ n = T t.1 + R t.2)
```

- `valid_xm` · line 223 · unverified · axioms unavailable

```lean
lemma valid_xm (n : ℕ) (hn : n ≤ 78610) :
    Valid xm n (fun t => t ∈ reps n)
```

- `bit_listed` · line 237 · unverified · axioms unavailable

```lean
lemma bit_listed (n : ℕ) : exceptions.testBit n = true ↔ n ∈ listed
```

- `listed_bounds` · line 243 · unverified · axioms unavailable

```lean
lemma listed_bounds {n : ℕ} (h : n ∈ listed) : 1428 < n ∧ n ≤ 78610
```

- `bit_low` · line 247 · unverified · axioms unavailable

```lean
lemma bit_low (k n : ℕ) : (low k).testBit n = decide (n < k)
```

- `pos_small` · line 250 · unverified · axioms unavailable

```lean
lemma pos_small {n : ℕ} (hn : n ≤ 78610) : 0 < a n
```

- `unique_small` · line 256 · unverified · axioms unavailable

```lean
lemma unique_small {n : ℕ} (hl : 1428 < n) (hu : n ≤ 78610) :
    a n = 1 ↔ n ∈ listed
```

- `reduce_to_tail` · line 270 · unverified · axioms unavailable

```lean
lemma reduce_to_tail (ht : ∀ n : ℕ, 78610 < n → 1 < a n) :
    (∀ n : ℕ, 0 < a n) ∧ {n : ℕ | 1428 < n ∧ a n = 1} = listed
```

- `short_pair` · line 288 · unverified · axioms unavailable

```lean
lemma short_pair (m : ℕ) (hm : 0 < m) (t : ℤ) :
    ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧ u ≡ t * v [ZMOD (m : ℤ)] ∧
      u ^ 2 ≤ ((Nat.sqrt (2*m) : ℕ) : ℤ) ^ 2 ∧
      (2*v) ^ 2 ≤ ((Nat.sqrt (2*m) : ℕ) : ℤ) ^ 2
```

- `sq_mod_four` · line 327 · unverified · axioms unavailable

```lean
lemma sq_mod_four (u : ℤ) : u^2 % 4 = 0 ∨ u^2 % 4 = 1
```

- `sq_mod_three` · line 333 · unverified · axioms unavailable

```lean
lemma sq_mod_three (u : ℤ) : u^2 % 3 = 0 ∧ u % 3 = 0 ∨ u^2 % 3 = 1 ∧ u % 3 ≠ 0
```

- `sq_mod_eight` · line 339 · unverified · axioms unavailable

```lean
lemma sq_mod_eight (u : ℤ) :
    u^2 % 8 = 1 ∧ u % 2 = 1 ∨ (u^2 % 8 = 0 ∨ u^2 % 8 = 4) ∧ u % 2 = 0
```

- `small_norm` · line 346 · unverified · axioms unavailable

```lean
lemma small_norm (m : ℕ) (hm : m % 24 = 11) (t : ℤ) (ht : (m : ℤ) ∣ t^2 + 6) :
    ∃ u v : ℤ, u ≡ t*v [ZMOD (m : ℤ)] ∧ (m : ℤ) ∣ u^2 + 6*v^2 ∧ 0 < u^2 + 6*v^2 ∧ u^2 + 6*v^2 < 5*m
```

- `linked_form` · line 362 · unverified · axioms unavailable

```lean
lemma linked_form (m : ℕ) (hm : m % 24 = 11) {t : ℤ} (ht : (m : ℤ) ∣ t^2 + 6) :
    ∃ a b : ℤ, (m : ℤ) = 2*a^2 + 3*b^2 ∧ (m : ℤ) ∣ 2*a-t*b
```

- `form_of_root` · line 393 · unverified · axioms unavailable

```lean
lemma form_of_root (m : ℕ) (hm : m % 24 = 11) {t : ℤ} (ht : (m : ℤ) ∣ t^2 + 6) :
    ∃ a b : ℤ, (m : ℤ) = 2*a^2 + 3*b^2
```

- `twice_T` · line 398 · unverified · axioms unavailable

```lean
lemma twice_T (y : ℕ) : 2 * (T y : ℤ) = (y : ℤ) * (y+1)
```

- `completion` · line 403 · unverified · axioms unavailable

```lean
lemma completion (r y : ℕ) (z : ℤ) :
    r = T y + R z ↔ 24*(r : ℤ) + 11 = 2*(2*(3*z+1))^2 + 3*(2*(y : ℤ)+1)^2
```

- `normalize_form` · line 408 · unverified · axioms unavailable

```lean
lemma normalize_form {r : ℕ} {a b : ℤ}
    (he : 24*(r : ℤ) + 11 = 2*a^2 + 3*b^2) : ∃ y z, r = T y + R z ∧ b.natAbs = 2*y+1
```

- `form_to_pair` · line 428 · unverified · axioms unavailable

```lean
lemma form_to_pair {r : ℕ} {a b : ℤ}
    (he : 24*(r : ℤ) + 11 = 2*a^2 + 3*b^2) : ∃ y z, r = T y + R z
```

- `mod_of_square_factor` · line 435 · unverified · axioms unavailable

```lean
lemma mod_of_square_factor {m s : ℕ} {d : ℤ} (hm : m % 24 = 11)
    (hd : (m : ℤ) = d^2*s) : s % 24 = 11
```

- `pair_of_good` · line 458 · unverified · axioms unavailable

```lean
lemma pair_of_good {r : ℕ} (h : Good (24*r+11)) : ∃ y z, r = T y + R z
```

- `primitive_form` · line 466 · unverified · axioms unavailable

```lean
lemma primitive_form {m : ℕ} {a b : ℤ} (he : (m : ℤ) = 2*a^2 + 3*b^2) (hb : b % 2 = 1) :
    ∃ (d : ℤ) (s : ℕ) (t A B : ℤ), (m : ℤ) = d^2*s ∧ (s : ℤ) ∣ t^2+6 ∧
      (s : ℤ) = 2*A^2 + 3*B^2 ∧ a = d*A ∧ b = d*B
```

- `good_of_form` · line 497 · unverified · axioms unavailable

```lean
lemma good_of_form {m : ℕ} {a b : ℤ} (he : (m : ℤ) = 2*a^2 + 3*b^2) (hb : b % 2 = 1) :
    Good m
```

- `good_iff` · line 502 · unverified · axioms unavailable

```lean
lemma good_iff (r : ℕ) : Good (24*r+11) ↔ ∃ y z, r = T y + R z
```

- `good_remainder_iff` · line 510 · unverified · axioms unavailable

```lean
lemma good_remainder_iff {n x : ℕ} (h : Q x ≤ n) :
    Good (24*(n-Q x)+11) ↔ ∃ y z, (x,y,z) ∈ reps n
```

- `two_of_good` · line 515 · unverified · axioms unavailable

```lean
lemma two_of_good {n x x' : ℕ} (hx : Q x ≤ n) (hx' : Q x' ≤ n) (hne : x ≠ x')
    (h : Good (24*(n-Q x)+11)) (h' : Good (24*(n-Q x')+11)) : 1 < a n
```

- `good_of_root` · line 522 · unverified · axioms unavailable

```lean
lemma good_of_root (m : ℕ) (t : ℤ) (h : (m : ℤ) ∣ t^2+6) : Good m
```

- `jacobi_eleven` · line 525 · unverified · axioms unavailable

```lean
lemma jacobi_eleven {m : ℕ} (hm : m % 24 = 11) : jacobiSym (-6) m = 1
```

- `inert_iff` · line 532 · unverified · axioms unavailable

```lean
lemma inert_iff {p : ℕ} (hp : p.Prime) :
    jacobiSym (-6) p = -1 ↔ 12 < p % 24
```

- `square_mod_squarefree` · line 550 · unverified · axioms unavailable

```lean
lemma square_mod_squarefree {s : ℕ} (hs : Squarefree s)
    (h : ∀ p : ℕ, p.Prime → p ∣ s → jacobiSym (-6) p ≠ -1) :
    IsSquare ((-6 : ℤ) : ZMod s)
```

- `small_inert` · line 576 · unverified · axioms unavailable

```lean
lemma small_inert {s p : ℕ} (hs : s % 24 = 11) (hp : p.Prime)
    (hd : p ∣ s) (hj : jacobiSym (-6) p = -1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ s ∧ jacobiSym (-6) q = -1 ∧ q^2 ≤ s
```

- `root_iff_square` · line 590 · unverified · axioms unavailable

```lean
lemma root_iff_square (s : ℕ) :
    (∃ t : ℤ, (s : ℤ) ∣ t^2+6) ↔ IsSquare ((-6 : ℤ) : ZMod s)
```

- `factor_parity` · line 604 · unverified · axioms unavailable

```lean
lemma factor_parity {m d s : ℕ} (hm : m ≠ 0) (he : m = d^2*s) (p : ℕ) :
    Even (m.factorization p) ↔ Even (s.factorization p)
```

- `Good.even` · line 612 · unverified · axioms unavailable

```lean
lemma Good.even {m p : ℕ} (h : Good m) (hm : m ≠ 0) (hp : p.Prime)
    (hi : 12 < p % 24) : Even (m.factorization p)
```

- `good_sieve_iff` · line 627 · unverified · axioms unavailable

```lean
lemma good_sieve_iff {m : ℕ} (hm : m % 24 = 11) :
    Good m ↔ ∀ p : ℕ, p.Prime → 12 < p % 24 → p^2 ≤ m → Even (m.factorization p)
```

- `blocked_at` · line 647 · unverified · axioms unavailable

```lean
lemma blocked_at {n x p : ℕ} (hp : p.Prime) (hb : 23 < p) (hc : p ≡ 13 [MOD 24])
    (hn : n ≡ Q x + (23*p-11)/24 [MOD p^2]) (hx : Q x ≤ n) :
    ¬ Good (24*(n-Q x)+11)
```

- `blocking_progression` · line 667 · unverified · axioms unavailable

```lean
lemma blocking_progression (k : ℕ) :
    ∃ m r : ℕ, 0 < m ∧ ∀ n, n ≡ r [MOD m] →
      ∀ x < k, Q x ≤ n → ¬ Good (24*(n-Q x)+11)
```

- `no_fixed_cutoff` · line 687 · unverified · axioms unavailable

```lean
lemma no_fixed_cutoff (k B : ℕ) :
    ∃ n > B, ∀ x y z, (x,y,z) ∈ reps n → k ≤ x
```

- `Q_mono` · line 697 · unverified · axioms unavailable

```lean
lemma Q_mono : Monotone Q
```

- `Q_mod` · line 701 · unverified · axioms unavailable

```lean
lemma Q_mod {i j p : ℕ} (h : i ≡ j [MOD p]) : Q i ≡ Q j [MOD p]
```

- `avoid_one` · line 704 · unverified · axioms unavailable

```lean
lemma avoid_one {p n x : ℕ} (hp : p.Prime) (ht : 3 < p)
    (h : x ≡ (if p ∣ 24*n+11 then 1 else 0) [MOD p]) (hx : Q x ≤ n) :
    ¬p ∣ 24*(n-Q x)+11
```

- `avoid_finite` · line 720 · unverified · axioms unavailable

```lean
lemma avoid_finite (n : ℕ) (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime ∧ 12 < p % 24)
    (hn : Q (2 * ∏ p ∈ S, p) ≤ n) :
    ∃ x x' : ℕ, x < x' ∧ Q x' ≤ n ∧
      ∀ p ∈ S, (¬p ∣ 24*(n-Q x)+11) ∧ (¬p ∣ 24*(n-Q x')+11)
```

- `million_certificate` · line 744 · unverified · axioms unavailable

```lean
lemma million_certificate :
    ((box 578 1415 22).2 ||| low 78611) &&& low 1000001 = low 1000001
```

- `two_through_million` · line 748 · unverified · axioms unavailable

```lean
lemma two_through_million {n : ℕ} (hl : 78610 < n) (hu : n ≤ 1000000) : 1 < a n
```

- `Many.count` · line 764 · unverified · axioms unavailable

```lean
lemma Many.count {m k r x : ℕ} (h : Many m k) (hm : m = 24*r+11) :
    k ≤ a (Q x + r)
```

- `rotate_extra` · line 783 · unverified · axioms unavailable

```lean
lemma rotate_extra {m B : ℕ} {a b : ℤ} (hm : 0 < m)
    (he : (m : ℤ) = 2*a^2+3*b^2) (hB : 2*m < 1+6*B^2) :
    ¬ (1+6*B^2 : ℕ) ∣ (4*(B : ℤ)*a+(1-6*(B : ℤ)^2)*b).natAbs
```

- `Many.more` · line 801 · unverified · axioms unavailable

```lean
lemma Many.more {m k B : ℕ} (h : Many m (k+1)) (hm : 0 < m)
    (hB : 2*m < 1+6*B^2) : Many ((1+6*B^2)^2*m) (k+2)
```

- `Many.amplify` · line 831 · unverified · axioms unavailable

```lean
lemma Many.amplify {m : ℕ} (h : Many m 1) (hm : 0 < m)
    {M : ℕ} (hM : 0 < M) (k : ℕ) :
    ∃ l : ℕ, m ≤ l ∧ l ≡ m [MOD M] ∧ Many l (k+1)
```

- `many_prime` · line 846 · unverified · axioms unavailable

```lean
lemma many_prime {p : ℕ} (hp : p.Prime) (hc : p % 24 = 11) : Many p 1
```

- `unit_shift` · line 854 · unverified · axioms unavailable

```lean
lemma unit_shift (n : ℕ) {M : ℕ} (hM : 0 < M) :
    ∃ x r : ℕ, Q x + r ≡ n [MOD M] ∧ Nat.Coprime (24*r+11) (24*M)
```

- `many_in_progression` · line 891 · unverified · axioms unavailable

```lean
lemma many_in_progression (n M B k : ℕ) (hM : 0 < M) :
    ∃ N > B, N ≡ n [MOD M] ∧ k < a N
```

- `linked_coprime` · line 912 · unverified · axioms unavailable

```lean
lemma linked_coprime {s : ℕ} {a b t : ℤ} (hs : s % 24 = 11)
    (ht : (s : ℤ) ∣ t^2+6) (he : (s : ℤ) = 2*a^2+3*b^2) (hl : (s : ℤ) ∣ 2*a-t*b) :
    IsCoprime (s : ℤ) b
```

- `many_of_pair` · line 926 · unverified · axioms unavailable

```lean
lemma many_of_pair {s : ℕ} {a b c e : ℤ} (h : (s : ℤ) = 2*a^2+3*b^2)
    (h' : (s : ℤ) = 2*c^2+3*e^2) (hd : b.natAbs ≠ e.natAbs) : Many s 2
```

- `many_of_two_roots` · line 941 · unverified · axioms unavailable

```lean
lemma many_of_two_roots {s : ℕ} {t w : ℤ} (hs : s % 24 = 11)
    (ht : (s : ℤ) ∣ t^2+6) (hw : (s : ℤ) ∣ w^2+6)
    (hd : ¬(s : ℤ) ∣ w-t) (ha : ¬(s : ℤ) ∣ w+t) : Many s 2
```

- `no_double_root` · line 971 · unverified · axioms unavailable

```lean
lemma no_double_root {s d : ℕ} {t : ℤ} (hs : s % 24 = 11)
    (ht : (s : ℤ) ∣ t^2+6) (hd : d ∣ s) (hb : 1 < d) : ¬ (d : ℤ) ∣ 2*t
```

- `many_coprime_factors` · line 986 · unverified · axioms unavailable

```lean
lemma many_coprime_factors {s u v : ℕ} {t : ℤ} (hs : s % 24 = 11) (ht : (s : ℤ) ∣ t^2+6)
    (he : s = u*v) (hu : 1 < u) (hv : 1 < v) (hc : Nat.Coprime u v) : Many s 2
```

- `many_composite` · line 1015 · unverified · axioms unavailable

```lean
lemma many_composite {s : ℕ} {t : ℤ} (hs : s % 24 = 11) (ht : (s : ℤ) ∣ t^2+6)
    (hn : ¬s.Prime) : Many s 2
```

- `Many.scale` · line 1051 · unverified · axioms unavailable

```lean
lemma Many.scale {m s k : ℕ} {d : ℤ} (h : Many s k) (hm : m ≠ 0)
    (hd : (m : ℤ) = d^2*s) : Many m k
```

- `two_of_double` · line 1066 · unverified · axioms unavailable

```lean
lemma two_of_double {n x : ℕ} (hx : Q x ≤ n)
    (h : Double (24*(n-Q x)+11)) : 1 < a n
```

- `prime_det_bound` · line 1073 · unverified · axioms unavailable

```lean
lemma prime_det_bound {p : ℕ} {a b c e : ℤ} (hp : 0 < p)
    (h : (p : ℤ) = 2*a^2+3*b^2) (h' : (p : ℤ) = 2*c^2+3*e^2)
    (hd : (p : ℤ) ∣ a*e-b*c) : b^2 = e^2
```

- `prime_form_unique` · line 1091 · unverified · axioms unavailable

```lean
lemma prime_form_unique {p : ℕ} {a b c e : ℤ} (hp : p.Prime) (hb : 2 < p)
    (h : (p : ℤ) = 2*a^2+3*b^2) (h' : (p : ℤ) = 2*c^2+3*e^2) : b^2 = e^2
```

- `same_squarefree_prime` · line 1104 · unverified · axioms unavailable

```lean
lemma same_squarefree_prime {m p q : ℕ} {d e : ℤ} (hm : m ≠ 0)
    (hp : p.Prime) (hq : q.Prime) (h : (m : ℤ) = d^2*p) (h' : (m : ℤ) = e^2*q) :
    p = q
```

- `unique_abs_of_not_double` · line 1115 · unverified · axioms unavailable

```lean
lemma unique_abs_of_not_double {m : ℕ} {a b c e : ℤ} (hm : m % 24 = 11)
    (hn : ¬ Double m) (h : (m : ℤ) = 2*a^2+3*b^2)
    (h' : (m : ℤ) = 2*c^2+3*e^2) (hb : b % 2 = 1) (he : e % 2 = 1) : b^2 = e^2
```

- `unique_pair_of_not_double` · line 1128 · unverified · axioms unavailable

```lean
lemma unique_pair_of_not_double {r y y' : ℕ} {z z' : ℤ}
    (hn : ¬ Double (24*r+11)) (h : r = T y + R z) (h' : r = T y' + R z') :
    y = y' ∧ z = z'
```

- `two_iff` · line 1143 · unverified · axioms unavailable

```lean
lemma two_iff (n : ℕ) :
    1 < a n ↔ (∃ x x', x ≠ x' ∧ Pass n x ∧ Pass n x') ∨
      ∃ x, Q x ≤ n ∧ Double (24*(n-Q x)+11)
```

- `double_family` · line 1167 · unverified · axioms unavailable

```lean
lemma double_family (x i j : ℕ) : 1 < a (Q x + (1 + U i + V j))
```

- `greedy_step` · line 1184 · unverified · axioms unavailable

```lean
lemma greedy_step {f : ℕ → ℕ} {n k : ℕ} (hf : f 0 = 0) (h : n < f k) :
    ∃ i < k, f i ≤ n ∧ n < f (i+1)
```

- `Q_gap` · line 1194 · unverified · axioms unavailable

```lean
lemma Q_gap (x : ℕ) : Q (x+1) ≤ Q x + 4*(x+1)^3
```

- `double_near` · line 1198 · unverified · axioms unavailable

```lean
lemma double_near {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k^16) :
    ∃ m ≤ n, n-m < 108*k^3 ∧ 1 < a m
```

- `weight_mul` · line 1231 · unverified · axioms unavailable

```lean
lemma weight_mul {m n : ℕ} (hc : m.Coprime n) : weight (m*n) = weight m * weight n
```

- `weight_at_inert` · line 1250 · unverified · axioms unavailable

```lean
lemma weight_at_inert {p : ℕ} (hp : p.Prime) (hi : jacobiSym (-6) p = -1) (k : ℕ) :
    weight (p^k) = if Even k then 1 else 0
```

- `weight_inert_sq` · line 1256 · unverified · axioms unavailable

```lean
lemma weight_inert_sq {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) (hi : jacobiSym (-6) p = -1) :
    weight (p^2*m) = weight m
```

- `weight_of_not_good` · line 1263 · unverified · axioms unavailable

```lean
lemma weight_of_not_good {m : ℕ} (hm : m % 24 = 11) (h : ¬ Good m) : weight m = 0
```

- `weight_remove` · line 1279 · unverified · axioms unavailable

```lean
lemma weight_remove {m d : ℕ} (hm : m ≠ 0) (hd : 0 < d)
    (h : ∀ p : ℕ, p.Prime → p ∣ d → jacobiSym (-6) p = -1) :
    weight (d^2*m) = weight m
```

- `lift_root` · line 1294 · unverified · axioms unavailable

```lean
lemma lift_root {s q : ℕ} {t : ℤ} (hq : q.Prime) (hb : 3 < q) (hd : q ∣ s)
    (ht : (s : ℤ) ∣ t^2+6) : ∃ w : ℤ, ((s*q : ℕ) : ℤ) ∣ w^2+6
```

- `root_mul_coprime` · line 1321 · unverified · axioms unavailable

```lean
lemma root_mul_coprime {m n : ℕ} (hc : m.Coprime n)
    (hm : IsSquare ((-6 : ℤ) : ZMod m)) (hn : IsSquare ((-6 : ℤ) : ZMod n)) :
    IsSquare ((-6 : ℤ) : ZMod (m*n))
```

- `extend_root` · line 1331 · unverified · axioms unavailable

```lean
lemma extend_root {p q : ℕ} {t : ℤ} (hp : p.Prime) (hq : q.Prime) (hb : 3 < q)
    (ht : (p : ℤ) ∣ t^2+6) (hj : jacobiSym (-6) q ≠ -1) :
    ∃ w : ℤ, ((p*q*q : ℕ) : ℤ) ∣ w^2+6
```

- `weight_single` · line 1346 · unverified · axioms unavailable

```lean
lemma weight_single {m : ℕ} (hm : m % 24 = 11) (h : Good m) (hn : ¬ Double m) :
    weight m = 2
```

- `two_of_score` · line 1384 · unverified · axioms unavailable

```lean
lemma two_of_score {n X : ℕ} (hX : ∀ x < X, Q x ≤ n) (h : 2 < score n X) : 1 < a n
```

### [`base.lean`](lean/unverified/base.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `z_bounds` · line 14 · unverified · axioms unavailable

```lean
lemma z_bounds (z : ℤ) : z ≤ z * (3 * z + 2) ∧ -z ≤ z * (3 * z + 2)
```

- `cast_R` · line 20 · unverified · axioms unavailable

```lean
lemma cast_R (z : ℤ) : (R z : ℤ) = z * (3 * z + 2)
```

- `mem_reps_iff` · line 24 · unverified · axioms unavailable

```lean
lemma mem_reps_iff (n x y : ℕ) (z : ℤ) :
    (x, y, z) ∈ reps n ↔ n = Q x + T y + R z
```

- `reps_finite` · line 29 · unverified · axioms unavailable

```lean
lemma reps_finite (n : ℕ) : (reps n).Finite
```

- `small_bounds` · line 44 · unverified · axioms unavailable

```lean
lemma small_bounds {n x y : ℕ} {z : ℤ} (hn : n ≤ 78610) (h : (x, y, z) ∈ reps n) :
    x < 17 ∧ y < 397 ∧ -162 ≤ z ∧ z ≤ 162
```

- `certificate` · line 93 · unverified · axioms unavailable

```lean
lemma certificate :
    xm.1 &&& low 78611 = low 78611 ∧
    (xm.2 ||| low 1429) &&& low 78611 = low 78611 ^^^ exceptions
```

- `Valid.congr` · line 104 · unverified · axioms unavailable

```lean
lemma Valid.congr {p : Masks} {n : ℕ} {S U : α → Prop} (h : Valid p n S)
    (e : ∀ a, S a ↔ U a) : Valid p n U
```

- `valid_merge` · line 108 · unverified · axioms unavailable

```lean
lemma valid_merge {p q : Masks} {n : ℕ} {S U : α → Prop}
    (hp : Valid p n S) (hq : Valid q n U) (hd : ∀ a, S a → U a → False) :
    Valid (merge p q) n (fun a => S a ∨ U a)
```

- `valid_collect` · line 126 · unverified · axioms unavailable

```lean
lemma valid_collect {f : ℕ → Masks} {n : ℕ} {S : ℕ → α → Prop}
    (h : ∀ i, Valid (f i) n (S i))
    (hd : ∀ i j a, S i a → S j a → i = j) (k : ℕ) :
    Valid (collect f k) n (fun a => ∃ i < k, S i a)
```

- `valid_zbox` · line 147 · unverified · axioms unavailable

```lean
lemma valid_zbox (r n : ℕ) :
    Valid (zbox r) n (fun z : ℤ => -(r : ℤ) ≤ z ∧ z ≤ (r : ℤ) ∧ n = R z)
```

- `valid_shift` · line 165 · unverified · axioms unavailable

```lean
lemma valid_shift {p : Masks} {S : α → Prop} {v : α → ℕ}
    (h : ∀ m, Valid p m (fun a => S a ∧ m = v a)) (i k n : ℕ) :
    Valid (shift p k) n
      (fun t : ℕ × α => t.1 = i ∧ S t.2 ∧ n = k + v t.2)
```

- `valid_step` · line 184 · unverified · axioms unavailable

```lean
lemma valid_step {p : Masks} {S : α → Prop} {v : α → ℕ}
    (h : ∀ m, Valid p m (fun a => S a ∧ m = v a)) (u : ℕ → ℕ) (k n : ℕ) :
    Valid (collect (fun i => shift p (u i)) k) n
      (fun t : ℕ × α => (t.1 < k ∧ S t.2) ∧ n = u t.1 + v t.2)
```

- `valid_ybox` · line 193 · unverified · axioms unavailable

```lean
lemma valid_ybox (r y n : ℕ) :
    Valid (ybox r y) n (fun t : ℕ × ℤ =>
      (t.1 < y ∧ -(r : ℤ) ≤ t.2 ∧ t.2 ≤ (r : ℤ)) ∧ n = T t.1 + R t.2)
```

- `valid_xm` · line 200 · unverified · axioms unavailable

```lean
lemma valid_xm (n : ℕ) (hn : n ≤ 78610) :
    Valid xm n (fun t => t ∈ reps n)
```

- `bit_listed` · line 214 · unverified · axioms unavailable

```lean
lemma bit_listed (n : ℕ) : exceptions.testBit n = true ↔ n ∈ listed
```

- `listed_bounds` · line 220 · unverified · axioms unavailable

```lean
lemma listed_bounds {n : ℕ} (h : n ∈ listed) : 1428 < n ∧ n ≤ 78610
```

- `bit_low` · line 224 · unverified · axioms unavailable

```lean
lemma bit_low (k n : ℕ) : (low k).testBit n = decide (n < k)
```

- `pos_small` · line 227 · unverified · axioms unavailable

```lean
lemma pos_small {n : ℕ} (hn : n ≤ 78610) : 0 < a n
```

- `unique_small` · line 233 · unverified · axioms unavailable

```lean
lemma unique_small {n : ℕ} (hl : 1428 < n) (hu : n ≤ 78610) :
    a n = 1 ↔ n ∈ listed
```

- `reduce_to_tail` · line 247 · unverified · axioms unavailable

```lean
lemma reduce_to_tail (ht : ∀ n : ℕ, 78610 < n → 1 < a n) :
    (∀ n : ℕ, 0 < a n) ∧ {n : ℕ | 1428 < n ∧ a n = 1} = listed
```

- `short_pair` · line 265 · unverified · axioms unavailable

```lean
lemma short_pair (m : ℕ) (hm : 0 < m) (t : ℤ) :
    ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧ u ≡ t * v [ZMOD (m : ℤ)] ∧
      u ^ 2 ≤ ((Nat.sqrt (2*m) : ℕ) : ℤ) ^ 2 ∧
      (2*v) ^ 2 ≤ ((Nat.sqrt (2*m) : ℕ) : ℤ) ^ 2
```

- `sq_mod_four` · line 304 · unverified · axioms unavailable

```lean
lemma sq_mod_four (u : ℤ) : u^2 % 4 = 0 ∨ u^2 % 4 = 1
```

- `sq_mod_three` · line 310 · unverified · axioms unavailable

```lean
lemma sq_mod_three (u : ℤ) : u^2 % 3 = 0 ∧ u % 3 = 0 ∨ u^2 % 3 = 1 ∧ u % 3 ≠ 0
```

- `sq_mod_eight` · line 316 · unverified · axioms unavailable

```lean
lemma sq_mod_eight (u : ℤ) :
    u^2 % 8 = 1 ∧ u % 2 = 1 ∨ (u^2 % 8 = 0 ∨ u^2 % 8 = 4) ∧ u % 2 = 0
```

- `small_norm` · line 323 · unverified · axioms unavailable

```lean
lemma small_norm (m : ℕ) (hm : m % 24 = 11) (t : ℤ) (ht : (m : ℤ) ∣ t^2 + 6) :
    ∃ u v : ℤ, (m : ℤ) ∣ u^2 + 6*v^2 ∧ 0 < u^2 + 6*v^2 ∧ u^2 + 6*v^2 < 5*m
```

- `form_of_root` · line 339 · unverified · axioms unavailable

```lean
lemma form_of_root (m : ℕ) (hm : m % 24 = 11) {t : ℤ} (ht : (m : ℤ) ∣ t^2 + 6) :
    ∃ a b : ℤ, (m : ℤ) = 2*a^2 + 3*b^2
```

- `twice_T` · line 357 · unverified · axioms unavailable

```lean
lemma twice_T (y : ℕ) : 2 * (T y : ℤ) = (y : ℤ) * (y+1)
```

- `completion` · line 362 · unverified · axioms unavailable

```lean
lemma completion (r y : ℕ) (z : ℤ) :
    r = T y + R z ↔ 24*(r : ℤ) + 11 = 2*(2*(3*z+1))^2 + 3*(2*(y : ℤ)+1)^2
```

- `normalize_form` · line 367 · unverified · axioms unavailable

```lean
lemma normalize_form {r : ℕ} {a b : ℤ}
    (he : 24*(r : ℤ) + 11 = 2*a^2 + 3*b^2) : ∃ y z, r = T y + R z ∧ b.natAbs = 2*y+1
```

- `form_to_pair` · line 387 · unverified · axioms unavailable

```lean
lemma form_to_pair {r : ℕ} {a b : ℤ}
    (he : 24*(r : ℤ) + 11 = 2*a^2 + 3*b^2) : ∃ y z, r = T y + R z
```

- `mod_of_square_factor` · line 394 · unverified · axioms unavailable

```lean
lemma mod_of_square_factor {m s : ℕ} {d : ℤ} (hm : m % 24 = 11)
    (hd : (m : ℤ) = d^2*s) : s % 24 = 11
```

- `pair_of_good` · line 417 · unverified · axioms unavailable

```lean
lemma pair_of_good {r : ℕ} (h : Good (24*r+11)) : ∃ y z, r = T y + R z
```

- `good_of_form` · line 425 · unverified · axioms unavailable

```lean
lemma good_of_form {m : ℕ} {a b : ℤ} (he : (m : ℤ) = 2*a^2 + 3*b^2) (hb : b % 2 = 1) :
    Good m
```

- `good_iff` · line 455 · unverified · axioms unavailable

```lean
lemma good_iff (r : ℕ) : Good (24*r+11) ↔ ∃ y z, r = T y + R z
```

- `good_remainder_iff` · line 463 · unverified · axioms unavailable

```lean
lemma good_remainder_iff {n x : ℕ} (h : Q x ≤ n) :
    Good (24*(n-Q x)+11) ↔ ∃ y z, (x,y,z) ∈ reps n
```

- `two_of_good` · line 468 · unverified · axioms unavailable

```lean
lemma two_of_good {n x x' : ℕ} (hx : Q x ≤ n) (hx' : Q x' ≤ n) (hne : x ≠ x')
    (h : Good (24*(n-Q x)+11)) (h' : Good (24*(n-Q x')+11)) : 1 < a n
```

- `good_of_root` · line 475 · unverified · axioms unavailable

```lean
lemma good_of_root (m : ℕ) (t : ℤ) (h : (m : ℤ) ∣ t^2+6) : Good m
```

- `jacobi_eleven` · line 478 · unverified · axioms unavailable

```lean
lemma jacobi_eleven {m : ℕ} (hm : m % 24 = 11) : jacobiSym (-6) m = 1
```

- `inert_iff` · line 485 · unverified · axioms unavailable

```lean
lemma inert_iff {p : ℕ} (hp : p.Prime) :
    jacobiSym (-6) p = -1 ↔ 12 < p % 24
```

- `square_mod_squarefree` · line 503 · unverified · axioms unavailable

```lean
lemma square_mod_squarefree {s : ℕ} (hs : Squarefree s)
    (h : ∀ p : ℕ, p.Prime → p ∣ s → jacobiSym (-6) p ≠ -1) :
    IsSquare ((-6 : ℤ) : ZMod s)
```

- `small_inert` · line 529 · unverified · axioms unavailable

```lean
lemma small_inert {s p : ℕ} (hs : s % 24 = 11) (hp : p.Prime)
    (hd : p ∣ s) (hj : jacobiSym (-6) p = -1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ s ∧ jacobiSym (-6) q = -1 ∧ q^2 ≤ s
```

- `root_iff_square` · line 543 · unverified · axioms unavailable

```lean
lemma root_iff_square (s : ℕ) :
    (∃ t : ℤ, (s : ℤ) ∣ t^2+6) ↔ IsSquare ((-6 : ℤ) : ZMod s)
```

- `factor_parity` · line 557 · unverified · axioms unavailable

```lean
lemma factor_parity {m d s : ℕ} (hm : m ≠ 0) (he : m = d^2*s) (p : ℕ) :
    Even (m.factorization p) ↔ Even (s.factorization p)
```

- `Good.even` · line 565 · unverified · axioms unavailable

```lean
lemma Good.even {m p : ℕ} (h : Good m) (hm : m ≠ 0) (hp : p.Prime)
    (hi : 12 < p % 24) : Even (m.factorization p)
```

- `good_sieve_iff` · line 580 · unverified · axioms unavailable

```lean
lemma good_sieve_iff {m : ℕ} (hm : m % 24 = 11) :
    Good m ↔ ∀ p : ℕ, p.Prime → 12 < p % 24 → p^2 ≤ m → Even (m.factorization p)
```

- `blocked_at` · line 600 · unverified · axioms unavailable

```lean
lemma blocked_at {n x p : ℕ} (hp : p.Prime) (hb : 23 < p) (hc : p ≡ 13 [MOD 24])
    (hn : n ≡ Q x + (23*p-11)/24 [MOD p^2]) (hx : Q x ≤ n) :
    ¬ Good (24*(n-Q x)+11)
```

- `blocking_progression` · line 620 · unverified · axioms unavailable

```lean
lemma blocking_progression (k : ℕ) :
    ∃ m r : ℕ, 0 < m ∧ ∀ n, n ≡ r [MOD m] →
      ∀ x < k, Q x ≤ n → ¬ Good (24*(n-Q x)+11)
```

- `no_fixed_cutoff` · line 640 · unverified · axioms unavailable

```lean
lemma no_fixed_cutoff (k B : ℕ) :
    ∃ n > B, ∀ x y z, (x,y,z) ∈ reps n → k ≤ x
```

- `Q_mono` · line 650 · unverified · axioms unavailable

```lean
lemma Q_mono : Monotone Q
```

- `Q_mod` · line 654 · unverified · axioms unavailable

```lean
lemma Q_mod {i j p : ℕ} (h : i ≡ j [MOD p]) : Q i ≡ Q j [MOD p]
```

- `avoid_one` · line 657 · unverified · axioms unavailable

```lean
lemma avoid_one {p n x : ℕ} (hp : p.Prime) (ht : 3 < p)
    (h : x ≡ (if p ∣ 24*n+11 then 1 else 0) [MOD p]) (hx : Q x ≤ n) :
    ¬p ∣ 24*(n-Q x)+11
```

- `avoid_finite` · line 673 · unverified · axioms unavailable

```lean
lemma avoid_finite (n : ℕ) (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime ∧ 12 < p % 24)
    (hn : Q (2 * ∏ p ∈ S, p) ≤ n) :
    ∃ x x' : ℕ, x < x' ∧ Q x' ≤ n ∧
      ∀ p ∈ S, (¬p ∣ 24*(n-Q x)+11) ∧ (¬p ∣ 24*(n-Q x')+11)
```

- `million_certificate` · line 697 · unverified · axioms unavailable

```lean
lemma million_certificate :
    ((box 578 1415 22).2 ||| low 78611) &&& low 1000001 = low 1000001
```

- `two_through_million` · line 701 · unverified · axioms unavailable

```lean
lemma two_through_million {n : ℕ} (hl : 78610 < n) (hu : n ≤ 1000000) : 1 < a n
```

- `Many.count` · line 717 · unverified · axioms unavailable

```lean
lemma Many.count {m k r x : ℕ} (h : Many m k) (hm : m = 24*r+11) :
    k ≤ a (Q x + r)
```

- `rotate_extra` · line 736 · unverified · axioms unavailable

```lean
lemma rotate_extra {m B : ℕ} {a b : ℤ} (hm : 0 < m)
    (he : (m : ℤ) = 2*a^2+3*b^2) (hB : 2*m < 1+6*B^2) :
    ¬ (1+6*B^2 : ℕ) ∣ (4*(B : ℤ)*a+(1-6*(B : ℤ)^2)*b).natAbs
```

- `Many.more` · line 754 · unverified · axioms unavailable

```lean
lemma Many.more {m k B : ℕ} (h : Many m (k+1)) (hm : 0 < m)
    (hB : 2*m < 1+6*B^2) : Many ((1+6*B^2)^2*m) (k+2)
```

- `Many.amplify` · line 784 · unverified · axioms unavailable

```lean
lemma Many.amplify {m : ℕ} (h : Many m 1) (hm : 0 < m)
    {M : ℕ} (hM : 0 < M) (k : ℕ) :
    ∃ l : ℕ, m ≤ l ∧ l ≡ m [MOD M] ∧ Many l (k+1)
```

- `many_prime` · line 799 · unverified · axioms unavailable

```lean
lemma many_prime {p : ℕ} (hp : p.Prime) (hc : p % 24 = 11) : Many p 1
```

- `unit_shift` · line 807 · unverified · axioms unavailable

```lean
lemma unit_shift (n : ℕ) {M : ℕ} (hM : 0 < M) :
    ∃ x r : ℕ, Q x + r ≡ n [MOD M] ∧ Nat.Coprime (24*r+11) (24*M)
```

- `many_in_progression` · line 844 · unverified · axioms unavailable

```lean
lemma many_in_progression (n M B k : ℕ) (hM : 0 < M) :
    ∃ N > B, N ≡ n [MOD M] ∧ k < a N
```

### [`large.lean`](lean/unverified/large.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

No named theorems or lemmas found.

### [`names.lean`](lean/unverified/names.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

No named theorems or lemmas found.

### [`part.lean`](lean/part.lean)

**verified (not standalone, imports `salvage.lean`).**

- `OMA.S_oeis_a270516.forbidden_mod` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.forbidden_mod {n p x : ℕ} (hp : 0 < p) : x % p ∈ forbidden n p ↔ 24 * Q x ≡ 24 * n + 11 [MOD p]
```

- `OMA.S_oeis_a270516.forbidden_card` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.forbidden_card (n : ℕ) {p : ℕ} (hp : Nat.Prime p) (hb : 12 < p % 24) : #(forbidden n p) ≤ 4
```

- `OMA.S_oeis_a270516.class_bounds` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.class_bounds (L a : ℕ) {M : ℕ} (hM : 0 < M) :
  have c := #({i ∈ range L | i ≡ a [MOD M]});
  L / M ≤ c ∧ c ≤ L / M + 1
```

- `OMA.S_oeis_a270516.survivors_step` · line 92 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.survivors_step (n L M a p : ℕ) (S : Finset ℕ) (hc : M.Coprime p) :
  ↑(#(survivors n L (insert p S) M a)) =
    ↑(#(survivors n L S M a)) - ∑ b ∈ forbidden n p, ↑(#(survivors n L S (M * p) ↑(Nat.chineseRemainder hc a b)))
```

- `OMA.S_oeis_a270516.survivors_empty` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.survivors_empty (n L a : ℕ) {M : ℕ} (hM : 0 < M) : |↑(#(survivors n L ∅ M a)) - ↑L / ↑M| ≤ 1
```

### [`pre.lean`](lean/unverified/pre.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `z_bounds` · line 14 · unverified · axioms unavailable

```lean
lemma z_bounds (z : ℤ) : z ≤ z * (3 * z + 2) ∧ -z ≤ z * (3 * z + 2)
```

- `cast_R` · line 20 · unverified · axioms unavailable

```lean
lemma cast_R (z : ℤ) : (R z : ℤ) = z * (3 * z + 2)
```

- `mem_reps_iff` · line 24 · unverified · axioms unavailable

```lean
lemma mem_reps_iff (n x y : ℕ) (z : ℤ) :
    (x, y, z) ∈ reps n ↔ n = Q x + T y + R z
```

- `reps_finite` · line 29 · unverified · axioms unavailable

```lean
lemma reps_finite (n : ℕ) : (reps n).Finite
```

- `small_bounds` · line 44 · unverified · axioms unavailable

```lean
lemma small_bounds {n x y : ℕ} {z : ℤ} (hn : n ≤ 78610) (h : (x, y, z) ∈ reps n) :
    x < 17 ∧ y < 397 ∧ -162 ≤ z ∧ z ≤ 162
```

- `certificate` · line 91 · unverified · axioms unavailable

```lean
lemma certificate :
    xm.1 &&& low 78611 = low 78611 ∧
    (xm.2 ||| low 1429) &&& low 78611 = low 78611 ^^^ exceptions
```

- `Valid.congr` · line 102 · unverified · axioms unavailable

```lean
lemma Valid.congr {p : Masks} {n : ℕ} {S U : α → Prop} (h : Valid p n S)
    (e : ∀ a, S a ↔ U a) : Valid p n U
```

- `valid_merge` · line 106 · unverified · axioms unavailable

```lean
lemma valid_merge {p q : Masks} {n : ℕ} {S U : α → Prop}
    (hp : Valid p n S) (hq : Valid q n U) (hd : ∀ a, S a → U a → False) :
    Valid (merge p q) n (fun a => S a ∨ U a)
```

- `valid_collect` · line 124 · unverified · axioms unavailable

```lean
lemma valid_collect {f : ℕ → Masks} {n : ℕ} {S : ℕ → α → Prop}
    (h : ∀ i, Valid (f i) n (S i))
    (hd : ∀ i j a, S i a → S j a → i = j) (k : ℕ) :
    Valid (collect f k) n (fun a => ∃ i < k, S i a)
```

- `valid_zm` · line 145 · unverified · axioms unavailable

```lean
lemma valid_zm (n : ℕ) :
    Valid zm n (fun z : ℤ => -162 ≤ z ∧ z ≤ 162 ∧ n = R z)
```

- `valid_shift` · line 163 · unverified · axioms unavailable

```lean
lemma valid_shift {p : Masks} {S : α → Prop} {v : α → ℕ}
    (h : ∀ m, Valid p m (fun a => S a ∧ m = v a)) (i k n : ℕ) :
    Valid (shift p k) n
      (fun t : ℕ × α => t.1 = i ∧ S t.2 ∧ n = k + v t.2)
```

- `valid_step` · line 182 · unverified · axioms unavailable

```lean
lemma valid_step {p : Masks} {S : α → Prop} {v : α → ℕ}
    (h : ∀ m, Valid p m (fun a => S a ∧ m = v a)) (u : ℕ → ℕ) (k n : ℕ) :
    Valid (collect (fun i => shift p (u i)) k) n
      (fun t : ℕ × α => (t.1 < k ∧ S t.2) ∧ n = u t.1 + v t.2)
```

- `valid_ym` · line 191 · unverified · axioms unavailable

```lean
lemma valid_ym (n : ℕ) :
    Valid ym n (fun t : ℕ × ℤ =>
      (t.1 < 397 ∧ -162 ≤ t.2 ∧ t.2 ≤ 162) ∧ n = T t.1 + R t.2)
```

- `valid_xm` · line 198 · unverified · axioms unavailable

```lean
lemma valid_xm (n : ℕ) (hn : n ≤ 78610) :
    Valid xm n (fun t => t ∈ reps n)
```

- `bit_listed` · line 212 · unverified · axioms unavailable

```lean
lemma bit_listed (n : ℕ) : exceptions.testBit n = true ↔ n ∈ listed
```

- `listed_bounds` · line 218 · unverified · axioms unavailable

```lean
lemma listed_bounds {n : ℕ} (h : n ∈ listed) : 1428 < n ∧ n ≤ 78610
```

- `bit_low` · line 222 · unverified · axioms unavailable

```lean
lemma bit_low (k n : ℕ) : (low k).testBit n = decide (n < k)
```

- `pos_small` · line 225 · unverified · axioms unavailable

```lean
lemma pos_small {n : ℕ} (hn : n ≤ 78610) : 0 < a n
```

- `unique_small` · line 231 · unverified · axioms unavailable

```lean
lemma unique_small {n : ℕ} (hl : 1428 < n) (hu : n ≤ 78610) :
    a n = 1 ↔ n ∈ listed
```

- `reduce_to_tail` · line 245 · unverified · axioms unavailable

```lean
lemma reduce_to_tail (ht : ∀ n : ℕ, 78610 < n → 1 < a n) :
    (∀ n : ℕ, 0 < a n) ∧ {n : ℕ | 1428 < n ∧ a n = 1} = listed
```

- `short_pair` · line 263 · unverified · axioms unavailable

```lean
lemma short_pair (m : ℕ) (hm : 0 < m) (t : ℤ) :
    ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧ u ≡ t * v [ZMOD (m : ℤ)] ∧
      u ^ 2 ≤ ((Nat.sqrt (2*m) : ℕ) : ℤ) ^ 2 ∧
      (2*v) ^ 2 ≤ ((Nat.sqrt (2*m) : ℕ) : ℤ) ^ 2
```

- `sq_mod_four` · line 302 · unverified · axioms unavailable

```lean
lemma sq_mod_four (u : ℤ) : u^2 % 4 = 0 ∨ u^2 % 4 = 1
```

- `sq_mod_three` · line 308 · unverified · axioms unavailable

```lean
lemma sq_mod_three (u : ℤ) : u^2 % 3 = 0 ∧ u % 3 = 0 ∨ u^2 % 3 = 1 ∧ u % 3 ≠ 0
```

- `sq_mod_eight` · line 314 · unverified · axioms unavailable

```lean
lemma sq_mod_eight (u : ℤ) :
    u^2 % 8 = 1 ∧ u % 2 = 1 ∨ (u^2 % 8 = 0 ∨ u^2 % 8 = 4) ∧ u % 2 = 0
```

- `small_norm` · line 321 · unverified · axioms unavailable

```lean
lemma small_norm (m : ℕ) (hm : m % 24 = 11) (t : ℤ) (ht : (m : ℤ) ∣ t^2 + 6) :
    ∃ u v : ℤ, (m : ℤ) ∣ u^2 + 6*v^2 ∧ 0 < u^2 + 6*v^2 ∧ u^2 + 6*v^2 < 5*m
```

- `form_of_root` · line 337 · unverified · axioms unavailable

```lean
lemma form_of_root (m : ℕ) (hm : m % 24 = 11) {t : ℤ} (ht : (m : ℤ) ∣ t^2 + 6) :
    ∃ a b : ℤ, (m : ℤ) = 2*a^2 + 3*b^2
```

- `twice_T` · line 355 · unverified · axioms unavailable

```lean
lemma twice_T (y : ℕ) : 2 * (T y : ℤ) = (y : ℤ) * (y+1)
```

- `completion` · line 360 · unverified · axioms unavailable

```lean
lemma completion (r y : ℕ) (z : ℤ) :
    r = T y + R z ↔ 24*(r : ℤ) + 11 = 2*(2*(3*z+1))^2 + 3*(2*(y : ℤ)+1)^2
```

- `form_to_pair` · line 365 · unverified · axioms unavailable

```lean
lemma form_to_pair {r : ℕ} {a b : ℤ}
    (he : 24*(r : ℤ) + 11 = 2*a^2 + 3*b^2) : ∃ y z, r = T y + R z
```

- `mod_of_square_factor` · line 386 · unverified · axioms unavailable

```lean
lemma mod_of_square_factor {m s : ℕ} {d : ℤ} (hm : m % 24 = 11)
    (hd : (m : ℤ) = d^2*s) : s % 24 = 11
```

- `pair_of_good` · line 409 · unverified · axioms unavailable

```lean
lemma pair_of_good {r : ℕ} (h : Good (24*r+11)) : ∃ y z, r = T y + R z
```

- `good_of_form` · line 417 · unverified · axioms unavailable

```lean
lemma good_of_form {m : ℕ} {a b : ℤ} (he : (m : ℤ) = 2*a^2 + 3*b^2) (hb : b % 2 = 1) :
    Good m
```

- `good_iff` · line 447 · unverified · axioms unavailable

```lean
lemma good_iff (r : ℕ) : Good (24*r+11) ↔ ∃ y z, r = T y + R z
```

- `good_remainder_iff` · line 455 · unverified · axioms unavailable

```lean
lemma good_remainder_iff {n x : ℕ} (h : Q x ≤ n) :
    Good (24*(n-Q x)+11) ↔ ∃ y z, (x,y,z) ∈ reps n
```

- `two_of_good` · line 460 · unverified · axioms unavailable

```lean
lemma two_of_good {n x x' : ℕ} (hx : Q x ≤ n) (hx' : Q x' ≤ n) (hne : x ≠ x')
    (h : Good (24*(n-Q x)+11)) (h' : Good (24*(n-Q x')+11)) : 1 < a n
```

- `good_of_root` · line 467 · unverified · axioms unavailable

```lean
lemma good_of_root (m : ℕ) (t : ℤ) (h : (m : ℤ) ∣ t^2+6) : Good m
```

- `jacobi_eleven` · line 470 · unverified · axioms unavailable

```lean
lemma jacobi_eleven {m : ℕ} (hm : m % 24 = 11) : jacobiSym (-6) m = 1
```

- `inert_iff` · line 477 · unverified · axioms unavailable

```lean
lemma inert_iff {p : ℕ} (hp : p.Prime) :
    jacobiSym (-6) p = -1 ↔ 12 < p % 24
```

- `square_mod_squarefree` · line 495 · unverified · axioms unavailable

```lean
lemma square_mod_squarefree {s : ℕ} (hs : Squarefree s)
    (h : ∀ p : ℕ, p.Prime → p ∣ s → jacobiSym (-6) p ≠ -1) :
    IsSquare ((-6 : ℤ) : ZMod s)
```

- `small_inert` · line 521 · unverified · axioms unavailable

```lean
lemma small_inert {s p : ℕ} (hs : s % 24 = 11) (hp : p.Prime)
    (hd : p ∣ s) (hj : jacobiSym (-6) p = -1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ s ∧ jacobiSym (-6) q = -1 ∧ q^2 ≤ s
```

- `root_iff_square` · line 535 · unverified · axioms unavailable

```lean
lemma root_iff_square (s : ℕ) :
    (∃ t : ℤ, (s : ℤ) ∣ t^2+6) ↔ IsSquare ((-6 : ℤ) : ZMod s)
```

- `factor_parity` · line 549 · unverified · axioms unavailable

```lean
lemma factor_parity {m d s : ℕ} (hm : m ≠ 0) (he : m = d^2*s) (p : ℕ) :
    Even (m.factorization p) ↔ Even (s.factorization p)
```

- `Good.even` · line 557 · unverified · axioms unavailable

```lean
lemma Good.even {m p : ℕ} (h : Good m) (hm : m ≠ 0) (hp : p.Prime)
    (hi : 12 < p % 24) : Even (m.factorization p)
```

- `good_sieve_iff` · line 572 · unverified · axioms unavailable

```lean
lemma good_sieve_iff {m : ℕ} (hm : m % 24 = 11) :
    Good m ↔ ∀ p : ℕ, p.Prime → 12 < p % 24 → p^2 ≤ m → Even (m.factorization p)
```

- `blocked_at` · line 592 · unverified · axioms unavailable

```lean
lemma blocked_at {n x p : ℕ} (hp : p.Prime) (hb : 23 < p) (hc : p ≡ 13 [MOD 24])
    (hn : n ≡ Q x + (23*p-11)/24 [MOD p^2]) (hx : Q x ≤ n) :
    ¬ Good (24*(n-Q x)+11)
```

- `blocking_progression` · line 612 · unverified · axioms unavailable

```lean
lemma blocking_progression (k : ℕ) :
    ∃ m r : ℕ, 0 < m ∧ ∀ n, n ≡ r [MOD m] →
      ∀ x < k, Q x ≤ n → ¬ Good (24*(n-Q x)+11)
```

- `no_fixed_cutoff` · line 632 · unverified · axioms unavailable

```lean
lemma no_fixed_cutoff (k B : ℕ) :
    ∃ n > B, ∀ x y z, (x,y,z) ∈ reps n → k ≤ x
```

- `Q_mono` · line 642 · unverified · axioms unavailable

```lean
lemma Q_mono : Monotone Q
```

- `Q_mod` · line 646 · unverified · axioms unavailable

```lean
lemma Q_mod {i j p : ℕ} (h : i ≡ j [MOD p]) : Q i ≡ Q j [MOD p]
```

- `avoid_one` · line 649 · unverified · axioms unavailable

```lean
lemma avoid_one {p n x : ℕ} (hp : p.Prime) (hb : 12 < p % 24)
    (h : x ≡ (if p ∣ 24*n+11 then 1 else 0) [MOD p]) (hx : Q x ≤ n) :
    ¬p ∣ 24*(n-Q x)+11
```

- `avoid_finite` · line 666 · unverified · axioms unavailable

```lean
lemma avoid_finite (n : ℕ) (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime ∧ 12 < p % 24)
    (hn : Q (2 * ∏ p ∈ S, p) ≤ n) :
    ∃ x x' : ℕ, x < x' ∧ Q x' ≤ n ∧
      ∀ p ∈ S, (¬p ∣ 24*(n-Q x)+11) ∧ (¬p ∣ 24*(n-Q x')+11)
```

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `OMA.S_oeis_a270516.z_bounds` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.z_bounds (z : ℤ) : z ≤ z * (3 * z + 2) ∧ -z ≤ z * (3 * z + 2)
```

- `OMA.S_oeis_a270516.cast_R` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.cast_R (z : ℤ) : ↑(OMA.S_oeis_a270516.R z) = z * (3 * z + 2)
```

- `OMA.S_oeis_a270516.mem_reps_iff` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.mem_reps_iff (n x y : ℕ) (z : ℤ) :
  (x, y, z) ∈ OMA.S_oeis_a270516.reps n ↔ n = OMA.S_oeis_a270516.Q x + OMA.S_oeis_a270516.T y + OMA.S_oeis_a270516.R z
```

- `OMA.S_oeis_a270516.reps_finite` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.reps_finite (n : ℕ) : (OMA.S_oeis_a270516.reps n).Finite
```

- `OMA.S_oeis_a270516.small_bounds` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.small_bounds {n x y : ℕ} {z : ℤ} (hn : n ≤ 78610) (h : (x, y, z) ∈ OMA.S_oeis_a270516.reps n) :
  x < 17 ∧ y < 397 ∧ -162 ≤ z ∧ z ≤ 162
```

- `OMA.S_oeis_a270516.certificate` · line 93 · verified · axioms `propext`

```lean
OMA.S_oeis_a270516.certificate :
  OMA.S_oeis_a270516.xm.1 &&& OMA.S_oeis_a270516.low 78611 = OMA.S_oeis_a270516.low 78611 ∧
    (OMA.S_oeis_a270516.xm.2 ||| OMA.S_oeis_a270516.low 1429) &&& OMA.S_oeis_a270516.low 78611 =
      OMA.S_oeis_a270516.low 78611 ^^^ OMA.S_oeis_a270516.exceptions
```

- `OMA.S_oeis_a270516.Valid.congr` · line 104 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.Valid.congr {α : Type} {p : OMA.S_oeis_a270516.Masks} {n : ℕ} {S U : α → Prop}
  (h : OMA.S_oeis_a270516.Valid p n S) (e : ∀ (a : α), S a ↔ U a) : OMA.S_oeis_a270516.Valid p n U
```

- `OMA.S_oeis_a270516.valid_merge` · line 108 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.valid_merge {α : Type} {p q : OMA.S_oeis_a270516.Masks} {n : ℕ} {S U : α → Prop}
  (hp : OMA.S_oeis_a270516.Valid p n S) (hq : OMA.S_oeis_a270516.Valid q n U) (hd : ∀ (a : α), S a → U a → False) :
  OMA.S_oeis_a270516.Valid (OMA.S_oeis_a270516.merge p q) n fun a => S a ∨ U a
```

- `OMA.S_oeis_a270516.valid_collect` · line 126 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.valid_collect {α : Type} {f : ℕ → OMA.S_oeis_a270516.Masks} {n : ℕ} {S : ℕ → α → Prop}
  (h : ∀ (i : ℕ), OMA.S_oeis_a270516.Valid (f i) n (S i)) (hd : ∀ (i j : ℕ) (a : α), S i a → S j a → i = j) (k : ℕ) :
  OMA.S_oeis_a270516.Valid (OMA.S_oeis_a270516.collect f k) n fun a => ∃ i < k, S i a
```

- `OMA.S_oeis_a270516.valid_zbox` · line 147 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.valid_zbox (r n : ℕ) :
  OMA.S_oeis_a270516.Valid (OMA.S_oeis_a270516.zbox r) n fun z => -↑r ≤ z ∧ z ≤ ↑r ∧ n = OMA.S_oeis_a270516.R z
```

- `OMA.S_oeis_a270516.valid_shift` · line 165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.valid_shift {α : Type} {p : OMA.S_oeis_a270516.Masks} {S : α → Prop} {v : α → ℕ}
  (h : ∀ (m : ℕ), OMA.S_oeis_a270516.Valid p m fun a => S a ∧ m = v a) (i k n : ℕ) :
  OMA.S_oeis_a270516.Valid (OMA.S_oeis_a270516.shift p k) n fun t => t.1 = i ∧ S t.2 ∧ n = k + v t.2
```

- `OMA.S_oeis_a270516.valid_step` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.valid_step {α : Type} {p : OMA.S_oeis_a270516.Masks} {S : α → Prop} {v : α → ℕ}
  (h : ∀ (m : ℕ), OMA.S_oeis_a270516.Valid p m fun a => S a ∧ m = v a) (u : ℕ → ℕ) (k n : ℕ) :
  OMA.S_oeis_a270516.Valid (OMA.S_oeis_a270516.collect (fun i => OMA.S_oeis_a270516.shift p (u i)) k) n fun t =>
    (t.1 < k ∧ S t.2) ∧ n = u t.1 + v t.2
```

- `OMA.S_oeis_a270516.valid_ybox` · line 193 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.valid_ybox (r y n : ℕ) :
  OMA.S_oeis_a270516.Valid (OMA.S_oeis_a270516.ybox r y) n fun t =>
    (t.1 < y ∧ -↑r ≤ t.2 ∧ t.2 ≤ ↑r) ∧ n = OMA.S_oeis_a270516.T t.1 + OMA.S_oeis_a270516.R t.2
```

- `OMA.S_oeis_a270516.valid_xm` · line 200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.valid_xm (n : ℕ) (hn : n ≤ 78610) :
  OMA.S_oeis_a270516.Valid OMA.S_oeis_a270516.xm n fun t => t ∈ OMA.S_oeis_a270516.reps n
```

- `OMA.S_oeis_a270516.bit_listed` · line 214 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.bit_listed (n : ℕ) : OMA.S_oeis_a270516.exceptions.testBit n = true ↔ n ∈ OMA.S_oeis_a270516.listed
```

- `OMA.S_oeis_a270516.listed_bounds` · line 220 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.listed_bounds {n : ℕ} (h : n ∈ OMA.S_oeis_a270516.listed) : 1428 < n ∧ n ≤ 78610
```

- `OMA.S_oeis_a270516.bit_low` · line 224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.bit_low (k n : ℕ) : (OMA.S_oeis_a270516.low k).testBit n = decide (n < k)
```

- `OMA.S_oeis_a270516.pos_small` · line 227 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.pos_small {n : ℕ} (hn : n ≤ 78610) : 0 < OMA.S_oeis_a270516.a n
```

- `OMA.S_oeis_a270516.unique_small` · line 233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.unique_small {n : ℕ} (hl : 1428 < n) (hu : n ≤ 78610) :
  OMA.S_oeis_a270516.a n = 1 ↔ n ∈ OMA.S_oeis_a270516.listed
```

- `OMA.S_oeis_a270516.reduce_to_tail` · line 247 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.reduce_to_tail (ht : ∀ (n : ℕ), 78610 < n → 1 < OMA.S_oeis_a270516.a n) :
  (∀ (n : ℕ), 0 < OMA.S_oeis_a270516.a n) ∧ {n | 1428 < n ∧ OMA.S_oeis_a270516.a n = 1} = OMA.S_oeis_a270516.listed
```

- `OMA.S_oeis_a270516.short_pair` · line 264 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.short_pair (m : ℕ) (hm : 0 < m) (t : ℤ) :
  ∃ u v, (u ≠ 0 ∨ v ≠ 0) ∧ u ≡ t * v [ZMOD ↑m] ∧ u ^ 2 ≤ ↑(2 * m).sqrt ^ 2 ∧ (2 * v) ^ 2 ≤ ↑(2 * m).sqrt ^ 2
```

- `OMA.S_oeis_a270516.sq_mod_four` · line 304 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.sq_mod_four (u : ℤ) : u ^ 2 % 4 = 0 ∨ u ^ 2 % 4 = 1
```

- `OMA.S_oeis_a270516.sq_mod_three` · line 310 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.sq_mod_three (u : ℤ) : u ^ 2 % 3 = 0 ∧ u % 3 = 0 ∨ u ^ 2 % 3 = 1 ∧ u % 3 ≠ 0
```

- `OMA.S_oeis_a270516.sq_mod_eight` · line 316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.sq_mod_eight (u : ℤ) : u ^ 2 % 8 = 1 ∧ u % 2 = 1 ∨ (u ^ 2 % 8 = 0 ∨ u ^ 2 % 8 = 4) ∧ u % 2 = 0
```

- `OMA.S_oeis_a270516.small_norm` · line 323 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.small_norm (m : ℕ) (hm : m % 24 = 11) (t : ℤ) (ht : ↑m ∣ t ^ 2 + 6) :
  ∃ u v, u ≡ t * v [ZMOD ↑m] ∧ ↑m ∣ u ^ 2 + 6 * v ^ 2 ∧ 0 < u ^ 2 + 6 * v ^ 2 ∧ u ^ 2 + 6 * v ^ 2 < 5 * ↑m
```

- `OMA.S_oeis_a270516.linked_form` · line 339 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.linked_form (m : ℕ) (hm : m % 24 = 11) {t : ℤ} (ht : ↑m ∣ t ^ 2 + 6) :
  ∃ a b, ↑m = 2 * a ^ 2 + 3 * b ^ 2 ∧ ↑m ∣ 2 * a - t * b
```

- `OMA.S_oeis_a270516.form_of_root` · line 370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.form_of_root (m : ℕ) (hm : m % 24 = 11) {t : ℤ} (ht : ↑m ∣ t ^ 2 + 6) :
  ∃ a b, ↑m = 2 * a ^ 2 + 3 * b ^ 2
```

- `OMA.S_oeis_a270516.twice_T` · line 375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.twice_T (y : ℕ) : 2 * ↑(OMA.S_oeis_a270516.T y) = ↑y * (↑y + 1)
```

- `OMA.S_oeis_a270516.completion` · line 380 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.completion (r y : ℕ) (z : ℤ) :
  r = OMA.S_oeis_a270516.T y + OMA.S_oeis_a270516.R z ↔ 24 * ↑r + 11 = 2 * (2 * (3 * z + 1)) ^ 2 + 3 * (2 * ↑y + 1) ^ 2
```

- `OMA.S_oeis_a270516.normalize_form` · line 385 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.normalize_form {r : ℕ} {a b : ℤ} (he : 24 * ↑r + 11 = 2 * a ^ 2 + 3 * b ^ 2) :
  ∃ y z, r = OMA.S_oeis_a270516.T y + OMA.S_oeis_a270516.R z ∧ b.natAbs = 2 * y + 1
```

- `OMA.S_oeis_a270516.form_to_pair` · line 405 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.form_to_pair {r : ℕ} {a b : ℤ} (he : 24 * ↑r + 11 = 2 * a ^ 2 + 3 * b ^ 2) :
  ∃ y z, r = OMA.S_oeis_a270516.T y + OMA.S_oeis_a270516.R z
```

- `OMA.S_oeis_a270516.mod_of_square_factor` · line 412 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.mod_of_square_factor {m s : ℕ} {d : ℤ} (hm : m % 24 = 11) (hd : ↑m = d ^ 2 * ↑s) : s % 24 = 11
```

- `OMA.S_oeis_a270516.pair_of_good` · line 435 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.pair_of_good {r : ℕ} (h : OMA.S_oeis_a270516.Good (24 * r + 11)) :
  ∃ y z, r = OMA.S_oeis_a270516.T y + OMA.S_oeis_a270516.R z
```

- `OMA.S_oeis_a270516.primitive_form` · line 443 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.primitive_form {m : ℕ} {a b : ℤ} (he : ↑m = 2 * a ^ 2 + 3 * b ^ 2) (hb : b % 2 = 1) :
  ∃ d s t A B, ↑m = d ^ 2 * ↑s ∧ ↑s ∣ t ^ 2 + 6 ∧ ↑s = 2 * A ^ 2 + 3 * B ^ 2 ∧ a = d * A ∧ b = d * B
```

- `OMA.S_oeis_a270516.good_of_form` · line 474 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.good_of_form {m : ℕ} {a b : ℤ} (he : ↑m = 2 * a ^ 2 + 3 * b ^ 2) (hb : b % 2 = 1) :
  OMA.S_oeis_a270516.Good m
```

- `OMA.S_oeis_a270516.good_iff` · line 479 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.good_iff (r : ℕ) :
  OMA.S_oeis_a270516.Good (24 * r + 11) ↔ ∃ y z, r = OMA.S_oeis_a270516.T y + OMA.S_oeis_a270516.R z
```

- `OMA.S_oeis_a270516.good_remainder_iff` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.good_remainder_iff {n x : ℕ} (h : OMA.S_oeis_a270516.Q x ≤ n) :
  OMA.S_oeis_a270516.Good (24 * (n - OMA.S_oeis_a270516.Q x) + 11) ↔ ∃ y z, (x, y, z) ∈ OMA.S_oeis_a270516.reps n
```

- `OMA.S_oeis_a270516.two_of_good` · line 492 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.two_of_good {n x x' : ℕ} (hx : OMA.S_oeis_a270516.Q x ≤ n) (hx' : OMA.S_oeis_a270516.Q x' ≤ n)
  (hne : x ≠ x') (h : OMA.S_oeis_a270516.Good (24 * (n - OMA.S_oeis_a270516.Q x) + 11))
  (h' : OMA.S_oeis_a270516.Good (24 * (n - OMA.S_oeis_a270516.Q x') + 11)) : 1 < OMA.S_oeis_a270516.a n
```

- `OMA.S_oeis_a270516.good_of_root` · line 499 · verified · axioms `propext`

```lean
OMA.S_oeis_a270516.good_of_root (m : ℕ) (t : ℤ) (h : ↑m ∣ t ^ 2 + 6) : OMA.S_oeis_a270516.Good m
```

- `OMA.S_oeis_a270516.jacobi_eleven` · line 502 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.jacobi_eleven {m : ℕ} (hm : m % 24 = 11) : jacobiSym (-6) m = 1
```

- `OMA.S_oeis_a270516.inert_iff` · line 509 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.inert_iff {p : ℕ} (hp : Nat.Prime p) : jacobiSym (-6) p = -1 ↔ 12 < p % 24
```

- `OMA.S_oeis_a270516.square_mod_squarefree` · line 527 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.square_mod_squarefree {s : ℕ} (hs : Squarefree s)
  (h : ∀ (p : ℕ), Nat.Prime p → p ∣ s → jacobiSym (-6) p ≠ -1) : IsSquare ↑(-6)
```

- `OMA.S_oeis_a270516.small_inert` · line 553 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.small_inert {s p : ℕ} (hs : s % 24 = 11) (hp : Nat.Prime p) (hd : p ∣ s)
  (hj : jacobiSym (-6) p = -1) : ∃ q, Nat.Prime q ∧ q ∣ s ∧ jacobiSym (-6) q = -1 ∧ q ^ 2 ≤ s
```

- `OMA.S_oeis_a270516.root_iff_square` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.root_iff_square (s : ℕ) : (∃ t, ↑s ∣ t ^ 2 + 6) ↔ IsSquare ↑(-6)
```

- `OMA.S_oeis_a270516.factor_parity` · line 581 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.factor_parity {m d s : ℕ} (hm : m ≠ 0) (he : m = d ^ 2 * s) (p : ℕ) :
  Even (m.factorization p) ↔ Even (s.factorization p)
```

- `OMA.S_oeis_a270516.Good.even` · line 589 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.Good.even {m p : ℕ} (h : OMA.S_oeis_a270516.Good m) (hm : m ≠ 0) (hp : Nat.Prime p)
  (hi : 12 < p % 24) : Even (m.factorization p)
```

- `OMA.S_oeis_a270516.good_sieve_iff` · line 604 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.good_sieve_iff {m : ℕ} (hm : m % 24 = 11) :
  OMA.S_oeis_a270516.Good m ↔ ∀ (p : ℕ), Nat.Prime p → 12 < p % 24 → p ^ 2 ≤ m → Even (m.factorization p)
```

- `OMA.S_oeis_a270516.blocked_at` · line 624 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.blocked_at {n x p : ℕ} (hp : Nat.Prime p) (hb : 23 < p) (hc : p ≡ 13 [MOD 24])
  (hn : n ≡ OMA.S_oeis_a270516.Q x + (23 * p - 11) / 24 [MOD p ^ 2]) (hx : OMA.S_oeis_a270516.Q x ≤ n) :
  ¬OMA.S_oeis_a270516.Good (24 * (n - OMA.S_oeis_a270516.Q x) + 11)
```

- `OMA.S_oeis_a270516.blocking_progression` · line 644 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.blocking_progression (k : ℕ) :
  ∃ m r,
    0 < m ∧
      ∀ (n : ℕ),
        n ≡ r [MOD m] →
          ∀ x < k, OMA.S_oeis_a270516.Q x ≤ n → ¬OMA.S_oeis_a270516.Good (24 * (n - OMA.S_oeis_a270516.Q x) + 11)
```

- `OMA.S_oeis_a270516.no_fixed_cutoff` · line 664 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.no_fixed_cutoff (k B : ℕ) :
  ∃ n > B, ∀ (x y : ℕ) (z : ℤ), (x, y, z) ∈ OMA.S_oeis_a270516.reps n → k ≤ x
```

- `OMA.S_oeis_a270516.Q_mono` · line 674 · verified · axioms `propext`

```lean
OMA.S_oeis_a270516.Q_mono : Monotone OMA.S_oeis_a270516.Q
```

- `OMA.S_oeis_a270516.Q_mod` · line 678 · verified · axioms `propext`

```lean
OMA.S_oeis_a270516.Q_mod {i j p : ℕ} (h : i ≡ j [MOD p]) : OMA.S_oeis_a270516.Q i ≡ OMA.S_oeis_a270516.Q j [MOD p]
```

- `OMA.S_oeis_a270516.avoid_one` · line 681 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.avoid_one {p n x : ℕ} (hp : Nat.Prime p) (ht : 3 < p)
  (h : x ≡ if p ∣ 24 * n + 11 then 1 else 0 [MOD p]) (hx : OMA.S_oeis_a270516.Q x ≤ n) :
  ¬p ∣ 24 * (n - OMA.S_oeis_a270516.Q x) + 11
```

- `OMA.S_oeis_a270516.avoid_finite` · line 697 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.avoid_finite (n : ℕ) (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p ∧ 12 < p % 24)
  (hn : OMA.S_oeis_a270516.Q (2 * ∏ p ∈ S, p) ≤ n) :
  ∃ x x',
    x < x' ∧
      OMA.S_oeis_a270516.Q x' ≤ n ∧
        ∀ p ∈ S, ¬p ∣ 24 * (n - OMA.S_oeis_a270516.Q x) + 11 ∧ ¬p ∣ 24 * (n - OMA.S_oeis_a270516.Q x') + 11
```

- `OMA.S_oeis_a270516.million_certificate` · line 721 · verified · axioms `propext`

```lean
OMA.S_oeis_a270516.million_certificate :
  ((OMA.S_oeis_a270516.box 578 1415 22).2 ||| OMA.S_oeis_a270516.low 78611) &&& OMA.S_oeis_a270516.low 1000001 =
    OMA.S_oeis_a270516.low 1000001
```

- `OMA.S_oeis_a270516.two_through_million` · line 725 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.two_through_million {n : ℕ} (hl : 78610 < n) (hu : n ≤ 1000000) : 1 < OMA.S_oeis_a270516.a n
```

- `OMA.S_oeis_a270516.Many.count` · line 741 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.Many.count {m k r x : ℕ} (h : OMA.S_oeis_a270516.Many m k) (hm : m = 24 * r + 11) :
  k ≤ OMA.S_oeis_a270516.a (OMA.S_oeis_a270516.Q x + r)
```

- `OMA.S_oeis_a270516.rotate_extra` · line 760 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.rotate_extra {m B : ℕ} {a b : ℤ} (hm : 0 < m) (he : ↑m = 2 * a ^ 2 + 3 * b ^ 2)
  (hB : 2 * m < 1 + 6 * B ^ 2) : ¬1 + 6 * B ^ 2 ∣ (4 * ↑B * a + (1 - 6 * ↑B ^ 2) * b).natAbs
```

- `OMA.S_oeis_a270516.Many.more` · line 778 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.Many.more {m k B : ℕ} (h : OMA.S_oeis_a270516.Many m (k + 1)) (hm : 0 < m)
  (hB : 2 * m < 1 + 6 * B ^ 2) : OMA.S_oeis_a270516.Many ((1 + 6 * B ^ 2) ^ 2 * m) (k + 2)
```

- `OMA.S_oeis_a270516.Many.amplify` · line 808 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.Many.amplify {m : ℕ} (h : OMA.S_oeis_a270516.Many m 1) (hm : 0 < m) {M : ℕ} (hM : 0 < M) (k : ℕ) :
  ∃ l, m ≤ l ∧ l ≡ m [MOD M] ∧ OMA.S_oeis_a270516.Many l (k + 1)
```

- `OMA.S_oeis_a270516.many_prime` · line 823 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.many_prime {p : ℕ} (hp : Nat.Prime p) (hc : p % 24 = 11) : OMA.S_oeis_a270516.Many p 1
```

- `OMA.S_oeis_a270516.unit_shift` · line 831 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.unit_shift (n : ℕ) {M : ℕ} (hM : 0 < M) :
  ∃ x r, OMA.S_oeis_a270516.Q x + r ≡ n [MOD M] ∧ (24 * r + 11).Coprime (24 * M)
```

- `OMA.S_oeis_a270516.many_in_progression` · line 866 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.many_in_progression (n M B k : ℕ) (hM : 0 < M) : ∃ N > B, N ≡ n [MOD M] ∧ k < OMA.S_oeis_a270516.a N
```

- `OMA.S_oeis_a270516.linked_coprime` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.linked_coprime {s : ℕ} {a b t : ℤ} (hs : s % 24 = 11) (ht : ↑s ∣ t ^ 2 + 6)
  (he : ↑s = 2 * a ^ 2 + 3 * b ^ 2) (hl : ↑s ∣ 2 * a - t * b) : IsCoprime (↑s) b
```

- `OMA.S_oeis_a270516.many_of_pair` · line 903 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.many_of_pair {s : ℕ} {a b c e : ℤ} (h : ↑s = 2 * a ^ 2 + 3 * b ^ 2) (h' : ↑s = 2 * c ^ 2 + 3 * e ^ 2)
  (hd : b.natAbs ≠ e.natAbs) : OMA.S_oeis_a270516.Many s 2
```

- `OMA.S_oeis_a270516.many_of_two_roots` · line 918 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.many_of_two_roots {s : ℕ} {t w : ℤ} (hs : s % 24 = 11) (ht : ↑s ∣ t ^ 2 + 6) (hw : ↑s ∣ w ^ 2 + 6)
  (hd : ¬↑s ∣ w - t) (ha : ¬↑s ∣ w + t) : OMA.S_oeis_a270516.Many s 2
```

- `OMA.S_oeis_a270516.no_double_root` · line 948 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.no_double_root {s d : ℕ} {t : ℤ} (hs : s % 24 = 11) (ht : ↑s ∣ t ^ 2 + 6) (hd : d ∣ s) (hb : 1 < d) :
  ¬↑d ∣ 2 * t
```

- `OMA.S_oeis_a270516.many_coprime_factors` · line 963 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.many_coprime_factors {s u v : ℕ} {t : ℤ} (hs : s % 24 = 11) (ht : ↑s ∣ t ^ 2 + 6) (he : s = u * v)
  (hu : 1 < u) (hv : 1 < v) (hc : u.Coprime v) : OMA.S_oeis_a270516.Many s 2
```

- `OMA.S_oeis_a270516.many_composite` · line 992 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.many_composite {s : ℕ} {t : ℤ} (hs : s % 24 = 11) (ht : ↑s ∣ t ^ 2 + 6) (hn : ¬Nat.Prime s) :
  OMA.S_oeis_a270516.Many s 2
```

- `OMA.S_oeis_a270516.Many.scale` · line 1028 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.Many.scale {m s k : ℕ} {d : ℤ} (h : OMA.S_oeis_a270516.Many s k) (hm : m ≠ 0)
  (hd : ↑m = d ^ 2 * ↑s) : OMA.S_oeis_a270516.Many m k
```

- `OMA.S_oeis_a270516.two_of_double` · line 1043 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.two_of_double {n x : ℕ} (hx : OMA.S_oeis_a270516.Q x ≤ n)
  (h : OMA.S_oeis_a270516.Double (24 * (n - OMA.S_oeis_a270516.Q x) + 11)) : 1 < OMA.S_oeis_a270516.a n
```

- `OMA.S_oeis_a270516.prime_det_bound` · line 1050 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.prime_det_bound {p : ℕ} {a b c e : ℤ} (hp : 0 < p) (h : ↑p = 2 * a ^ 2 + 3 * b ^ 2)
  (h' : ↑p = 2 * c ^ 2 + 3 * e ^ 2) (hd : ↑p ∣ a * e - b * c) : b ^ 2 = e ^ 2
```

- `OMA.S_oeis_a270516.prime_form_unique` · line 1068 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.prime_form_unique {p : ℕ} {a b c e : ℤ} (hp : Nat.Prime p) (hb : 2 < p)
  (h : ↑p = 2 * a ^ 2 + 3 * b ^ 2) (h' : ↑p = 2 * c ^ 2 + 3 * e ^ 2) : b ^ 2 = e ^ 2
```

- `OMA.S_oeis_a270516.same_squarefree_prime` · line 1081 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.same_squarefree_prime {m p q : ℕ} {d e : ℤ} (hm : m ≠ 0) (hp : Nat.Prime p) (hq : Nat.Prime q)
  (h : ↑m = d ^ 2 * ↑p) (h' : ↑m = e ^ 2 * ↑q) : p = q
```

- `OMA.S_oeis_a270516.unique_abs_of_not_double` · line 1092 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.unique_abs_of_not_double {m : ℕ} {a b c e : ℤ} (hm : m % 24 = 11) (hn : ¬OMA.S_oeis_a270516.Double m)
  (h : ↑m = 2 * a ^ 2 + 3 * b ^ 2) (h' : ↑m = 2 * c ^ 2 + 3 * e ^ 2) (hb : b % 2 = 1) (he : e % 2 = 1) : b ^ 2 = e ^ 2
```

- `OMA.S_oeis_a270516.unique_pair_of_not_double` · line 1105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.unique_pair_of_not_double {r y y' : ℕ} {z z' : ℤ} (hn : ¬OMA.S_oeis_a270516.Double (24 * r + 11))
  (h : r = OMA.S_oeis_a270516.T y + OMA.S_oeis_a270516.R z)
  (h' : r = OMA.S_oeis_a270516.T y' + OMA.S_oeis_a270516.R z') : y = y' ∧ z = z'
```

- `OMA.S_oeis_a270516.two_iff` · line 1120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.two_iff (n : ℕ) :
  1 < OMA.S_oeis_a270516.a n ↔
    (∃ x x', x ≠ x' ∧ OMA.S_oeis_a270516.Pass n x ∧ OMA.S_oeis_a270516.Pass n x') ∨
      ∃ x, OMA.S_oeis_a270516.Q x ≤ n ∧ OMA.S_oeis_a270516.Double (24 * (n - OMA.S_oeis_a270516.Q x) + 11)
```

- `OMA.S_oeis_a270516.double_family` · line 1144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.double_family (x i j : ℕ) :
  1 < OMA.S_oeis_a270516.a (OMA.S_oeis_a270516.Q x + (1 + OMA.S_oeis_a270516.U i + OMA.S_oeis_a270516.V j))
```

- `OMA.S_oeis_a270516.greedy_step` · line 1161 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.greedy_step {f : ℕ → ℕ} {n k : ℕ} (hf : f 0 = 0) (h : n < f k) : ∃ i < k, f i ≤ n ∧ n < f (i + 1)
```

- `OMA.S_oeis_a270516.Q_gap` · line 1171 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.Q_gap (x : ℕ) : OMA.S_oeis_a270516.Q (x + 1) ≤ OMA.S_oeis_a270516.Q x + 4 * (x + 1) ^ 3
```

- `OMA.S_oeis_a270516.double_near` · line 1175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.double_near {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k ^ 16) :
  ∃ m ≤ n, n - m < 108 * k ^ 3 ∧ 1 < OMA.S_oeis_a270516.a m
```

- `OMA.S_oeis_a270516.weight_mul` · line 1208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.weight_mul {m n : ℕ} (hc : m.Coprime n) :
  OMA.S_oeis_a270516.weight (m * n) = OMA.S_oeis_a270516.weight m * OMA.S_oeis_a270516.weight n
```

- `OMA.S_oeis_a270516.weight_at_inert` · line 1227 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.weight_at_inert {p : ℕ} (hp : Nat.Prime p) (hi : jacobiSym (-6) p = -1) (k : ℕ) :
  OMA.S_oeis_a270516.weight (p ^ k) = if Even k then 1 else 0
```

- `OMA.S_oeis_a270516.weight_inert_sq` · line 1233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.weight_inert_sq {m p : ℕ} (hm : m ≠ 0) (hp : Nat.Prime p) (hi : jacobiSym (-6) p = -1) :
  OMA.S_oeis_a270516.weight (p ^ 2 * m) = OMA.S_oeis_a270516.weight m
```

- `OMA.S_oeis_a270516.weight_of_not_good` · line 1240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.weight_of_not_good {m : ℕ} (hm : m % 24 = 11) (h : ¬OMA.S_oeis_a270516.Good m) :
  OMA.S_oeis_a270516.weight m = 0
```

- `OMA.S_oeis_a270516.weight_remove` · line 1256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.weight_remove {m d : ℕ} (hm : m ≠ 0) (hd : 0 < d)
  (h : ∀ (p : ℕ), Nat.Prime p → p ∣ d → jacobiSym (-6) p = -1) :
  OMA.S_oeis_a270516.weight (d ^ 2 * m) = OMA.S_oeis_a270516.weight m
```

- `OMA.S_oeis_a270516.lift_root` · line 1271 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.lift_root {s q : ℕ} {t : ℤ} (hq : Nat.Prime q) (hb : 3 < q) (hd : q ∣ s) (ht : ↑s ∣ t ^ 2 + 6) :
  ∃ w, ↑(s * q) ∣ w ^ 2 + 6
```

- `OMA.S_oeis_a270516.root_mul_coprime` · line 1298 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.root_mul_coprime {m n : ℕ} (hc : m.Coprime n) (hm : IsSquare ↑(-6)) (hn : IsSquare ↑(-6)) :
  IsSquare ↑(-6)
```

- `OMA.S_oeis_a270516.extend_root` · line 1308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.extend_root {p q : ℕ} {t : ℤ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hb : 3 < q)
  (ht : ↑p ∣ t ^ 2 + 6) (hj : jacobiSym (-6) q ≠ -1) : ∃ w, ↑(p * q * q) ∣ w ^ 2 + 6
```

- `OMA.S_oeis_a270516.weight_single` · line 1323 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.weight_single {m : ℕ} (hm : m % 24 = 11) (h : OMA.S_oeis_a270516.Good m)
  (hn : ¬OMA.S_oeis_a270516.Double m) : OMA.S_oeis_a270516.weight m = 2
```

- `OMA.S_oeis_a270516.two_of_score` · line 1361 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.two_of_score {n X : ℕ} (hX : ∀ x < X, OMA.S_oeis_a270516.Q x ≤ n)
  (h : 2 < OMA.S_oeis_a270516.score n X) : 1 < OMA.S_oeis_a270516.a n
```

- `OMA.S_oeis_a270516.weight_prime_pow` · line 1380 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.weight_prime_pow {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
  0 ≤ OMA.S_oeis_a270516.weight (p ^ k) ∧ OMA.S_oeis_a270516.weight (p ^ k) ≤ OMA.S_oeis_a270516.weight (p ^ (2 + k))
```

- `OMA.S_oeis_a270516.weight_nonneg` · line 1392 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.weight_nonneg (m : ℕ) : 0 ≤ OMA.S_oeis_a270516.weight m
```

- `OMA.S_oeis_a270516.weight_square_mul` · line 1401 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.weight_square_mul {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
  OMA.S_oeis_a270516.weight m ≤ OMA.S_oeis_a270516.weight (d ^ 2 * m)
```

- `OMA.S_oeis_a270516.weight_root` · line 1417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.weight_root {s : ℕ} {t : ℤ} (hs : s % 24 = 11) (ht : ↑s ∣ t ^ 2 + 6) :
  2 ≤ OMA.S_oeis_a270516.weight s ∧ (¬Nat.Prime s → 2 < OMA.S_oeis_a270516.weight s)
```

- `OMA.S_oeis_a270516.Good.weight_le` · line 1461 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.Good.weight_le {m : ℕ} (h : OMA.S_oeis_a270516.Good m) (hm : m % 24 = 11) :
  2 ≤ OMA.S_oeis_a270516.weight m
```

- `OMA.S_oeis_a270516.Double.weight_lt` · line 1472 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.Double.weight_lt {m : ℕ} (h : OMA.S_oeis_a270516.Double m) (hm : m % 24 = 11) :
  2 < OMA.S_oeis_a270516.weight m
```

- `OMA.S_oeis_a270516.two_iff_score` · line 1483 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.two_iff_score {n X : ℕ} (hX : ∀ (x : ℕ), x < X ↔ OMA.S_oeis_a270516.Q x ≤ n) :
  1 < OMA.S_oeis_a270516.a n ↔ 2 < OMA.S_oeis_a270516.score n X
```

- `OMA.S_oeis_a270516.jacobi_complement` · line 1502 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.jacobi_complement {m d e : ℕ} (hm : m % 24 = 11) (he : d * e = m) :
  jacobiSym (-6) d = jacobiSym (-6) e
```

- `OMA.S_oeis_a270516.weight_split` · line 1513 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.weight_split {m : ℕ} (hm : m % 24 = 11) :
  OMA.S_oeis_a270516.weight m = 2 * OMA.S_oeis_a270516.smallWeight m
```

- `OMA.S_oeis_a270516.exists_beyond` · line 1537 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.exists_beyond (n : ℕ) : ∃ x, n < OMA.S_oeis_a270516.Q x
```

- `OMA.S_oeis_a270516.lt_width` · line 1545 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.lt_width (n x : ℕ) : x < OMA.S_oeis_a270516.width n ↔ OMA.S_oeis_a270516.Q x ≤ n
```

- `OMA.S_oeis_a270516.hit_iff` · line 1560 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.hit_iff {n x : ℕ} (hx : OMA.S_oeis_a270516.Q x ≤ n) (d : ℕ) :
  OMA.S_oeis_a270516.hit n d x ↔
    d ^ 2 ≤ 24 * (n - OMA.S_oeis_a270516.Q x) + 11 ∧ d ∣ 24 * (n - OMA.S_oeis_a270516.Q x) + 11
```

- `OMA.S_oeis_a270516.smallWeight_as_sum` · line 1566 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.smallWeight_as_sum {n x : ℕ} (hx : OMA.S_oeis_a270516.Q x ≤ n) :
  OMA.S_oeis_a270516.smallWeight (24 * (n - OMA.S_oeis_a270516.Q x) + 11) =
    ∑ d ∈ Finset.range ((24 * n + 11).sqrt + 1), if OMA.S_oeis_a270516.hit n d x then jacobiSym (-6) d else 0
```

- `OMA.S_oeis_a270516.score_eq_signedCount` · line 1594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.score_eq_signedCount (n : ℕ) :
  OMA.S_oeis_a270516.score n (OMA.S_oeis_a270516.width n) = 2 * OMA.S_oeis_a270516.signedCount n
```

- `OMA.S_oeis_a270516.two_iff_signedCount` · line 1610 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.two_iff_signedCount (n : ℕ) : 1 < OMA.S_oeis_a270516.a n ↔ 1 < OMA.S_oeis_a270516.signedCount n
```

- `OMA.S_oeis_a270516.solved_range` · line 1614 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.solved_range {n : ℕ} (h : n ≤ 1000000) :
  0 < OMA.S_oeis_a270516.a n ∧ (1428 < n ∧ OMA.S_oeis_a270516.a n = 1 ↔ n ∈ OMA.S_oeis_a270516.listed)
```

- `OMA.S_oeis_a270516.reduction_iff` · line 1623 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a270516.reduction_iff :
  (∀ (n : ℕ), 0 < OMA.S_oeis_a270516.a n) ∧ {n | 1428 < n ∧ OMA.S_oeis_a270516.a n = 1} = OMA.S_oeis_a270516.listed ↔
    ∀ (n : ℕ), 1000000 < n → 1 < OMA.S_oeis_a270516.signedCount n
```

### [`test.lean`](lean/unverified/test.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `z_bounds` · line 37 · unverified · axioms unavailable

```lean
lemma z_bounds (z : ℤ) : z ≤ z * (3 * z + 2) ∧ -z ≤ z * (3 * z + 2)
```

- `cast_R` · line 43 · unverified · axioms unavailable

```lean
lemma cast_R (z : ℤ) : (R z : ℤ) = z * (3 * z + 2)
```

- `mem_reps_iff` · line 47 · unverified · axioms unavailable

```lean
lemma mem_reps_iff (n x y : ℕ) (z : ℤ) :
    (x, y, z) ∈ reps n ↔ n = Q x + T y + R z
```

- `reps_finite` · line 52 · unverified · axioms unavailable

```lean
lemma reps_finite (n : ℕ) : (reps n).Finite
```

- `small_bounds` · line 67 · unverified · axioms unavailable

```lean
lemma small_bounds {n x y : ℕ} {z : ℤ} (hn : n ≤ 78610) (h : (x, y, z) ∈ reps n) :
    x < 17 ∧ y < 397 ∧ -162 ≤ z ∧ z ≤ 162
```

- `certificate` · line 116 · unverified · axioms unavailable

```lean
lemma certificate :
    xm.1 &&& low 78611 = low 78611 ∧
    (xm.2 ||| low 1429) &&& low 78611 = low 78611 ^^^ exceptions
```

- `Valid.congr` · line 127 · unverified · axioms unavailable

```lean
lemma Valid.congr {p : Masks} {n : ℕ} {S U : α → Prop} (h : Valid p n S)
    (e : ∀ a, S a ↔ U a) : Valid p n U
```

- `valid_merge` · line 131 · unverified · axioms unavailable

```lean
lemma valid_merge {p q : Masks} {n : ℕ} {S U : α → Prop}
    (hp : Valid p n S) (hq : Valid q n U) (hd : ∀ a, S a → U a → False) :
    Valid (merge p q) n (fun a => S a ∨ U a)
```

- `valid_collect` · line 149 · unverified · axioms unavailable

```lean
lemma valid_collect {f : ℕ → Masks} {n : ℕ} {S : ℕ → α → Prop}
    (h : ∀ i, Valid (f i) n (S i))
    (hd : ∀ i j a, S i a → S j a → i = j) (k : ℕ) :
    Valid (collect f k) n (fun a => ∃ i < k, S i a)
```

- `valid_zbox` · line 170 · unverified · axioms unavailable

```lean
lemma valid_zbox (r n : ℕ) :
    Valid (zbox r) n (fun z : ℤ => -(r : ℤ) ≤ z ∧ z ≤ (r : ℤ) ∧ n = R z)
```

- `valid_shift` · line 188 · unverified · axioms unavailable

```lean
lemma valid_shift {p : Masks} {S : α → Prop} {v : α → ℕ}
    (h : ∀ m, Valid p m (fun a => S a ∧ m = v a)) (i k n : ℕ) :
    Valid (shift p k) n
      (fun t : ℕ × α => t.1 = i ∧ S t.2 ∧ n = k + v t.2)
```

- `valid_step` · line 207 · unverified · axioms unavailable

```lean
lemma valid_step {p : Masks} {S : α → Prop} {v : α → ℕ}
    (h : ∀ m, Valid p m (fun a => S a ∧ m = v a)) (u : ℕ → ℕ) (k n : ℕ) :
    Valid (collect (fun i => shift p (u i)) k) n
      (fun t : ℕ × α => (t.1 < k ∧ S t.2) ∧ n = u t.1 + v t.2)
```

- `valid_ybox` · line 216 · unverified · axioms unavailable

```lean
lemma valid_ybox (r y n : ℕ) :
    Valid (ybox r y) n (fun t : ℕ × ℤ =>
      (t.1 < y ∧ -(r : ℤ) ≤ t.2 ∧ t.2 ≤ (r : ℤ)) ∧ n = T t.1 + R t.2)
```

- `valid_xm` · line 223 · unverified · axioms unavailable

```lean
lemma valid_xm (n : ℕ) (hn : n ≤ 78610) :
    Valid xm n (fun t => t ∈ reps n)
```

- `bit_listed` · line 237 · unverified · axioms unavailable

```lean
lemma bit_listed (n : ℕ) : exceptions.testBit n = true ↔ n ∈ listed
```

- `listed_bounds` · line 243 · unverified · axioms unavailable

```lean
lemma listed_bounds {n : ℕ} (h : n ∈ listed) : 1428 < n ∧ n ≤ 78610
```

- `bit_low` · line 247 · unverified · axioms unavailable

```lean
lemma bit_low (k n : ℕ) : (low k).testBit n = decide (n < k)
```

- `pos_small` · line 250 · unverified · axioms unavailable

```lean
lemma pos_small {n : ℕ} (hn : n ≤ 78610) : 0 < a n
```

- `unique_small` · line 256 · unverified · axioms unavailable

```lean
lemma unique_small {n : ℕ} (hl : 1428 < n) (hu : n ≤ 78610) :
    a n = 1 ↔ n ∈ listed
```

- `reduce_to_tail` · line 270 · unverified · axioms unavailable

```lean
lemma reduce_to_tail (ht : ∀ n : ℕ, 78610 < n → 1 < a n) :
    (∀ n : ℕ, 0 < a n) ∧ {n : ℕ | 1428 < n ∧ a n = 1} = listed
```

- `short_pair` · line 288 · unverified · axioms unavailable

```lean
lemma short_pair (m : ℕ) (hm : 0 < m) (t : ℤ) :
    ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧ u ≡ t * v [ZMOD (m : ℤ)] ∧
      u ^ 2 ≤ ((Nat.sqrt (2*m) : ℕ) : ℤ) ^ 2 ∧
      (2*v) ^ 2 ≤ ((Nat.sqrt (2*m) : ℕ) : ℤ) ^ 2
```

- `sq_mod_four` · line 327 · unverified · axioms unavailable

```lean
lemma sq_mod_four (u : ℤ) : u^2 % 4 = 0 ∨ u^2 % 4 = 1
```

- `sq_mod_three` · line 333 · unverified · axioms unavailable

```lean
lemma sq_mod_three (u : ℤ) : u^2 % 3 = 0 ∧ u % 3 = 0 ∨ u^2 % 3 = 1 ∧ u % 3 ≠ 0
```

- `sq_mod_eight` · line 339 · unverified · axioms unavailable

```lean
lemma sq_mod_eight (u : ℤ) :
    u^2 % 8 = 1 ∧ u % 2 = 1 ∨ (u^2 % 8 = 0 ∨ u^2 % 8 = 4) ∧ u % 2 = 0
```

- `small_norm` · line 346 · unverified · axioms unavailable

```lean
lemma small_norm (m : ℕ) (hm : m % 24 = 11) (t : ℤ) (ht : (m : ℤ) ∣ t^2 + 6) :
    ∃ u v : ℤ, u ≡ t*v [ZMOD (m : ℤ)] ∧ (m : ℤ) ∣ u^2 + 6*v^2 ∧ 0 < u^2 + 6*v^2 ∧ u^2 + 6*v^2 < 5*m
```

- `linked_form` · line 362 · unverified · axioms unavailable

```lean
lemma linked_form (m : ℕ) (hm : m % 24 = 11) {t : ℤ} (ht : (m : ℤ) ∣ t^2 + 6) :
    ∃ a b : ℤ, (m : ℤ) = 2*a^2 + 3*b^2 ∧ (m : ℤ) ∣ 2*a-t*b
```

- `form_of_root` · line 393 · unverified · axioms unavailable

```lean
lemma form_of_root (m : ℕ) (hm : m % 24 = 11) {t : ℤ} (ht : (m : ℤ) ∣ t^2 + 6) :
    ∃ a b : ℤ, (m : ℤ) = 2*a^2 + 3*b^2
```

- `twice_T` · line 398 · unverified · axioms unavailable

```lean
lemma twice_T (y : ℕ) : 2 * (T y : ℤ) = (y : ℤ) * (y+1)
```

- `completion` · line 403 · unverified · axioms unavailable

```lean
lemma completion (r y : ℕ) (z : ℤ) :
    r = T y + R z ↔ 24*(r : ℤ) + 11 = 2*(2*(3*z+1))^2 + 3*(2*(y : ℤ)+1)^2
```

- `normalize_form` · line 408 · unverified · axioms unavailable

```lean
lemma normalize_form {r : ℕ} {a b : ℤ}
    (he : 24*(r : ℤ) + 11 = 2*a^2 + 3*b^2) : ∃ y z, r = T y + R z ∧ b.natAbs = 2*y+1
```

- `form_to_pair` · line 428 · unverified · axioms unavailable

```lean
lemma form_to_pair {r : ℕ} {a b : ℤ}
    (he : 24*(r : ℤ) + 11 = 2*a^2 + 3*b^2) : ∃ y z, r = T y + R z
```

- `mod_of_square_factor` · line 435 · unverified · axioms unavailable

```lean
lemma mod_of_square_factor {m s : ℕ} {d : ℤ} (hm : m % 24 = 11)
    (hd : (m : ℤ) = d^2*s) : s % 24 = 11
```

- `pair_of_good` · line 458 · unverified · axioms unavailable

```lean
lemma pair_of_good {r : ℕ} (h : Good (24*r+11)) : ∃ y z, r = T y + R z
```

- `primitive_form` · line 466 · unverified · axioms unavailable

```lean
lemma primitive_form {m : ℕ} {a b : ℤ} (he : (m : ℤ) = 2*a^2 + 3*b^2) (hb : b % 2 = 1) :
    ∃ (d : ℤ) (s : ℕ) (t A B : ℤ), (m : ℤ) = d^2*s ∧ (s : ℤ) ∣ t^2+6 ∧
      (s : ℤ) = 2*A^2 + 3*B^2 ∧ a = d*A ∧ b = d*B
```

- `good_of_form` · line 497 · unverified · axioms unavailable

```lean
lemma good_of_form {m : ℕ} {a b : ℤ} (he : (m : ℤ) = 2*a^2 + 3*b^2) (hb : b % 2 = 1) :
    Good m
```

- `good_iff` · line 502 · unverified · axioms unavailable

```lean
lemma good_iff (r : ℕ) : Good (24*r+11) ↔ ∃ y z, r = T y + R z
```

- `good_remainder_iff` · line 510 · unverified · axioms unavailable

```lean
lemma good_remainder_iff {n x : ℕ} (h : Q x ≤ n) :
    Good (24*(n-Q x)+11) ↔ ∃ y z, (x,y,z) ∈ reps n
```

- `two_of_good` · line 515 · unverified · axioms unavailable

```lean
lemma two_of_good {n x x' : ℕ} (hx : Q x ≤ n) (hx' : Q x' ≤ n) (hne : x ≠ x')
    (h : Good (24*(n-Q x)+11)) (h' : Good (24*(n-Q x')+11)) : 1 < a n
```

- `good_of_root` · line 522 · unverified · axioms unavailable

```lean
lemma good_of_root (m : ℕ) (t : ℤ) (h : (m : ℤ) ∣ t^2+6) : Good m
```

- `jacobi_eleven` · line 525 · unverified · axioms unavailable

```lean
lemma jacobi_eleven {m : ℕ} (hm : m % 24 = 11) : jacobiSym (-6) m = 1
```

- `inert_iff` · line 532 · unverified · axioms unavailable

```lean
lemma inert_iff {p : ℕ} (hp : p.Prime) :
    jacobiSym (-6) p = -1 ↔ 12 < p % 24
```

- `square_mod_squarefree` · line 550 · unverified · axioms unavailable

```lean
lemma square_mod_squarefree {s : ℕ} (hs : Squarefree s)
    (h : ∀ p : ℕ, p.Prime → p ∣ s → jacobiSym (-6) p ≠ -1) :
    IsSquare ((-6 : ℤ) : ZMod s)
```

- `small_inert` · line 576 · unverified · axioms unavailable

```lean
lemma small_inert {s p : ℕ} (hs : s % 24 = 11) (hp : p.Prime)
    (hd : p ∣ s) (hj : jacobiSym (-6) p = -1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ s ∧ jacobiSym (-6) q = -1 ∧ q^2 ≤ s
```

- `root_iff_square` · line 590 · unverified · axioms unavailable

```lean
lemma root_iff_square (s : ℕ) :
    (∃ t : ℤ, (s : ℤ) ∣ t^2+6) ↔ IsSquare ((-6 : ℤ) : ZMod s)
```

- `factor_parity` · line 604 · unverified · axioms unavailable

```lean
lemma factor_parity {m d s : ℕ} (hm : m ≠ 0) (he : m = d^2*s) (p : ℕ) :
    Even (m.factorization p) ↔ Even (s.factorization p)
```

- `Good.even` · line 612 · unverified · axioms unavailable

```lean
lemma Good.even {m p : ℕ} (h : Good m) (hm : m ≠ 0) (hp : p.Prime)
    (hi : 12 < p % 24) : Even (m.factorization p)
```

- `good_sieve_iff` · line 627 · unverified · axioms unavailable

```lean
lemma good_sieve_iff {m : ℕ} (hm : m % 24 = 11) :
    Good m ↔ ∀ p : ℕ, p.Prime → 12 < p % 24 → p^2 ≤ m → Even (m.factorization p)
```

- `blocked_at` · line 647 · unverified · axioms unavailable

```lean
lemma blocked_at {n x p : ℕ} (hp : p.Prime) (hb : 23 < p) (hc : p ≡ 13 [MOD 24])
    (hn : n ≡ Q x + (23*p-11)/24 [MOD p^2]) (hx : Q x ≤ n) :
    ¬ Good (24*(n-Q x)+11)
```

- `blocking_progression` · line 667 · unverified · axioms unavailable

```lean
lemma blocking_progression (k : ℕ) :
    ∃ m r : ℕ, 0 < m ∧ ∀ n, n ≡ r [MOD m] →
      ∀ x < k, Q x ≤ n → ¬ Good (24*(n-Q x)+11)
```

- `no_fixed_cutoff` · line 687 · unverified · axioms unavailable

```lean
lemma no_fixed_cutoff (k B : ℕ) :
    ∃ n > B, ∀ x y z, (x,y,z) ∈ reps n → k ≤ x
```

- `Q_mono` · line 697 · unverified · axioms unavailable

```lean
lemma Q_mono : Monotone Q
```

- `Q_mod` · line 701 · unverified · axioms unavailable

```lean
lemma Q_mod {i j p : ℕ} (h : i ≡ j [MOD p]) : Q i ≡ Q j [MOD p]
```

- `avoid_one` · line 704 · unverified · axioms unavailable

```lean
lemma avoid_one {p n x : ℕ} (hp : p.Prime) (ht : 3 < p)
    (h : x ≡ (if p ∣ 24*n+11 then 1 else 0) [MOD p]) (hx : Q x ≤ n) :
    ¬p ∣ 24*(n-Q x)+11
```

- `avoid_finite` · line 720 · unverified · axioms unavailable

```lean
lemma avoid_finite (n : ℕ) (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime ∧ 12 < p % 24)
    (hn : Q (2 * ∏ p ∈ S, p) ≤ n) :
    ∃ x x' : ℕ, x < x' ∧ Q x' ≤ n ∧
      ∀ p ∈ S, (¬p ∣ 24*(n-Q x)+11) ∧ (¬p ∣ 24*(n-Q x')+11)
```

- `million_certificate` · line 744 · unverified · axioms unavailable

```lean
lemma million_certificate :
    ((box 578 1415 22).2 ||| low 78611) &&& low 1000001 = low 1000001
```

- `two_through_million` · line 748 · unverified · axioms unavailable

```lean
lemma two_through_million {n : ℕ} (hl : 78610 < n) (hu : n ≤ 1000000) : 1 < a n
```

- `Many.count` · line 764 · unverified · axioms unavailable

```lean
lemma Many.count {m k r x : ℕ} (h : Many m k) (hm : m = 24*r+11) :
    k ≤ a (Q x + r)
```

- `rotate_extra` · line 783 · unverified · axioms unavailable

```lean
lemma rotate_extra {m B : ℕ} {a b : ℤ} (hm : 0 < m)
    (he : (m : ℤ) = 2*a^2+3*b^2) (hB : 2*m < 1+6*B^2) :
    ¬ (1+6*B^2 : ℕ) ∣ (4*(B : ℤ)*a+(1-6*(B : ℤ)^2)*b).natAbs
```

- `Many.more` · line 801 · unverified · axioms unavailable

```lean
lemma Many.more {m k B : ℕ} (h : Many m (k+1)) (hm : 0 < m)
    (hB : 2*m < 1+6*B^2) : Many ((1+6*B^2)^2*m) (k+2)
```

- `Many.amplify` · line 831 · unverified · axioms unavailable

```lean
lemma Many.amplify {m : ℕ} (h : Many m 1) (hm : 0 < m)
    {M : ℕ} (hM : 0 < M) (k : ℕ) :
    ∃ l : ℕ, m ≤ l ∧ l ≡ m [MOD M] ∧ Many l (k+1)
```

- `many_prime` · line 846 · unverified · axioms unavailable

```lean
lemma many_prime {p : ℕ} (hp : p.Prime) (hc : p % 24 = 11) : Many p 1
```

- `unit_shift` · line 854 · unverified · axioms unavailable

```lean
lemma unit_shift (n : ℕ) {M : ℕ} (hM : 0 < M) :
    ∃ x r : ℕ, Q x + r ≡ n [MOD M] ∧ Nat.Coprime (24*r+11) (24*M)
```

- `many_in_progression` · line 891 · unverified · axioms unavailable

```lean
lemma many_in_progression (n M B k : ℕ) (hM : 0 < M) :
    ∃ N > B, N ≡ n [MOD M] ∧ k < a N
```

- `linked_coprime` · line 912 · unverified · axioms unavailable

```lean
lemma linked_coprime {s : ℕ} {a b t : ℤ} (hs : s % 24 = 11)
    (ht : (s : ℤ) ∣ t^2+6) (he : (s : ℤ) = 2*a^2+3*b^2) (hl : (s : ℤ) ∣ 2*a-t*b) :
    IsCoprime (s : ℤ) b
```

- `many_of_pair` · line 926 · unverified · axioms unavailable

```lean
lemma many_of_pair {s : ℕ} {a b c e : ℤ} (h : (s : ℤ) = 2*a^2+3*b^2)
    (h' : (s : ℤ) = 2*c^2+3*e^2) (hd : b.natAbs ≠ e.natAbs) : Many s 2
```

- `many_of_two_roots` · line 941 · unverified · axioms unavailable

```lean
lemma many_of_two_roots {s : ℕ} {t w : ℤ} (hs : s % 24 = 11)
    (ht : (s : ℤ) ∣ t^2+6) (hw : (s : ℤ) ∣ w^2+6)
    (hd : ¬(s : ℤ) ∣ w-t) (ha : ¬(s : ℤ) ∣ w+t) : Many s 2
```

- `no_double_root` · line 971 · unverified · axioms unavailable

```lean
lemma no_double_root {s d : ℕ} {t : ℤ} (hs : s % 24 = 11)
    (ht : (s : ℤ) ∣ t^2+6) (hd : d ∣ s) (hb : 1 < d) : ¬ (d : ℤ) ∣ 2*t
```

- `many_coprime_factors` · line 986 · unverified · axioms unavailable

```lean
lemma many_coprime_factors {s u v : ℕ} {t : ℤ} (hs : s % 24 = 11) (ht : (s : ℤ) ∣ t^2+6)
    (he : s = u*v) (hu : 1 < u) (hv : 1 < v) (hc : Nat.Coprime u v) : Many s 2
```

- `many_composite` · line 1015 · unverified · axioms unavailable

```lean
lemma many_composite {s : ℕ} {t : ℤ} (hs : s % 24 = 11) (ht : (s : ℤ) ∣ t^2+6)
    (hn : ¬s.Prime) : Many s 2
```

- `Many.scale` · line 1051 · unverified · axioms unavailable

```lean
lemma Many.scale {m s k : ℕ} {d : ℤ} (h : Many s k) (hm : m ≠ 0)
    (hd : (m : ℤ) = d^2*s) : Many m k
```

- `two_of_double` · line 1066 · unverified · axioms unavailable

```lean
lemma two_of_double {n x : ℕ} (hx : Q x ≤ n)
    (h : Double (24*(n-Q x)+11)) : 1 < a n
```

- `prime_det_bound` · line 1073 · unverified · axioms unavailable

```lean
lemma prime_det_bound {p : ℕ} {a b c e : ℤ} (hp : 0 < p)
    (h : (p : ℤ) = 2*a^2+3*b^2) (h' : (p : ℤ) = 2*c^2+3*e^2)
    (hd : (p : ℤ) ∣ a*e-b*c) : b^2 = e^2
```

- `prime_form_unique` · line 1091 · unverified · axioms unavailable

```lean
lemma prime_form_unique {p : ℕ} {a b c e : ℤ} (hp : p.Prime) (hb : 2 < p)
    (h : (p : ℤ) = 2*a^2+3*b^2) (h' : (p : ℤ) = 2*c^2+3*e^2) : b^2 = e^2
```

- `same_squarefree_prime` · line 1104 · unverified · axioms unavailable

```lean
lemma same_squarefree_prime {m p q : ℕ} {d e : ℤ} (hm : m ≠ 0)
    (hp : p.Prime) (hq : q.Prime) (h : (m : ℤ) = d^2*p) (h' : (m : ℤ) = e^2*q) :
    p = q
```

- `unique_abs_of_not_double` · line 1115 · unverified · axioms unavailable

```lean
lemma unique_abs_of_not_double {m : ℕ} {a b c e : ℤ} (hm : m % 24 = 11)
    (hn : ¬ Double m) (h : (m : ℤ) = 2*a^2+3*b^2)
    (h' : (m : ℤ) = 2*c^2+3*e^2) (hb : b % 2 = 1) (he : e % 2 = 1) : b^2 = e^2
```

- `unique_pair_of_not_double` · line 1128 · unverified · axioms unavailable

```lean
lemma unique_pair_of_not_double {r y y' : ℕ} {z z' : ℤ}
    (hn : ¬ Double (24*r+11)) (h : r = T y + R z) (h' : r = T y' + R z') :
    y = y' ∧ z = z'
```

- `two_iff` · line 1143 · unverified · axioms unavailable

```lean
lemma two_iff (n : ℕ) :
    1 < a n ↔ (∃ x x', x ≠ x' ∧ Pass n x ∧ Pass n x') ∨
      ∃ x, Q x ≤ n ∧ Double (24*(n-Q x)+11)
```

### [`try.lean`](lean/unverified/try.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

No named theorems or lemmas found.
