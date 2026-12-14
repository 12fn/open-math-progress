# oeis-a270616

A270616: Number of ordered ways to write n as the sum of a positive square, the square of a triangular number, and a generalized pentagonal

[Left to Solve](https://lefttosolve.com/p/oeis-a270616) · [OEIS A270616](https://oeis.org/A270616)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-14T11:22:25Z
- Time spent · 15 min
- Outcome · capacity → released

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** Unrecorded.

**Dead-end summary.**

No surviving summary.

**Logged details.**

- 2026-12-14T11:22:28Z · released · 15m

**Lean files.** [`q.lean`](lean/unverified/q.lean), [`test.lean`](lean/unverified/test.lean)

## Lemma index

### [`q.lean`](lean/unverified/q.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

No named theorems or lemmas found.

### [`test.lean`](lean/unverified/test.lean)

**unverified — fails.**

First error

> unknown module prefix 'Plausible'

- `merge` · line 56 · unverified · axioms unavailable

```lean
theorem merge {a b : Masks} {R S : ℕ → α → Prop}
    (ha : Sound a R) (hb : Sound b S) (h : ∀ m x, R m x → S m x → False) :
    Sound (a.join b) (fun m x => R m x ∨ S m x)
```

- `Sound.mono` · line 76 · unverified · axioms unavailable

```lean
theorem Sound.mono {a : Masks} {R S : ℕ → α → Prop}
    (ha : Sound a R) (h : ∀ m x, R m x → S m x) : Sound a S
```

- `extend` · line 90 · unverified · axioms unavailable

```lean
theorem extend {a : Masks} {R : ℕ → α → Prop} (ha : Sound a R) (d : ℕ) :
    Sound (a.shift d) (Extend R d)
```

- `adjoin_sound` · line 106 · unverified · axioms unavailable

```lean
theorem adjoin_sound {a : Masks} {R : ℕ → α → Prop} (ha : Sound a R)
    {f : ℕ → ℕ} (hf : StrictMono f) (r : ℕ) :
    Sound (adjoin a f r) (fun m x => ∃ i < r, Extend R (f i) m x)
```

- `pent_nonneg` · line 122 · unverified · axioms unavailable

```lean
theorem pent_nonneg (z : ℤ) : 0 ≤ pent z
```

- `seed_sound` · line 132 · unverified · axioms unavailable

```lean
theorem seed_sound (r : ℕ) : Sound ⟨seed r,0⟩ (fun m g : ℕ => m = g ∧ ∃ z, (g : ℤ) = pent z)
```

- `quartic_inc` · line 155 · unverified · axioms unavailable

```lean
theorem quartic_inc : StrictMono quartic
```

- `sq_inc` · line 162 · unverified · axioms unavailable

```lean
theorem sq_inc : StrictMono positiveSq
```

- `cert_sound` · line 169 · unverified · axioms unavailable

```lean
theorem cert_sound (p t s : ℕ) :
    Sound (cert p t s) (fun n (x : ℕ × ℕ × ℕ) => P n x.1 x.2.1 x.2.2)
```

- `finite_reps` · line 178 · unverified · axioms unavailable

```lean
theorem finite_reps (n : ℕ) : Set.Finite {x : ℕ × ℕ × ℕ | P n x.1 x.2.1 x.2.2}
```

- `bit_excluded` · line 191 · unverified · axioms unavailable

```lean
theorem bit_excluded {n : ℕ} (hn : 0 < n) (he : excluded.testBit n) : n ∈ exceptional
```

- `certify` · line 200 · unverified · axioms unavailable

```lean
theorem certify {b : Masks} {N : ℕ} (hs : Sound b (fun n (x : ℕ × ℕ × ℕ) => P n x.1 x.2.1 x.2.2))
    (hc : check b N) {n : ℕ} (hn : 0 < n) (hlt : n < N) : Statement n
```

- `rectangle` · line 221 · unverified · axioms unavailable

```lean
lemma rectangle (q : ℕ) : q < ((2*q).sqrt+1)*((q/2).sqrt+1)
```

- `sq_diff` · line 230 · unverified · axioms unavailable

```lean
lemma sq_diff {a b c : ℕ} (ha : a < c.sqrt+1) (hb : b < c.sqrt+1) :
    ((a : ℤ)-b)^2 ≤ c
```

- `short_vector` · line 236 · unverified · axioms unavailable

```lean
lemma short_vector {q : ℕ} (hq : q % 24 = 1) (r : ℤ) :
    ∃ u v : ℤ, (q : ℤ) ∣ u-r*v ∧ 0 < u^2+6*v^2 ∧ u^2+6*v^2 < 5*q
```

- `norm_mod` · line 263 · unverified · axioms unavailable

```lean
lemma norm_mod (u v : ℤ) :
    (u^2+6*v^2)%3 ≠ 2 ∧ (u^2+6*v^2)%8 ≠ 3 ∧
    ((u^2+6*v^2)%4 = 0 → u%2 = 0 ∧ v%2 = 0) ∧
    ((u^2+6*v^2)%4 = 1 → v%2 = 0)
```

- `vector` · line 281 · unverified · axioms unavailable

```lean
lemma vector {q : ℕ} (hq : q % 24 = 1) {r : ℤ} (hr : (q : ℤ) ∣ r^2+6) :
    ∃ u v : ℤ, (q : ℤ) ∣ u-r*v ∧ u^2+6*v^2 = q
```

- `vector_coprime` · line 314 · unverified · axioms unavailable

```lean
lemma vector_coprime {q r u v : ℤ} (hq : 1 < q) (hr : q ∣ r^2+6)
    (hu : q ∣ u-r*v) (hn : u^2+6*v^2 = q) : IsCoprime q v
```

- `canonical_pent` · line 322 · unverified · axioms unavailable

```lean
lemma canonical_pent {m : ℕ} {w : ℤ} (h : 24*(m : ℤ)+1 = w^2) :
    ∃ z : ℤ, (m : ℤ) = pent z
```

- `Root.witness` · line 353 · unverified · axioms unavailable

```lean
lemma Root.witness {n : ℕ} (a : Root n) : ∃ x, Link a x
```

- `same_den` · line 390 · unverified · axioms unavailable

```lean
lemma same_den {q p : ℕ} {u v m s : ℤ} (hm : 0 < m)
    (hv : IsCoprime (q : ℤ) v) (hu : IsCoprime (p : ℤ) u)
    (he : s*q = m*v^2) (hf : s*p = m*u^2) : q = p
```

- `same_signed` · line 402 · unverified · axioms unavailable

```lean
lemma same_signed {q u v w z r s : ℤ} (hc : IsCoprime q v)
    (h : q ∣ u-r*v) (k : q ∣ w-s*z) (hu : u^2 = w^2) (hv : v^2 = z^2) :
    q ∣ r-s ∨ q ∣ r+s
```

- `matching` · line 426 · unverified · axioms unavailable

```lean
theorem matching {n : ℕ} {a b : Root n} {x : ℕ × ℕ × ℕ} (h : Link a x) (k : Link b x) :
    MatchRoot a b
```

- `two_of_roots` · line 438 · unverified · axioms unavailable

```lean
theorem two_of_roots {n : ℕ} (a b : Root n) (hd : ¬ MatchRoot a b) : Statement n
```

- `det_zero` · line 447 · unverified · axioms unavailable

```lean
lemma det_zero {q u v w z r : ℤ} (hq : 0 < q)
    (he : u^2+6*v^2 = q) (hf : w^2+6*z^2 = q)
    (h : q ∣ u-r*v) (k : q ∣ w-r*z) : v^2 = z^2
```

- `single_link` · line 465 · unverified · axioms unavailable

```lean
lemma single_link {n : ℕ} {a b : Root n} {x y : ℕ × ℕ × ℕ}
    (h : Link a x) (k : Link b y) (he : MatchRoot a b) : x = y
```

- `of_primitive` · line 486 · unverified · axioms unavailable

```lean
lemma of_primitive {q u v : ℤ} (he : u^2+6*v^2 = q) (h : IsCoprime u v) :
    ∃ r : ℤ, q ∣ r^2+6 ∧ q ∣ u-r*v
```

- `scale_out` · line 496 · unverified · axioms unavailable

```lean
lemma scale_out {x y : ℤ} (hy : y ≠ 0) :
    ∃ (d : ℕ) (u v : ℤ), 0 < d ∧ IsCoprime u v ∧ x = d*u ∧ y = d*v
```

- `residue_of_scale` · line 507 · unverified · axioms unavailable

```lean
lemma residue_of_scale {d q : ℕ} (h : (d^2*q)%24 = 1) : q%24 = 1
```

- `pent_disc` · line 525 · unverified · axioms unavailable

```lean
lemma pent_disc (z : ℤ) : 24*pent z + 1 = (6*z-1)^2
```

- `linked` · line 534 · unverified · axioms unavailable

```lean
lemma linked {n : ℕ} {x : ℕ × ℕ × ℕ} (hp : P n x.1 x.2.1 x.2.2) :
    ∃ a : Root n, Link a x
```

- `criterion` · line 562 · unverified · axioms unavailable

```lean
theorem criterion (n : ℕ) : 1 < a n ↔ ∃ b c : Root n, ¬ MatchRoot b c
```

- `coprime_cast` · line 578 · unverified · axioms unavailable

```lean
lemma coprime_cast {a b : ℕ} (h : a.Coprime b) : IsCoprime (a : ℤ) (b : ℤ)
```

- `lift_sq` · line 581 · unverified · axioms unavailable

```lean
lemma lift_sq {m : ℕ} (hm : m.Coprime 24) (hr : HasRoot m) : HasRoot (m^2)
```

- `combine_roots` · line 594 · unverified · axioms unavailable

```lean
lemma combine_roots {p k : ℕ} {u v : ℤ} (hc : p.Coprime k)
    (hu : (p : ℤ) ∣ u^2+6) (hv : (k : ℤ) ∣ v^2+6) :
    ∃ r : ℤ, ((p*k : ℕ) : ℤ) ∣ r^2+6 ∧ (p : ℤ) ∣ r-u ∧ (k : ℤ) ∣ r-v
```

- `root_prime` · line 616 · unverified · axioms unavailable

```lean
lemma root_prime {p : ℕ} (hp : p.Prime) (h : jacobiSym (-6) p = 1) : HasRoot p
```

- `root_of_pass` · line 628 · unverified · axioms unavailable

```lean
lemma root_of_pass {m : ℕ} (hm : 0 < m) (hc : m.Coprime 24)
    (hj : jacobiSym (-6) m = 1) (hs : Pass m) : HasRoot m
```
