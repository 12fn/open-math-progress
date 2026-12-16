# oeis-a338024.R1.H3

[Left to Solve](https://lefttosolve.com/p/oeis-a338024.R1.H3) · [OEIS A338024](https://oeis.org/A338024)

Status · **filed**

## Filed work

- [Pull request 292957](https://github.com/lefttosolve2/open-math-agents/pull/292957) · `proofs/oeis-a338024.R1.H3.lean`

## Attempts

### Attempt 1

- Date in UTC · 2026-12-14T08:28:47Z
- Time spent · 7 min
- Outcome · queued

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** Unrecorded.

**Dead-end summary.**

No surviving summary.

**Logged details.**

- 2026-12-14T08:28:47Z · queued · 7m · proof

**Lean files.** [`Combined.lean`](lean/unverified/Combined.lean), [`Pred.lean`](lean/Pred.lean), [`Sample.lean`](lean/Sample.lean), [`Unique.lean`](lean/unverified/Unique.lean)

## Lemma index

### [`Combined.lean`](lean/unverified/Combined.lean)

**unverified (not standalone, imports `Unique.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Unique'

- `extend_at` · line 10 · unverified · axioms unavailable

```lean
lemma extend_at {n : ℕ} (hn : n ≤ 9) (s : Config n) (k : Fin n) :
    extend hn s (k.castLE hn) = s k
```

- `extend_update` · line 13 · unverified · axioms unavailable

```lean
lemma extend_update {n : ℕ} (hn : n ≤ 9) (s : Config n) (k : Fin n) (v : Fin 4) :
    extend hn (Function.update s k v) = Function.update (extend hn s) (k.castLE hn) v
```

- `Path.extend` · line 27 · unverified · axioms unavailable

```lean
lemma Path.extend {n : ℕ} {s t : Config n} {ks : List (Fin n)} (hp : Path s t ks)
    (hn : n ≤ 9) : Path (extend hn s) (extend hn t) (ks.map (Fin.castLE hn))
```

- `Path.distance` · line 40 · unverified · axioms unavailable

```lean
lemma Path.distance (hb : ∀ s, BaseCert.good s) {s t : Config 9} {ks : List (Fin 9)}
    (hp : Path s t ks) :
    BaseCert.potential (BaseCert.encode t) ≤ BaseCert.potential (BaseCert.encode s) + ks.length
```

- `base_values` · line 53 · unverified · axioms unavailable

```lean
theorem base_values : ∀ n : Fin 9,
    BaseCert.potential (BaseCert.encode (extend (show n.val ≤ 9 by omega) (fun _ : Fin n.val => 1))) = predicted n.val
```

- `extend_zero` · line 57 · unverified · axioms unavailable

```lean
lemma extend_zero {n : ℕ} (hn : n ≤ 9) : extend hn (fun _ => 0) = (fun _ => 0)
```

- `zero_distance` · line 61 · unverified · axioms unavailable

```lean
lemma zero_distance : BaseCert.potential (BaseCert.encode (fun _ => 0)) = 0
```

- `small_lower` · line 63 · unverified · axioms unavailable

```lean
lemma small_lower (hb : ∀ s, BaseCert.good s) {n : ℕ} (hn : n < 9)
    {ks : List (Fin n)} (hp : Path (fun _ => 0) (fun _ => 1) ks) : predicted n ≤ ks.length
```

- `path_of_timed` · line 70 · unverified · axioms unavailable

```lean
lemma path_of_timed {n : ℕ} (m : ℕ) (f : Fin (m+1) → Config n)
    (hs : ∀ i : Fin m, Step (f i.castSucc) (f i.succ)) :
    ∃ ks : List (Fin n), ks.length = m ∧ Path (f 0) (f (Fin.last m)) ks
```

- `walk_distance` · line 85 · unverified · axioms unavailable

```lean
lemma walk_distance (hb : ∀ s, BaseCert.good s) {m : ℕ} {u : Config 9}
    (h : ∃ f : Fin (m+1) → Config 9, f 0 = (fun _ => 0) ∧ f (Fin.last m) = u ∧
      ∀ i : Fin m, Step (f i.castSucc) (f i.succ)) :
    BaseCert.potential (BaseCert.encode u) ≤ m
```

- `gate_check` · line 98 · unverified · axioms unavailable

```lean
theorem gate_check : ∀ s : Fin 512,
    894 ≤ BaseCert.potential (BaseCert.encode (gateConfig s)) + 1 +
      BaseCert.potential (BaseCert.encode (fun i => 1-gateConfig s i))
```

- `gate_bound` · line 102 · unverified · axioms unavailable

```lean
lemma gate_bound (u : Config 9) (hu : ∀ i, u i ≠ 0 ∧ u i ≠ 1) :
    894 ≤ BaseCert.potential (BaseCert.encode u) + 1 +
      BaseCert.potential (BaseCert.encode (fun i => 1-u i))
```

- `ten_lower` · line 124 · unverified · axioms unavailable

```lean
lemma ten_lower (hb : ∀ s, BaseCert.good s) {m : ℕ} (h : Solvable 10 m) : 894 ≤ m
```

- `path_lower` · line 136 · unverified · axioms unavailable

```lean
theorem path_lower (hg : ∀ s, Cert.good s) (hb : ∀ s, BaseCert.good s)
    (n : ℕ) {ks : List (Fin n)} (hp : Path (fun _ => 0) (fun _ => 1) ks) :
    predicted n ≤ ks.length
```

- `solvable_lower` · line 161 · unverified · axioms unavailable

```lean
theorem solvable_lower (hg : ∀ s, Cert.good s) (hb : ∀ s, BaseCert.good s)
    {n m : ℕ} (h : Solvable n m) : predicted n ≤ m
```

- `OMA.solution` · line 167 · unverified · axioms unavailable

```lean
theorem OMA.solution : OMA.R_oeis_a338024_R1.H3
```

### [`Pred.lean`](lean/Pred.lean)

**verified.**

- `Lower.predicted_posrec` · line 19 · verified · axioms `Quot.sound`, `propext`

```lean
Lower.predicted_posrec (n : ℕ) (hn : 11 ≤ n) :
  Lower.predicted n = Lower.predicted (n - 2) + 2 * Lower.predicted (n - 3) + 2 * Lower.predicted (n - 4) + 32
```

- `Lower.predicted_base` · line 24 · verified · axioms `propext`

```lean
Lower.predicted_base (n : ℕ) :
  n < 12 → ↑(Lower.predicted n) = [0, 1, 6, 15, 28, 57, 98, 179, 304, 521, 894, 1519].getD n 0
```

- `Lower.predicted_tail` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.predicted_tail (n : ℕ) (hn : 11 < n) :
  ↑(Lower.predicted n) =
    ↑(Lower.predicted (n - 1)) + ↑(Lower.predicted (n - 2)) + ↑(Lower.predicted (n - 3)) -
      2 * ↑(Lower.predicted (n - 5))
```

### [`Sample.lean`](lean/Sample.lean)

**verified.**

- `Cert.compareRows_bound` · line 51 · verified · axioms `Quot.sound`, `propext`

```lean
Cert.compareRows_bound {s t : Cert.Code} {w : ℤ} (h : Cert.compareRows s t w) (p : Cert.Profile) (hp : p ≠ 0) :
  Cert.potential t p ≤ Cert.potential s p + w
```

- `Cert.good_of_check` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_of_check {s : Cert.Code} (h : Cert.checkBoard s) : Cert.good s
```

- `Cert.push_nonzero` · line 74 · verified · axioms `propext`

```lean
Cert.push_nonzero (c : Cert.Peg) (p : Cert.Profile) : Cert.push c p ≠ 0
```

- `Cert.push_single` · line 75 · verified · axioms `propext`

```lean
Cert.push_single (c : Cert.Peg) : Cert.push c (Cert.push c 0) = Cert.push c 0
```

- `Cert.rel_base` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.rel_base (c : Cert.Peg) (p : Cert.Profile) : Cert.rel c (Cert.push c p) (Cert.push (c + 1) p)
```

- `Cert.rel_closure_check` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.rel_closure_check (c : Cert.Peg) (p : Cert.Profile) :
  ((Cert.adj c p).all fun q =>
      decide (∀ (r : Cert.Peg), r ≠ c → r ≠ c + 1 → Cert.rel c (Cert.push r p) (Cert.push r q))) =
    true
```

- `Cert.rel_push` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.rel_push {c : Cert.Peg} {p q : Cert.Profile} (h : Cert.rel c p q) (r : Cert.Peg) (h₁ : r ≠ c) (h₂ : r ≠ c + 1) :
  Cert.rel c (Cert.push r p) (Cert.push r q)
```

- `Cert.good_0` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_0 (i : Fin 64) : Cert.checkBoard ⟨0 + ↑i, ⋯⟩
```

### [`Unique.lean`](lean/unverified/Unique.lean)

**unverified — fails.**

First error

> unknown module prefix 'Core'

- `eq_predicted` · line 7 · unverified · axioms unavailable

```lean
theorem eq_predicted (f : ℕ → ℤ)
    (init : ∀ n < 12, f n =
      ([0, 1, 6, 15, 28, 57, 98, 179, 304, 521, 894, 1519] : List ℤ).getD n 0)
    (rec : ∀ n > 11, f n = f (n-1) + f (n-2) + f (n-3) - 2*f (n-5))
    (n : ℕ) : f n = (predicted n : ℤ)
```

### [`oeis-a338024.R1.H3.lean`](../../../../filed/proofs/oeis-a338024.R1.H3.lean)

**verified.**

- `Cert.compareRows_bound` · line 89 · verified · axioms `Quot.sound`, `propext`

```lean
Cert.compareRows_bound {s t : Cert.Code} {w : ℤ} (h : Cert.compareRows s t w) (p : Cert.Profile) (hp : p ≠ 0) :
  Cert.potential t p ≤ Cert.potential s p + w
```

- `Cert.good_of_check` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_of_check {s : Cert.Code} (h : Cert.checkBoard s) : Cert.good s
```

- `Cert.push_nonzero` · line 116 · verified · axioms `propext`

```lean
Cert.push_nonzero (c : Cert.Peg) (p : Cert.Profile) : Cert.push c p ≠ 0
```

- `Cert.push_single` · line 119 · verified · axioms `propext`

```lean
Cert.push_single (c : Cert.Peg) : Cert.push c (Cert.push c 0) = Cert.push c 0
```

- `Cert.rel_base` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.rel_base (c : Cert.Peg) (p : Cert.Profile) : Cert.rel c (Cert.push c p) (Cert.push (c + 1) p)
```

- `Cert.rel_closure_check` · line 125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.rel_closure_check (c : Cert.Peg) (p : Cert.Profile) :
  ((Cert.adj c p).all fun q =>
      decide (∀ (r : Cert.Peg), r ≠ c → r ≠ c + 1 → Cert.rel c (Cert.push r p) (Cert.push r q))) =
    true
```

- `Cert.rel_push` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.rel_push {c : Cert.Peg} {p q : Cert.Profile} (h : Cert.rel c p q) (r : Cert.Peg) (h₁ : r ≠ c) (h₂ : r ≠ c + 1) :
  Cert.rel c (Cert.push r p) (Cert.push r q)
```

- `Cert.good_0` · line 137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_0 (i : Fin 64) : Cert.checkBoard ⟨0 + ↑i, ⋯⟩
```

- `Cert.good_1` · line 140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_1 (i : Fin 64) : Cert.checkBoard ⟨64 + ↑i, ⋯⟩
```

- `Cert.good_2` · line 143 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_2 (i : Fin 64) : Cert.checkBoard ⟨128 + ↑i, ⋯⟩
```

- `Cert.good_3` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_3 (i : Fin 64) : Cert.checkBoard ⟨192 + ↑i, ⋯⟩
```

- `Cert.good_4` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_4 (i : Fin 64) : Cert.checkBoard ⟨256 + ↑i, ⋯⟩
```

- `Cert.good_5` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_5 (i : Fin 64) : Cert.checkBoard ⟨320 + ↑i, ⋯⟩
```

- `Cert.good_6` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_6 (i : Fin 64) : Cert.checkBoard ⟨384 + ↑i, ⋯⟩
```

- `Cert.good_7` · line 158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_7 (i : Fin 64) : Cert.checkBoard ⟨448 + ↑i, ⋯⟩
```

- `Cert.good_8` · line 161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_8 (i : Fin 64) : Cert.checkBoard ⟨512 + ↑i, ⋯⟩
```

- `Cert.good_9` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_9 (i : Fin 64) : Cert.checkBoard ⟨576 + ↑i, ⋯⟩
```

- `Cert.good_10` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_10 (i : Fin 64) : Cert.checkBoard ⟨640 + ↑i, ⋯⟩
```

- `Cert.good_11` · line 170 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_11 (i : Fin 64) : Cert.checkBoard ⟨704 + ↑i, ⋯⟩
```

- `Cert.good_12` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_12 (i : Fin 64) : Cert.checkBoard ⟨768 + ↑i, ⋯⟩
```

- `Cert.good_13` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_13 (i : Fin 64) : Cert.checkBoard ⟨832 + ↑i, ⋯⟩
```

- `Cert.good_14` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_14 (i : Fin 64) : Cert.checkBoard ⟨896 + ↑i, ⋯⟩
```

- `Cert.good_15` · line 182 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_15 (i : Fin 64) : Cert.checkBoard ⟨960 + ↑i, ⋯⟩
```

- `Cert.good_16` · line 185 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_16 (i : Fin 64) : Cert.checkBoard ⟨1024 + ↑i, ⋯⟩
```

- `Cert.good_17` · line 188 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_17 (i : Fin 64) : Cert.checkBoard ⟨1088 + ↑i, ⋯⟩
```

- `Cert.good_18` · line 191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_18 (i : Fin 64) : Cert.checkBoard ⟨1152 + ↑i, ⋯⟩
```

- `Cert.good_19` · line 194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_19 (i : Fin 64) : Cert.checkBoard ⟨1216 + ↑i, ⋯⟩
```

- `Cert.good_20` · line 197 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_20 (i : Fin 64) : Cert.checkBoard ⟨1280 + ↑i, ⋯⟩
```

- `Cert.good_21` · line 200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_21 (i : Fin 64) : Cert.checkBoard ⟨1344 + ↑i, ⋯⟩
```

- `Cert.good_22` · line 203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_22 (i : Fin 64) : Cert.checkBoard ⟨1408 + ↑i, ⋯⟩
```

- `Cert.good_23` · line 206 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_23 (i : Fin 64) : Cert.checkBoard ⟨1472 + ↑i, ⋯⟩
```

- `Cert.good_24` · line 209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_24 (i : Fin 64) : Cert.checkBoard ⟨1536 + ↑i, ⋯⟩
```

- `Cert.good_25` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_25 (i : Fin 64) : Cert.checkBoard ⟨1600 + ↑i, ⋯⟩
```

- `Cert.good_26` · line 215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_26 (i : Fin 64) : Cert.checkBoard ⟨1664 + ↑i, ⋯⟩
```

- `Cert.good_27` · line 218 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_27 (i : Fin 64) : Cert.checkBoard ⟨1728 + ↑i, ⋯⟩
```

- `Cert.good_28` · line 221 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_28 (i : Fin 64) : Cert.checkBoard ⟨1792 + ↑i, ⋯⟩
```

- `Cert.good_29` · line 224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_29 (i : Fin 64) : Cert.checkBoard ⟨1856 + ↑i, ⋯⟩
```

- `Cert.good_30` · line 227 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_30 (i : Fin 64) : Cert.checkBoard ⟨1920 + ↑i, ⋯⟩
```

- `Cert.good_31` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_31 (i : Fin 64) : Cert.checkBoard ⟨1984 + ↑i, ⋯⟩
```

- `Cert.good_32` · line 233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_32 (i : Fin 64) : Cert.checkBoard ⟨2048 + ↑i, ⋯⟩
```

- `Cert.good_33` · line 236 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_33 (i : Fin 64) : Cert.checkBoard ⟨2112 + ↑i, ⋯⟩
```

- `Cert.good_34` · line 239 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_34 (i : Fin 64) : Cert.checkBoard ⟨2176 + ↑i, ⋯⟩
```

- `Cert.good_35` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_35 (i : Fin 64) : Cert.checkBoard ⟨2240 + ↑i, ⋯⟩
```

- `Cert.good_36` · line 245 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_36 (i : Fin 64) : Cert.checkBoard ⟨2304 + ↑i, ⋯⟩
```

- `Cert.good_37` · line 248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_37 (i : Fin 64) : Cert.checkBoard ⟨2368 + ↑i, ⋯⟩
```

- `Cert.good_38` · line 251 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_38 (i : Fin 64) : Cert.checkBoard ⟨2432 + ↑i, ⋯⟩
```

- `Cert.good_39` · line 254 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_39 (i : Fin 64) : Cert.checkBoard ⟨2496 + ↑i, ⋯⟩
```

- `Cert.good_40` · line 257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_40 (i : Fin 64) : Cert.checkBoard ⟨2560 + ↑i, ⋯⟩
```

- `Cert.good_41` · line 260 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_41 (i : Fin 64) : Cert.checkBoard ⟨2624 + ↑i, ⋯⟩
```

- `Cert.good_42` · line 263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_42 (i : Fin 64) : Cert.checkBoard ⟨2688 + ↑i, ⋯⟩
```

- `Cert.good_43` · line 266 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_43 (i : Fin 64) : Cert.checkBoard ⟨2752 + ↑i, ⋯⟩
```

- `Cert.good_44` · line 269 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_44 (i : Fin 64) : Cert.checkBoard ⟨2816 + ↑i, ⋯⟩
```

- `Cert.good_45` · line 272 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_45 (i : Fin 64) : Cert.checkBoard ⟨2880 + ↑i, ⋯⟩
```

- `Cert.good_46` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_46 (i : Fin 64) : Cert.checkBoard ⟨2944 + ↑i, ⋯⟩
```

- `Cert.good_47` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_47 (i : Fin 64) : Cert.checkBoard ⟨3008 + ↑i, ⋯⟩
```

- `Cert.good_48` · line 281 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_48 (i : Fin 64) : Cert.checkBoard ⟨3072 + ↑i, ⋯⟩
```

- `Cert.good_49` · line 284 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_49 (i : Fin 64) : Cert.checkBoard ⟨3136 + ↑i, ⋯⟩
```

- `Cert.good_50` · line 287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_50 (i : Fin 64) : Cert.checkBoard ⟨3200 + ↑i, ⋯⟩
```

- `Cert.good_51` · line 290 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_51 (i : Fin 64) : Cert.checkBoard ⟨3264 + ↑i, ⋯⟩
```

- `Cert.good_52` · line 293 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_52 (i : Fin 64) : Cert.checkBoard ⟨3328 + ↑i, ⋯⟩
```

- `Cert.good_53` · line 296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_53 (i : Fin 64) : Cert.checkBoard ⟨3392 + ↑i, ⋯⟩
```

- `Cert.good_54` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_54 (i : Fin 64) : Cert.checkBoard ⟨3456 + ↑i, ⋯⟩
```

- `Cert.good_55` · line 302 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_55 (i : Fin 64) : Cert.checkBoard ⟨3520 + ↑i, ⋯⟩
```

- `Cert.good_56` · line 305 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_56 (i : Fin 64) : Cert.checkBoard ⟨3584 + ↑i, ⋯⟩
```

- `Cert.good_57` · line 308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_57 (i : Fin 64) : Cert.checkBoard ⟨3648 + ↑i, ⋯⟩
```

- `Cert.good_58` · line 311 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_58 (i : Fin 64) : Cert.checkBoard ⟨3712 + ↑i, ⋯⟩
```

- `Cert.good_59` · line 314 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_59 (i : Fin 64) : Cert.checkBoard ⟨3776 + ↑i, ⋯⟩
```

- `Cert.good_60` · line 317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_60 (i : Fin 64) : Cert.checkBoard ⟨3840 + ↑i, ⋯⟩
```

- `Cert.good_61` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_61 (i : Fin 64) : Cert.checkBoard ⟨3904 + ↑i, ⋯⟩
```

- `Cert.good_62` · line 323 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_62 (i : Fin 64) : Cert.checkBoard ⟨3968 + ↑i, ⋯⟩
```

- `Cert.good_63` · line 326 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_63 (i : Fin 64) : Cert.checkBoard ⟨4032 + ↑i, ⋯⟩
```

- `Cert.good_all` · line 329 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_all (s : Cert.Code) : Cert.good s
```

- `BaseCert.primary_0` · line 470 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_0 (i : Fin 16) : BaseCert.primaryGood ⟨0 + ↑i, ⋯⟩
```

- `BaseCert.primary_1` · line 473 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_1 (i : Fin 16) : BaseCert.primaryGood ⟨16 + ↑i, ⋯⟩
```

- `BaseCert.primary_2` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_2 (i : Fin 16) : BaseCert.primaryGood ⟨32 + ↑i, ⋯⟩
```

- `BaseCert.primary_3` · line 479 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_3 (i : Fin 16) : BaseCert.primaryGood ⟨48 + ↑i, ⋯⟩
```

- `BaseCert.primary_4` · line 482 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_4 (i : Fin 16) : BaseCert.primaryGood ⟨64 + ↑i, ⋯⟩
```

- `BaseCert.primary_5` · line 485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_5 (i : Fin 16) : BaseCert.primaryGood ⟨80 + ↑i, ⋯⟩
```

- `BaseCert.primary_6` · line 488 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_6 (i : Fin 16) : BaseCert.primaryGood ⟨96 + ↑i, ⋯⟩
```

- `BaseCert.primary_7` · line 491 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_7 (i : Fin 16) : BaseCert.primaryGood ⟨112 + ↑i, ⋯⟩
```

- `BaseCert.primary_8` · line 494 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_8 (i : Fin 16) : BaseCert.primaryGood ⟨128 + ↑i, ⋯⟩
```

- `BaseCert.primary_9` · line 497 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_9 (i : Fin 16) : BaseCert.primaryGood ⟨144 + ↑i, ⋯⟩
```

- `BaseCert.primary_10` · line 500 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_10 (i : Fin 16) : BaseCert.primaryGood ⟨160 + ↑i, ⋯⟩
```

- `BaseCert.primary_11` · line 503 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_11 (i : Fin 16) : BaseCert.primaryGood ⟨176 + ↑i, ⋯⟩
```

- `BaseCert.primary_12` · line 506 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_12 (i : Fin 16) : BaseCert.primaryGood ⟨192 + ↑i, ⋯⟩
```

- `BaseCert.primary_13` · line 509 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_13 (i : Fin 16) : BaseCert.primaryGood ⟨208 + ↑i, ⋯⟩
```

- `BaseCert.primary_14` · line 512 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_14 (i : Fin 16) : BaseCert.primaryGood ⟨224 + ↑i, ⋯⟩
```

- `BaseCert.primary_15` · line 515 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_15 (i : Fin 16) : BaseCert.primaryGood ⟨240 + ↑i, ⋯⟩
```

- `BaseCert.primary_all` · line 518 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_all (s : Fin 256) : BaseCert.primaryGood s
```

- `BaseCert.secondary_0` · line 543 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_0 (i : Fin 64) : BaseCert.secondaryGood ⟨0 + ↑i, ⋯⟩
```

- `BaseCert.secondary_1` · line 546 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_1 (i : Fin 64) : BaseCert.secondaryGood ⟨64 + ↑i, ⋯⟩
```

- `BaseCert.secondary_2` · line 549 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_2 (i : Fin 64) : BaseCert.secondaryGood ⟨128 + ↑i, ⋯⟩
```

- `BaseCert.secondary_3` · line 552 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_3 (i : Fin 64) : BaseCert.secondaryGood ⟨192 + ↑i, ⋯⟩
```

- `BaseCert.secondary_4` · line 555 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_4 (i : Fin 64) : BaseCert.secondaryGood ⟨256 + ↑i, ⋯⟩
```

- `BaseCert.secondary_5` · line 558 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_5 (i : Fin 64) : BaseCert.secondaryGood ⟨320 + ↑i, ⋯⟩
```

- `BaseCert.secondary_6` · line 561 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_6 (i : Fin 64) : BaseCert.secondaryGood ⟨384 + ↑i, ⋯⟩
```

- `BaseCert.secondary_7` · line 564 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_7 (i : Fin 64) : BaseCert.secondaryGood ⟨448 + ↑i, ⋯⟩
```

- `BaseCert.secondary_8` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_8 (i : Fin 64) : BaseCert.secondaryGood ⟨512 + ↑i, ⋯⟩
```

- `BaseCert.secondary_9` · line 570 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_9 (i : Fin 64) : BaseCert.secondaryGood ⟨576 + ↑i, ⋯⟩
```

- `BaseCert.secondary_10` · line 573 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_10 (i : Fin 64) : BaseCert.secondaryGood ⟨640 + ↑i, ⋯⟩
```

- `BaseCert.secondary_11` · line 576 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_11 (i : Fin 64) : BaseCert.secondaryGood ⟨704 + ↑i, ⋯⟩
```

- `BaseCert.secondary_12` · line 579 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_12 (i : Fin 64) : BaseCert.secondaryGood ⟨768 + ↑i, ⋯⟩
```

- `BaseCert.secondary_13` · line 582 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_13 (i : Fin 64) : BaseCert.secondaryGood ⟨832 + ↑i, ⋯⟩
```

- `BaseCert.secondary_14` · line 585 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_14 (i : Fin 64) : BaseCert.secondaryGood ⟨896 + ↑i, ⋯⟩
```

- `BaseCert.secondary_15` · line 588 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_15 (i : Fin 64) : BaseCert.secondaryGood ⟨960 + ↑i, ⋯⟩
```

- `BaseCert.secondary_16` · line 591 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_16 (i : Fin 64) : BaseCert.secondaryGood ⟨1024 + ↑i, ⋯⟩
```

- `BaseCert.secondary_17` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_17 (i : Fin 64) : BaseCert.secondaryGood ⟨1088 + ↑i, ⋯⟩
```

- `BaseCert.secondary_18` · line 597 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_18 (i : Fin 64) : BaseCert.secondaryGood ⟨1152 + ↑i, ⋯⟩
```

- `BaseCert.secondary_19` · line 600 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_19 (i : Fin 64) : BaseCert.secondaryGood ⟨1216 + ↑i, ⋯⟩
```

- `BaseCert.secondary_20` · line 603 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_20 (i : Fin 64) : BaseCert.secondaryGood ⟨1280 + ↑i, ⋯⟩
```

- `BaseCert.secondary_21` · line 606 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_21 (i : Fin 64) : BaseCert.secondaryGood ⟨1344 + ↑i, ⋯⟩
```

- `BaseCert.secondary_22` · line 609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_22 (i : Fin 64) : BaseCert.secondaryGood ⟨1408 + ↑i, ⋯⟩
```

- `BaseCert.secondary_23` · line 612 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_23 (i : Fin 64) : BaseCert.secondaryGood ⟨1472 + ↑i, ⋯⟩
```

- `BaseCert.secondary_24` · line 615 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_24 (i : Fin 64) : BaseCert.secondaryGood ⟨1536 + ↑i, ⋯⟩
```

- `BaseCert.secondary_25` · line 618 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_25 (i : Fin 64) : BaseCert.secondaryGood ⟨1600 + ↑i, ⋯⟩
```

- `BaseCert.secondary_26` · line 621 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_26 (i : Fin 64) : BaseCert.secondaryGood ⟨1664 + ↑i, ⋯⟩
```

- `BaseCert.secondary_27` · line 624 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_27 (i : Fin 64) : BaseCert.secondaryGood ⟨1728 + ↑i, ⋯⟩
```

- `BaseCert.secondary_28` · line 627 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_28 (i : Fin 64) : BaseCert.secondaryGood ⟨1792 + ↑i, ⋯⟩
```

- `BaseCert.secondary_29` · line 630 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_29 (i : Fin 64) : BaseCert.secondaryGood ⟨1856 + ↑i, ⋯⟩
```

- `BaseCert.secondary_30` · line 633 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_30 (i : Fin 64) : BaseCert.secondaryGood ⟨1920 + ↑i, ⋯⟩
```

- `BaseCert.secondary_31` · line 636 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_31 (i : Fin 64) : BaseCert.secondaryGood ⟨1984 + ↑i, ⋯⟩
```

- `BaseCert.secondary_32` · line 639 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_32 (i : Fin 64) : BaseCert.secondaryGood ⟨2048 + ↑i, ⋯⟩
```

- `BaseCert.secondary_33` · line 642 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_33 (i : Fin 64) : BaseCert.secondaryGood ⟨2112 + ↑i, ⋯⟩
```

- `BaseCert.secondary_34` · line 645 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_34 (i : Fin 64) : BaseCert.secondaryGood ⟨2176 + ↑i, ⋯⟩
```

- `BaseCert.secondary_35` · line 648 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_35 (i : Fin 64) : BaseCert.secondaryGood ⟨2240 + ↑i, ⋯⟩
```

- `BaseCert.secondary_36` · line 651 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_36 (i : Fin 64) : BaseCert.secondaryGood ⟨2304 + ↑i, ⋯⟩
```

- `BaseCert.secondary_37` · line 654 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_37 (i : Fin 64) : BaseCert.secondaryGood ⟨2368 + ↑i, ⋯⟩
```

- `BaseCert.secondary_38` · line 657 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_38 (i : Fin 64) : BaseCert.secondaryGood ⟨2432 + ↑i, ⋯⟩
```

- `BaseCert.secondary_39` · line 660 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_39 (i : Fin 64) : BaseCert.secondaryGood ⟨2496 + ↑i, ⋯⟩
```

- `BaseCert.secondary_40` · line 663 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_40 (i : Fin 64) : BaseCert.secondaryGood ⟨2560 + ↑i, ⋯⟩
```

- `BaseCert.secondary_41` · line 666 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_41 (i : Fin 64) : BaseCert.secondaryGood ⟨2624 + ↑i, ⋯⟩
```

- `BaseCert.secondary_42` · line 669 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_42 (i : Fin 64) : BaseCert.secondaryGood ⟨2688 + ↑i, ⋯⟩
```

- `BaseCert.secondary_43` · line 672 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_43 (i : Fin 64) : BaseCert.secondaryGood ⟨2752 + ↑i, ⋯⟩
```

- `BaseCert.secondary_44` · line 675 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_44 (i : Fin 64) : BaseCert.secondaryGood ⟨2816 + ↑i, ⋯⟩
```

- `BaseCert.secondary_45` · line 678 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_45 (i : Fin 64) : BaseCert.secondaryGood ⟨2880 + ↑i, ⋯⟩
```

- `BaseCert.secondary_46` · line 681 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_46 (i : Fin 64) : BaseCert.secondaryGood ⟨2944 + ↑i, ⋯⟩
```

- `BaseCert.secondary_47` · line 684 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_47 (i : Fin 64) : BaseCert.secondaryGood ⟨3008 + ↑i, ⋯⟩
```

- `BaseCert.secondary_48` · line 687 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_48 (i : Fin 64) : BaseCert.secondaryGood ⟨3072 + ↑i, ⋯⟩
```

- `BaseCert.secondary_49` · line 690 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_49 (i : Fin 64) : BaseCert.secondaryGood ⟨3136 + ↑i, ⋯⟩
```

- `BaseCert.secondary_50` · line 693 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_50 (i : Fin 64) : BaseCert.secondaryGood ⟨3200 + ↑i, ⋯⟩
```

- `BaseCert.secondary_51` · line 696 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_51 (i : Fin 64) : BaseCert.secondaryGood ⟨3264 + ↑i, ⋯⟩
```

- `BaseCert.secondary_52` · line 699 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_52 (i : Fin 64) : BaseCert.secondaryGood ⟨3328 + ↑i, ⋯⟩
```

- `BaseCert.secondary_53` · line 702 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_53 (i : Fin 64) : BaseCert.secondaryGood ⟨3392 + ↑i, ⋯⟩
```

- `BaseCert.secondary_54` · line 705 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_54 (i : Fin 64) : BaseCert.secondaryGood ⟨3456 + ↑i, ⋯⟩
```

- `BaseCert.secondary_55` · line 708 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_55 (i : Fin 64) : BaseCert.secondaryGood ⟨3520 + ↑i, ⋯⟩
```

- `BaseCert.secondary_56` · line 711 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_56 (i : Fin 64) : BaseCert.secondaryGood ⟨3584 + ↑i, ⋯⟩
```

- `BaseCert.secondary_57` · line 714 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_57 (i : Fin 64) : BaseCert.secondaryGood ⟨3648 + ↑i, ⋯⟩
```

- `BaseCert.secondary_58` · line 717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_58 (i : Fin 64) : BaseCert.secondaryGood ⟨3712 + ↑i, ⋯⟩
```

- `BaseCert.secondary_59` · line 720 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_59 (i : Fin 64) : BaseCert.secondaryGood ⟨3776 + ↑i, ⋯⟩
```

- `BaseCert.secondary_60` · line 723 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_60 (i : Fin 64) : BaseCert.secondaryGood ⟨3840 + ↑i, ⋯⟩
```

- `BaseCert.secondary_61` · line 726 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_61 (i : Fin 64) : BaseCert.secondaryGood ⟨3904 + ↑i, ⋯⟩
```

- `BaseCert.secondary_62` · line 729 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_62 (i : Fin 64) : BaseCert.secondaryGood ⟨3968 + ↑i, ⋯⟩
```

- `BaseCert.secondary_63` · line 732 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_63 (i : Fin 64) : BaseCert.secondaryGood ⟨4032 + ↑i, ⋯⟩
```

- `BaseCert.secondary_all` · line 735 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_all (s : Fin 4096) : BaseCert.secondaryGood s
```

- `BaseCert.encode_split` · line 816 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.encode_split (s : BaseCert.Board) :
  ↑(BaseCert.encode s) = ↑(BaseCert.encodeSmall (BaseCert.low s)) + 64 * ↑(Cert.encode (BaseCert.high s))
```

- `BaseCert.potential_split` · line 829 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.potential_split (s : BaseCert.Board) :
  BaseCert.potential (BaseCert.encode s) =
    BaseCert.offset (Cert.encode (BaseCert.high s)) +
      BaseCert.layer (BaseCert.shape (Cert.encode (BaseCert.high s))) (BaseCert.encodeSmall (BaseCert.low s))
```

- `BaseCert.clear_cases` · line 839 · verified · axioms `propext`

```lean
BaseCert.clear_cases (c v : Fin 4) : v ≠ c → v ≠ c + 1 → v = c + 2 ∨ v = c + 3
```

- `BaseCert.clearSmall_surjective` · line 843 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.clearSmall_surjective (c : Fin 4) (s : Fin 3 → Fin 4) (h : ∀ (i : Fin 3), s i ≠ c ∧ s i ≠ c + 1) :
  ∃ b, BaseCert.clearSmall c b = s
```

- `BaseCert.board_good` · line 859 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.board_good (hp : ∀ (r : Fin 256), BaseCert.primaryGood r) (hs : ∀ (s : Fin 4096), BaseCert.secondaryGood s)
  (s : BaseCert.Board) (k : Fin 9) (hl : OMA.S_oeis_a338024.Legal s k) :
  BaseCert.potential (BaseCert.encode (Function.update s k (s k + 1))) ≤ BaseCert.potential (BaseCert.encode s) + 1
```

- `BaseCert.good_from_blocks` · line 908 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.good_from_blocks (hp : ∀ (r : Fin 256), BaseCert.primaryGood r)
  (hs : ∀ (s : Fin 4096), BaseCert.secondaryGood s) (s : BaseCert.Code) : BaseCert.good s
```

- `BaseCert.good_all` · line 919 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.good_all (s : BaseCert.Code) : BaseCert.good s
```

- `Lower.profile_ne_zero` · line 932 · verified · axioms `propext`

```lean
Lower.profile_ne_zero {n : ℕ} (s : Lower.Config (n + 1)) : Lower.profile s ≠ 0
```

- `Lower.profile_tower` · line 937 · verified · axioms `propext`

```lean
Lower.profile_tower (n : ℕ) (c : Fin 4) : (Lower.profile fun x => c) = Cert.push c 0
```

- `Lower.profile_update` · line 947 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.profile_update {n : ℕ} (s : Lower.Config n) (k : Fin n) (h : OMA.S_oeis_a338024.Legal s k) :
  Cert.rel (s k) (Lower.profile s) (Lower.profile (Function.update s k (s k + 1)))
```

- `Lower.path_of_timed` · line 983 · verified · axioms `propext`

```lean
Lower.path_of_timed {n : ℕ} (m : ℕ) (f : Fin (m + 1) → Lower.Config n)
  (hs : ∀ (i : Fin m), OMA.S_oeis_a338024.Step (f i.castSucc) (f i.succ)) :
  ∃ ks, ks.length = m ∧ Lower.Path (f 0) (f (Fin.last m)) ks
```

- `Lower.path_of_solvable` · line 1000 · verified · axioms `propext`

```lean
Lower.path_of_solvable {n m : ℕ} (h : OMA.S_oeis_a338024.Solvable n m) :
  ∃ ks, ks.length = m ∧ Lower.Path (fun x => 0) (fun x => 1) ks
```

- `Lower.suffix_update_lt` · line 1018 · verified · axioms `Quot.sound`, `propext`

```lean
Lower.suffix_update_lt {n : ℕ} (d : ℕ) (s : Lower.Config n) (k : Fin n) (h : ↑k < d) (v : Fin 4) :
  Lower.suffix d (Function.update s k v) = Lower.suffix d s
```

- `Lower.suffix_update_ge` · line 1030 · verified · axioms `Quot.sound`, `propext`

```lean
Lower.suffix_update_ge {n : ℕ} (d : ℕ) (s : Lower.Config n) (k : Fin n) (h : d ≤ ↑k) (v : Fin 4) :
  Lower.suffix d (Function.update s k v) = Function.update (Lower.suffix d s) ⟨↑k - d, ⋯⟩ v
```

- `Lower.Path.trim` · line 1047 · verified · axioms `Quot.sound`, `propext`

```lean
Lower.Path.trim {n : ℕ} {s t : Lower.Config n} {ks : List (Fin n)} (hp : Lower.Path s t ks) (d : ℕ) :
  Lower.Path (Lower.suffix d s) (Lower.suffix d t) (List.filterMap (Lower.trimMove d) ks)
```

- `Lower.weight_small` · line 1077 · verified · axioms none

```lean
Lower.weight_small (k : Fin 6) : Lower.diskWeight k = Cert.weight k
```

- `Lower.step_pot` · line 1081 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.step_pot (hg : ∀ (s : Cert.Code), Cert.good s) {n : ℕ} (hn : 0 < n) (s : Lower.Config (6 + n)) (k : Fin (6 + n))
  (hl : OMA.S_oeis_a338024.Legal s k) : Lower.pot (Function.update s k (s k + 1)) ≤ Lower.pot s + Lower.diskWeight k
```

- `Lower.weighted_count` · line 1135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.weighted_count {n : ℕ} (ks : List (Fin n)) :
  (List.map Lower.diskWeight ks).sum =
    ↑ks.length - ↑(Lower.count 2 ks) - 2 * ↑(Lower.count 3 ks) - 2 * ↑(Lower.count 4 ks)
```

- `Lower.Path.weighted` · line 1146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.Path.weighted {n : ℕ} (hg : ∀ (s : Cert.Code), Cert.good s) (hn : 0 < n) {s t : Lower.Config (6 + n)}
  {ks : List (Fin (6 + n))} (hp : Lower.Path s t ks) : Lower.pot t ≤ Lower.pot s + (List.map Lower.diskWeight ks).sum
```

- `Lower.weighted_lower` · line 1158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.weighted_lower (hg : ∀ (s : Cert.Code), Cert.good s) {n : ℕ} (hn : 0 < n) {ks : List (Fin (6 + n))}
  (hp : Lower.Path (fun x => 0) (fun x => 1) ks) :
  ↑ks.length ≥ 32 + ↑(Lower.count 2 ks) + 2 * ↑(Lower.count 3 ks) + 2 * ↑(Lower.count 4 ks)
```

- `Lower.Path.timed` · line 1183 · verified · axioms `propext`

```lean
Lower.Path.timed {n : ℕ} {s t : Lower.Config n} {ks : List (Fin n)} (hp : Lower.Path s t ks) :
  ∃ f, f 0 = s ∧ f (Fin.last ks.length) = t ∧ ∀ (i : Fin ks.length), OMA.S_oeis_a338024.Step (f i.castSucc) (f i.succ)
```

- `Lower.Path.solvable` · line 1204 · verified · axioms `propext`

```lean
Lower.Path.solvable {n : ℕ} {ks : List (Fin n)} (hp : Lower.Path (fun x => 0) (fun x => 1) ks) :
  OMA.S_oeis_a338024.Solvable n ks.length
```

- `Lower.predicted_posrec` · line 1229 · verified · axioms `Quot.sound`, `propext`

```lean
Lower.predicted_posrec (n : ℕ) (hn : 11 ≤ n) :
  Lower.predicted n = Lower.predicted (n - 2) + 2 * Lower.predicted (n - 3) + 2 * Lower.predicted (n - 4) + 32
```

- `Lower.predicted_base` · line 1236 · verified · axioms `propext`

```lean
Lower.predicted_base (n : ℕ) :
  n < 12 → ↑(Lower.predicted n) = [0, 1, 6, 15, 28, 57, 98, 179, 304, 521, 894, 1519].getD n 0
```

- `Lower.predicted_tail` · line 1243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.predicted_tail (n : ℕ) (hn : 11 < n) :
  ↑(Lower.predicted n) =
    ↑(Lower.predicted (n - 1)) + ↑(Lower.predicted (n - 2)) + ↑(Lower.predicted (n - 3)) -
      2 * ↑(Lower.predicted (n - 5))
```

- `Lower.eq_predicted` · line 1258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.eq_predicted (f : ℕ → ℤ) (init : ∀ n < 12, f n = [0, 1, 6, 15, 28, 57, 98, 179, 304, 521, 894, 1519].getD n 0)
  (rec : ∀ n > 11, f n = f (n - 1) + f (n - 2) + f (n - 3) - 2 * f (n - 5)) (n : ℕ) : f n = ↑(Lower.predicted n)
```

- `Lower.extend_at` · line 1279 · verified · axioms `propext`

```lean
Lower.extend_at {n : ℕ} (hn : n ≤ 9) (s : Lower.Config n) (k : Fin n) : Lower.extend hn s (Fin.castLE hn k) = s k
```

- `Lower.extend_update` · line 1284 · verified · axioms `Quot.sound`, `propext`

```lean
Lower.extend_update {n : ℕ} (hn : n ≤ 9) (s : Lower.Config n) (k : Fin n) (v : Fin 4) :
  Lower.extend hn (Function.update s k v) = Function.update (Lower.extend hn s) (Fin.castLE hn k) v
```

- `Lower.Path.extend` · line 1300 · verified · axioms `Quot.sound`, `propext`

```lean
Lower.Path.extend {n : ℕ} {s t : Lower.Config n} {ks : List (Fin n)} (hp : Lower.Path s t ks) (hn : n ≤ 9) :
  Lower.Path (Lower.extend hn s) (Lower.extend hn t) (List.map (Fin.castLE hn) ks)
```

- `Lower.Path.distance` · line 1315 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.Path.distance (hb : ∀ (s : BaseCert.Code), BaseCert.good s) {s t : Lower.Config 9} {ks : List (Fin 9)}
  (hp : Lower.Path s t ks) : BaseCert.potential (BaseCert.encode t) ≤ BaseCert.potential (BaseCert.encode s) + ks.length
```

- `Lower.base_values` · line 1330 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.base_values (n : Fin 9) : BaseCert.potential (BaseCert.encode (Lower.extend ⋯ fun x => 1)) = Lower.predicted ↑n
```

- `Lower.extend_zero` · line 1336 · verified · axioms `Quot.sound`, `propext`

```lean
Lower.extend_zero {n : ℕ} (hn : n ≤ 9) : (Lower.extend hn fun x => 0) = fun x => 0
```

- `Lower.zero_distance` · line 1342 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.zero_distance : BaseCert.potential (BaseCert.encode fun x => 0) = 0
```

- `Lower.small_lower` · line 1346 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.small_lower (hb : ∀ (s : BaseCert.Code), BaseCert.good s) {n : ℕ} (hn : n < 9) {ks : List (Fin n)}
  (hp : Lower.Path (fun x => 0) (fun x => 1) ks) : Lower.predicted n ≤ ks.length
```

- `Lower.walk_distance` · line 1355 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.walk_distance (hb : ∀ (s : BaseCert.Code), BaseCert.good s) {m : ℕ} {u : Lower.Config 9}
  (h :
    ∃ f, (f 0 = fun x => 0) ∧ f (Fin.last m) = u ∧ ∀ (i : Fin m), OMA.S_oeis_a338024.Step (f i.castSucc) (f i.succ)) :
  BaseCert.potential (BaseCert.encode u) ≤ m
```

- `Lower.gate_check` · line 1370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.gate_check (s : Fin 512) :
  894 ≤
    BaseCert.potential (BaseCert.encode (Lower.gateConfig s)) + 1 +
      BaseCert.potential (BaseCert.encode fun i => 1 - Lower.gateConfig s i)
```

- `Lower.gate_bound` · line 1376 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.gate_bound (u : Lower.Config 9) (hu : ∀ (i : Fin 9), u i ≠ 0 ∧ u i ≠ 1) :
  894 ≤ BaseCert.potential (BaseCert.encode u) + 1 + BaseCert.potential (BaseCert.encode fun i => 1 - u i)
```

- `Lower.ten_lower` · line 1400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.ten_lower (hb : ∀ (s : BaseCert.Code), BaseCert.good s) {m : ℕ} (h : OMA.S_oeis_a338024.Solvable 10 m) : 894 ≤ m
```

- `Lower.path_lower` · line 1415 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.path_lower (hg : ∀ (s : Cert.Code), Cert.good s) (hb : ∀ (s : BaseCert.Code), BaseCert.good s) (n : ℕ)
  {ks : List (Fin n)} (hp : Lower.Path (fun x => 0) (fun x => 1) ks) : Lower.predicted n ≤ ks.length
```

- `Lower.solvable_lower` · line 1442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.solvable_lower (hg : ∀ (s : Cert.Code), Cert.good s) (hb : ∀ (s : BaseCert.Code), BaseCert.good s) {n m : ℕ}
  (h : OMA.S_oeis_a338024.Solvable n m) : Lower.predicted n ≤ m
```

- `OMA.solution` · line 1449 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.solution : OMA.R_oeis_a338024_R1.H3
```
