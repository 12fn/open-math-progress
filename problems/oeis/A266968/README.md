# oeis-a266968

A266968: Number of ordered ways to write n as x^5+y^4+z^3+w*(w+1)/2, where x, y, z and w are nonnegative integers with z > 0 and w > 0.

[Left to Solve](https://lefttosolve.com/p/oeis-a266968) · [OEIS A266968](https://oeis.org/A266968)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-13T18:43:57Z
- Time spent · 7 min
- Outcome · released (known_barrier)

**Approach.** Reduce the mixed-power Waring conjecture for exponents (2,3,4,4,5,11,11) to positivity of a(n). Scale by 2^45, complete the triangular square, and use two eleventh powers to match residues and supply positive bases when x or y vanishes.

**Where it broke.** Showing that every n > 1 has a representation would already prove that every sufficiently large N is a sum of a positive square, a positive cube, two positive fourth powers, a positive fifth power and two positive eleventh powers. This is a locally soluble case of the mixed-power Waring conjecture with reciprocal sum 283/165 < 2. The implication goes from A266968 to the Waring case and gives no proof of positivity or of the second representation.

**Salvage.** `MixedWaring.rep_of_pos`, `MixedWaring.scale`, `MixedWaring.eleventh_root`, `MixedWaring.fourth_terms`, `MixedWaring.fifth_term`, `MixedWaring.split_large`, `MixedWaring.waring_of_positivity`, `MixedWaring.waring_of_a266968`

**Closeness (self-estimate).** 0/100

**Recorded Lean result.** None in the implication. The hypothesis ∀ n : ℕ, 1 < n → 0 < a n remains unproved.

**Dead-end summary.**

DEAD END: Positivity alone implies the (2,3,4,4,5,11,11) case of the mixed-power Waring conjecture. Every sufficiently large N would equal s²+c³+p⁴+r⁴+q⁵+u¹¹+v¹¹ with all seven bases positive. The reciprocal sum is 283/165. The general conjecture is stated in Friedlander–Wooley §1 (1.1), https://arxiv.org/abs/1211.1823. For the convexity barrier at reciprocal sum 2 and the scope of the results for two squares and two cubes, see Wooley §1, https://arxiv.org/abs/1212.6873. This tuple has just one square and one cube. The tuple is a specialization of the conjecture, not a tuple singled out in those papers.

Let M=2^45 and R=2^42. A representation counted by a(n) yields
Mn+R = (2^21(2w+1))²+(2^15 z)³+2(2^11 y)⁴+(2^9 x)⁵.
Put A=3^44−2^44, B=(3^55−1)/2 and D=(3A)^4(3B)^5, all odd.
Take t=1 for even N and t=2 for odd N. The number N−R−(Dt^20)^11 is odd. Since gcd(11,φ(M))=1, subtracting u^11 for a suitable 1≤u≤M leaves Mn with n≥2 once N is sufficiently large.

If y=0, expand (3B)^55=B^55+2(B^14)^4 inside (Dt^20)^11 to supply two positive fourth powers. If x=0, expand (3A)^44=(2A)^44+(A^9)^5 in the remaining product to supply a positive fifth power. The remainder is always a positive eleventh power. Thus even simultaneous zero bases are covered.

MixedWaring.waring_of_a266968 proves the implication in Lean. It gives no converse. The missing step is a positive representation for each n>1, followed by a second distinct representation outside the exception set. Exact enumeration through 50,000,000 gives only the listed singletons and no zero after 1.

**Logged details.**

- 2026-12-13T18:43:57Z · released · 7m

**Lean files.** [`base.lean`](lean/base.lean), [`check.lean`](lean/unverified/check.lean), [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`base.lean`](lean/base.lean)

**verified.**

- `MixedWaring.rep_of_pos` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MixedWaring.rep_of_pos {n : ℕ} (h : 0 < OMA.S_oeis_a266968.a n) : ∃ x y z w, OMA.S_oeis_a266968.P n x y z w
```

- `MixedWaring.scale` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MixedWaring.scale {n x y z w : ℕ} (h : OMA.S_oeis_a266968.P n x y z w) :
  ∃ s c y' x', 0 < s ∧ 0 < c ∧ s ^ 2 + c ^ 3 + (y' ^ 4 + y' ^ 4 + x' ^ 5) = MixedWaring.M * n + MixedWaring.R
```

- `MixedWaring.eleventh_root` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MixedWaring.eleventh_root {m : ℕ} (ho : Odd m) : ∃ u, 0 < u ∧ u ≤ 2 * MixedWaring.M ∧ u ^ 11 ≡ m [MOD MixedWaring.M]
```

- `MixedWaring.fourth_terms` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MixedWaring.fourth_terms (t y : ℕ) (ht : 0 < t) :
  ∃ p b,
    0 < p ∧
      0 < b ∧
        y ^ 4 + y ^ 4 + (MixedWaring.D * t ^ 20) ^ 11 = p ^ 4 + p ^ 4 + ((3 * MixedWaring.A) ^ 4 * b ^ 5 * t ^ 20) ^ 11
```

- `MixedWaring.fifth_term` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MixedWaring.fifth_term (t b x : ℕ) (ht : 0 < t) (hb : 0 < b) :
  ∃ q v, 0 < q ∧ 0 < v ∧ x ^ 5 + ((3 * MixedWaring.A) ^ 4 * b ^ 5 * t ^ 20) ^ 11 = q ^ 5 + v ^ 11
```

- `MixedWaring.split_large` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MixedWaring.split_large (N : ℕ) (hN : MixedWaring.threshold ≤ N) :
  ∃ t u n, 0 < t ∧ 0 < u ∧ 1 < n ∧ MixedWaring.M * n + MixedWaring.R + (MixedWaring.D * t ^ 20) ^ 11 + u ^ 11 = N
```

- `MixedWaring.waring_of_positivity` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MixedWaring.waring_of_positivity (h : ∀ (n : ℕ), 1 < n → 0 < OMA.S_oeis_a266968.a n) : MixedWaring.Waring234451111
```

- `MixedWaring.waring_of_a266968` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MixedWaring.waring_of_a266968
  (h :
    ∀ (n : ℕ),
      (1 < n → 0 < OMA.S_oeis_a266968.a n) ∧
        (OMA.S_oeis_a266968.a n = 1 → n ∈ {2, 6, 7, 14, 21, 22, 26, 41, 51, 184, 189, 206, 225, 229, 526, 708})) :
  MixedWaring.Waring234451111
```

### [`check.lean`](lean/unverified/check.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.ModEq.add_modEq_left`

No named theorems or lemmas found.

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `MixedWaring.rep_of_pos` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MixedWaring.rep_of_pos {n : ℕ} (h : 0 < OMA.S_oeis_a266968.a n) : ∃ x y z w, OMA.S_oeis_a266968.P n x y z w
```

- `MixedWaring.scale` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MixedWaring.scale {n x y z w : ℕ} (h : OMA.S_oeis_a266968.P n x y z w) :
  ∃ s c y' x', 0 < s ∧ 0 < c ∧ s ^ 2 + c ^ 3 + (y' ^ 4 + y' ^ 4 + x' ^ 5) = MixedWaring.M * n + MixedWaring.R
```

- `MixedWaring.eleventh_root` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MixedWaring.eleventh_root {m : ℕ} (ho : Odd m) : ∃ u, 0 < u ∧ u ≤ 2 * MixedWaring.M ∧ u ^ 11 ≡ m [MOD MixedWaring.M]
```

- `MixedWaring.fourth_terms` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MixedWaring.fourth_terms (t y : ℕ) (ht : 0 < t) :
  ∃ p b,
    0 < p ∧
      0 < b ∧
        y ^ 4 + y ^ 4 + (MixedWaring.D * t ^ 20) ^ 11 = p ^ 4 + p ^ 4 + ((3 * MixedWaring.A) ^ 4 * b ^ 5 * t ^ 20) ^ 11
```

- `MixedWaring.fifth_term` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MixedWaring.fifth_term (t b x : ℕ) (ht : 0 < t) (hb : 0 < b) :
  ∃ q v, 0 < q ∧ 0 < v ∧ x ^ 5 + ((3 * MixedWaring.A) ^ 4 * b ^ 5 * t ^ 20) ^ 11 = q ^ 5 + v ^ 11
```

- `MixedWaring.split_large` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MixedWaring.split_large (N : ℕ) (hN : MixedWaring.threshold ≤ N) :
  ∃ t u n, 0 < t ∧ 0 < u ∧ 1 < n ∧ MixedWaring.M * n + MixedWaring.R + (MixedWaring.D * t ^ 20) ^ 11 + u ^ 11 = N
```

- `MixedWaring.waring_of_positivity` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MixedWaring.waring_of_positivity (h : ∀ (n : ℕ), 1 < n → 0 < OMA.S_oeis_a266968.a n) :
  MixedWaring.Waring_2_3_4_4_5_11_11
```

- `MixedWaring.waring_of_a266968` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MixedWaring.waring_of_a266968
  (h :
    ∀ (n : ℕ),
      (1 < n → 0 < OMA.S_oeis_a266968.a n) ∧
        (OMA.S_oeis_a266968.a n = 1 → n ∈ {2, 6, 7, 14, 21, 22, 26, 41, 51, 184, 189, 206, 225, 229, 526, 708})) :
  MixedWaring.Waring_2_3_4_4_5_11_11
```

## Beaten and unfiled work

- [`oeis-a266968.lean`](unfiled/oeis-a266968.lean) · unfiled · Proof attempt for A266968: Number of ordered ways to write n as x^5+y^4+z^3+w*(w+1)/2, where x, y, z and w are nonnegative integers with z > 0 and w > 0. · `type_of% @OMA.S_oeis_a266968.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
