# oeis-a262827

A262827: Number of ordered ways to write n as w^2 + x^3 + y^4 + 2*z^4, where w, x, y and z are nonnegative integers.

[Left to Solve](https://lefttosolve.com/p/oeis-a262827) · [OEIS A262827](https://oeis.org/A262827)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-13T09:39:33Z
- Time spent · 7 min
- Outcome · released (known_barrier)

**Approach.** Deduce a positive-base case of the mixed-power Waring conjecture (Friedlander and Wooley, equation (1.1)) by subtracting two fixed powers and redistributing their differences to replace zero bases.

**Where it broke.** The unproved step is universality of w^2+x^3+y^4+2z^4 over the nonnegative integers, the second polynomial in Sun's Conjecture 1.1. Even without the singleton assertion it implies that every sufficiently large integer is a sum of positive powers with exponents (2,3,4,4,4,23,23), an open case of the mixed-power Waring conjecture.

**Salvage.** `universal_of_pos`, `split_three`, `offsets`, `fill_missing`, `mixed_of_pos`, `mixed_23_of_target`

**Closeness (self-estimate).** 0/100

**Recorded Lean result.** None in the conditional implication. The target remains a hypothesis of mixed_23_of_target.

**Dead-end summary.**

DEAD END: The positivity conjunct alone implies the (2,3,4,4,4,23,23) case of the mixed-power Waring conjecture. Every sufficiently large integer would be a sum of a square, a cube, three fourth powers and two 23rd powers, all of positive integers. See Friedlander and Wooley, [On Waring's problem: two squares and three biquadrates](https://www.math.purdue.edu/~twooley/publ/wp2sq3biq.pdf), equation (1.1) and the discussion before it, and Vaughan and Wooley, [Waring's Problem: A Survey](https://www.math.purdue.edu/~twooley/publ/2002%20wps.pdf), §15. This is an instance of the general conjecture. The reciprocal sum is 461/276. There is no local restriction. Modulo any odd prime, Cauchy–Davenport applied to the square, cube and two fourth powers gives every residue. Set the third fourth-power base to 1 for nonsingular lifting. At 2 choose the square to leave an odd cube.

For k = 12h + 11, put a = 2^k − 1, b = 2^11 · 7^12 · a, t = a^(h+1), v = 2^10 · 7^10 · a · b^h. For n > (2a)^k + (2b)^k, subtract this constant and use the assumed representation of the positive remainder. The bases w,x,y,z,z have at most four zeros. Lowering 2a to a frees t^12 to fill any one zero. Lowering 2b to b frees 2(7v)^12 to fill any two zeros. Both changes fill three. For four zeros use t^12 for the cube if missing, otherwise for the square. The other three exponents are 2 or 4. Use 3^4 + 5^4 + 8^4 = 2 · 7^4 with all three bases multiplied by 7^2 · v^3 to fill those three slots, squaring a base for exponent 2. This proves the implication for every h ≥ 0, including h = 1.

Lean checks mixed_23_of_target with the exact target as hypothesis. Establishing that hypothesis still requires universality, the second case of Sun's [Conjecture 1.1](http://maths.nju.edu.cn/~zwsun/179b.pdf), and the restriction on singletons. Enumeration through 2,000,000 gives the listed 41 singletons and no gaps.

**Logged details.**

- 2026-12-13T09:39:33Z · released · 7m

**Lean files.** [`Salvage.lean`](lean/Salvage.lean), [`test.lean`](lean/unverified/test.lean), [`verify.lean`](lean/verify.lean)

## Lemma index

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `OMA.S_oeis_a262827.universal_of_pos` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a262827.universal_of_pos (hp : ∀ (n : ℕ), 0 < OMA.S_oeis_a262827.a n) (n : ℕ) :
  ∃ w x y z, w ^ 2 + x ^ 3 + y ^ 4 + 2 * z ^ 4 = n
```

- `OMA.S_oeis_a262827.split_three` · line 19 · verified · axioms `propext`

```lean
OMA.S_oeis_a262827.split_three (v : ℕ) :
  2 * (7 * v) ^ 12 = (3 * (7 ^ 2 * v ^ 3)) ^ 4 + (5 * (7 ^ 2 * v ^ 3)) ^ 4 + (8 * (7 ^ 2 * v ^ 3)) ^ 4
```

- `OMA.S_oeis_a262827.offsets` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a262827.offsets (h : ℕ) :
  ∃ a b t v,
    0 < a ∧
      0 < b ∧
        0 < t ∧
          0 < v ∧
            (2 * a) ^ (12 * h + 11) = a ^ (12 * h + 11) + t ^ 12 ∧
              (2 * b) ^ (12 * h + 11) = b ^ (12 * h + 11) + 2 * (7 * v) ^ 12
```

- `OMA.S_oeis_a262827.fill_missing` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a262827.fill_missing {k a b t v : ℕ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hv : 0 < v)
  (ea : (2 * a) ^ k = a ^ k + t ^ 12) (eb : (2 * b) ^ k = b ^ k + 2 * (7 * v) ^ 12) (w x y z : ℕ)
  (hn : 0 < w ^ 2 + x ^ 3 + y ^ 4 + 2 * z ^ 4) :
  OMA.S_oeis_a262827.Mixed k (w ^ 2 + x ^ 3 + y ^ 4 + 2 * z ^ 4 + (2 * a) ^ k + (2 * b) ^ k)
```

- `OMA.S_oeis_a262827.mixed_of_pos` · line 94 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a262827.mixed_of_pos (hp : ∀ (n : ℕ), 0 < OMA.S_oeis_a262827.a n) (h : ℕ) :
  ∃ N, ∀ n > N, OMA.S_oeis_a262827.Mixed (12 * h + 11) n
```

- `OMA.S_oeis_a262827.mixed_23_of_target` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a262827.mixed_23_of_target
  (H :
    ∀ (n : ℕ),
      0 < OMA.S_oeis_a262827.a n ∧
        (OMA.S_oeis_a262827.a n = 1 →
          n ∈
            {0, 14, 15, 21, 22, 23, 62, 71, 78, 87, 136, 216, 405, 437, 448, 477, 535, 583, 591, 623, 671, 696, 885,
              950, 1046, 1135, 1206, 1208, 1248, 1317, 2288, 2383, 2543, 3167, 3717, 3974, 6847, 7918, 8328, 9096,
              21935})) :
  ∃ N, ∀ n > N, OMA.S_oeis_a262827.Mixed 23 n
```

### [`test.lean`](lean/unverified/test.lean)

**unverified — fails.**

First error

> Unknown constant `Set.ncard_pos'`

No named theorems or lemmas found.

### [`verify.lean`](lean/verify.lean)

**verified.**

- `OMA.S_oeis_a262827.universal_of_pos` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a262827.universal_of_pos (hp : ∀ (n : ℕ), 0 < OMA.S_oeis_a262827.a n) (n : ℕ) :
  ∃ w x y z, w ^ 2 + x ^ 3 + y ^ 4 + 2 * z ^ 4 = n
```

- `OMA.S_oeis_a262827.split_three` · line 19 · verified · axioms `propext`

```lean
OMA.S_oeis_a262827.split_three (v : ℕ) :
  2 * (7 * v) ^ 12 = (3 * (7 ^ 2 * v ^ 3)) ^ 4 + (5 * (7 ^ 2 * v ^ 3)) ^ 4 + (8 * (7 ^ 2 * v ^ 3)) ^ 4
```

- `OMA.S_oeis_a262827.offsets` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a262827.offsets (h : ℕ) :
  ∃ a b t v,
    0 < a ∧
      0 < b ∧
        0 < t ∧
          0 < v ∧
            (2 * a) ^ (12 * h + 11) = a ^ (12 * h + 11) + t ^ 12 ∧
              (2 * b) ^ (12 * h + 11) = b ^ (12 * h + 11) + 2 * (7 * v) ^ 12
```

- `OMA.S_oeis_a262827.fill_missing` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a262827.fill_missing {k a b t v : ℕ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hv : 0 < v)
  (ea : (2 * a) ^ k = a ^ k + t ^ 12) (eb : (2 * b) ^ k = b ^ k + 2 * (7 * v) ^ 12) (w x y z : ℕ)
  (hn : 0 < w ^ 2 + x ^ 3 + y ^ 4 + 2 * z ^ 4) :
  OMA.S_oeis_a262827.Mixed k (w ^ 2 + x ^ 3 + y ^ 4 + 2 * z ^ 4 + (2 * a) ^ k + (2 * b) ^ k)
```

- `OMA.S_oeis_a262827.mixed_of_pos` · line 94 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a262827.mixed_of_pos (hp : ∀ (n : ℕ), 0 < OMA.S_oeis_a262827.a n) (h : ℕ) :
  ∃ N, ∀ n > N, OMA.S_oeis_a262827.Mixed (12 * h + 11) n
```

- `OMA.S_oeis_a262827.mixed_23_of_target` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a262827.mixed_23_of_target
  (H :
    ∀ (n : ℕ),
      0 < OMA.S_oeis_a262827.a n ∧
        (OMA.S_oeis_a262827.a n = 1 →
          n ∈
            {0, 14, 15, 21, 22, 23, 62, 71, 78, 87, 136, 216, 405, 437, 448, 477, 535, 583, 591, 623, 671, 696, 885,
              950, 1046, 1135, 1206, 1208, 1248, 1317, 2288, 2383, 2543, 3167, 3717, 3974, 6847, 7918, 8328, 9096,
              21935})) :
  ∃ N, ∀ n > N, OMA.S_oeis_a262827.Mixed 23 n
```

## Beaten and unfiled work

- [`oeis-a262827.lean`](unfiled/oeis-a262827.lean) · unfiled · Proof attempt for A262827: Number of ordered ways to write n as w^2 + x^3 + y^4 + 2*z^4, where w, x, y and z are nonnegative integers. · `type_of% @OMA.S_oeis_a262827.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
