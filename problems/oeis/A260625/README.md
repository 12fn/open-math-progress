# oeis-a260625

A260625: Number of ordered ways to write n as x^2 + y^2 + z^2 + w^2 with (x+3*y+13*z)*x*y*z a square, where x is a positive integer, and y,

[Left to Solve](https://lefttosolve.com/p/oeis-a260625) · [OEIS A260625](https://oeis.org/A260625)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-13T07:53:13Z
- Time spent · 33 min
- Outcome · released (known_barrier)

**Approach.** Identify the integral assertion, reduce to squarefree m congruent to 7 modulo 8, use reduced binary forms, factor the square into a divisor criterion, then try local construction, squarefree sieving and descent.

**Where it broke.** The exact missing statement is ∀ m > 65536, Squarefree m → m % 8 = 7 → ¬EasyNorm m → DivisorCover m. FourSquares13.residual_iff_sun proves it equivalent to Sun's Conjecture 4.13(ii). The sieve supplies unbounded witnesses in each prescribed progression, with no upper bound forcing equality to its given member. The equal-coordinate specialization fails at 39 and coprime multiplier descent at fixed D=179 fails at 255.

**Salvage.** `ThreeSquares.BRed.comp`, `ThreeSquares.round_exists`, `ThreeSquares.bred`, `ThreeSquares.bred_bound`, `ThreeSquares.aux_bound`, `ThreeSquares.aux_lt`, `ThreeSquares.IsSum3.of_subst`, `ThreeSquares.tern_one`, `ThreeSquares.tern`, `ThreeSquares.forms_main`, `ThreeSquares.exists_sq_of_jacobi`, `ThreeSquares.jacobi_neg`, `ThreeSquares.jacobi_case_one`, `ThreeSquares.jacobi_p_d`, `ThreeSquares.jacobi_case_two`, `ThreeSquares.exists_prime_in_progression`, `ThreeSquares.coprime_four_mul`, `ThreeSquares.lift_two`, `ThreeSquares.arith_odd`, `ThreeSquares.arith_even`, `ThreeSquares.arith_main`, `ThreeSquares.sum_three_sq_of_good`, `FourSquares13.reduce_root`, `FourSquares13.small_forms`, `FourSquares13.square_eight`, `FourSquares13.diagonal_norm`, `FourSquares13.form14`, `FourSquares13.mixed_norm`, `FourSquares13.square_factor_of_product_neg_one`, `FourSquares13.square_or_neg_square`, `FourSquares13.square_parameter`, `FourSquares13.prime_direction`, `FourSquares13.nat_prime_direction`, `FourSquares13.lift_root`, `FourSquares13.difference_squares`, `FourSquares13.odd_local`, `FourSquares13.lift_two`, `FourSquares13.value_congr`, `FourSquares13.local_value`, `FourSquares13.dir_square`, `FourSquares13.integral_ratio_congruence`, `FourSquares13.simultaneous_congruence`, `FourSquares13.sq_mod_eight`, `FourSquares13.not_three`, `FourSquares13.forced_factor`, `FourSquares13.progression`, `FourSquares13.prime_obstruction`, `FourSquares13.exact_large_factor_examples`, `FourSquares13.split_square`, `FourSquares13.sharp_linear_bound`, `FourSquares13.divisor_criterion`, `FourSquares13.Good.scale`, `FourSquares13.good_of_three`, `FourSquares13.not_equal_39`, `FourSquares13.good39`, `FourSquares13.strict_local_gap`, `FourSquares13.nonexceptional`, `FourSquares13.squarefree_reduction`, `FourSquares13.small_norm_good`, `FourSquares13.easy_good`, `FourSquares13.reduction`, `FourSquares13.row_sound`, `FourSquares13.rows_sound`, `FourSquares13.append_blocks`, `FourSquares13.block0`, `FourSquares13.block128`, `FourSquares13.block256`, `FourSquares13.block384`, `FourSquares13.block512`, `FourSquares13.block640`, `FourSquares13.block768`, `FourSquares13.block896`, `FourSquares13.block1024`, `FourSquares13.block1152`, `FourSquares13.block1280`, `FourSquares13.block1408`, `FourSquares13.block1536`, `FourSquares13.block1664`, `FourSquares13.block1792`, `FourSquares13.block1920`, `FourSquares13.block2048`, `FourSquares13.block2176`, `FourSquares13.block2304`, `FourSquares13.block2432`, `FourSquares13.block2560`, `FourSquares13.block2688`, `FourSquares13.block2816`, `FourSquares13.block2944`, `FourSquares13.block3072`, `FourSquares13.block3200`, `FourSquares13.block3328`, `FourSquares13.block3456`, `FourSquares13.block3584`, `FourSquares13.block3712`, `FourSquares13.block3840`, `FourSquares13.block3968`, `FourSquares13.block4096`, `FourSquares13.block4224`, `FourSquares13.block4352`, `FourSquares13.block4480`, `FourSquares13.block4608`, `FourSquares13.block4736`, `FourSquares13.block4864`, `FourSquares13.block4992`, `FourSquares13.block5120`, `FourSquares13.block5248`, `FourSquares13.block5376`, `FourSquares13.block5504`, `FourSquares13.block5632`, `FourSquares13.block5760`, `FourSquares13.block5888`, `FourSquares13.block6016`, `FourSquares13.block6144`, `FourSquares13.block6272`, `FourSquares13.block6400`, `FourSquares13.block6528`, `FourSquares13.block6656`, `FourSquares13.block6784`, `FourSquares13.block6912`, `FourSquares13.block7040`, `FourSquares13.block7168`, `FourSquares13.block7296`, `FourSquares13.block7424`, `FourSquares13.block7552`, `FourSquares13.block7680`, `FourSquares13.block7808`, `FourSquares13.block7936`, `FourSquares13.block8064`, `FourSquares13.all_blocks`, `FourSquares13.seven_small`, `FourSquares13.small_squarefree_part`, `FourSquares13.through_65536`, `FourSquares13.remaining_iff`, `FourSquares13.descent_gap`, `FourSquares13.simple_root`, `FourSquares13.affine_pair`, `FourSquares13.affine_rigidity`, `FourSquares13.normalize_ray`, `FourSquares13.no_bounded_lines`, `FourSquares13.sparse_primes`, `FourSquares13.sum_invsq`, `FourSquares13.small_image`, `FourSquares13.same_root`, `FourSquares13.bad_bound`, `FourSquares13.sieve_card`, `FourSquares13.sieve`, `FourSquares13.remove_primes`, `FourSquares13.squarefree_shift`, `FourSquares13.squarefree_progression`, `FourSquares13.large_squarefree_solutions`, `FourSquares13.small_prime_square`, `FourSquares13.smooth_square`, `FourSquares13.excludes_smooth`, `FourSquares13.minus_primes`, `FourSquares13.dense_escaping`, `FourSquares13.sun_equivalence`, `FourSquares13.dense_residual`, `FourSquares13.residual_iff_sun`

**Closeness (self-estimate).** 15/100

**Recorded Lean result.** No elaboration error in salvage.lean. The universal existence of the divisor pair for each remaining m is unproved.

**Dead-end summary.**

DEAD END: The positive-integer assertion is Z.-W. Sun's Conjecture 4.13(ii), Refining Lagrange's four-square theorem, J. Number Theory 175 (2017), 167–190, p. 22 of https://arxiv.org/pdf/1604.06723#page=22. This is an exact equivalence. Cast x,y,z,w and the square root to integers and commute the factors. Conversely take the nonnegative coordinates as naturals and the absolute value of the root. FourSquares13.sun_equivalence proves both directions.

FourSquares13.remaining_iff and residual_iff_sun reduce the question to squarefree m > 65536 with m ≡ 7 mod 8 outside EasyNorm. The excluded cases include a root of -6 or -22 modulo m and a root of -14 when m factors into parts 3 and 5 mod 8. In the latter case both factors have the form 3x²+2xy+5y². Multiplying these forms gives a square plus 14 times a square. The finite cases through 65536 are proved by checking exact witnesses.

For a remaining m set C=3y+13z. One must find 1≤z≤y, a divisor g of yzC and b≥1 with C<gb² and b⁴≤129m such that yz b²−yzC/g and m−y²−z²−(gb²−C)² are squares. The criterion follows by factoring x+C=gb², xyz=ga² with g their gcd. This is a necessary and sufficient integral criterion.

FourSquares13.dense_residual proves that every progression through a squarefree m ≡ 7 mod 8 contains arbitrarily large squarefree solutions outside EasyNorm. For the construction use x=2u²(u+4s)v and y=z=s(u+2s)(u+4s)v. One has xyz=(x+3y+13z)(us(u+2s)v)². Solve the sum congruence locally, combine by CRT and sieve w²+x²+2y² for squarefree values. By auxiliary primes congruent to -1 modulo 8 M K!, even all w²+Dv² with K-smooth D can be excluded in a given progression of modulus M. FourSquares13.no_bounded_lines also excludes finitely many positive affine-linear triple formulas that satisfy the square constraint identically.

The gap is selecting the prescribed m rather than a larger member of the progression. All moduli are solvable with y=z, but 39 has no such exact representation. Coprime square multipliers also fail to descend for a fixed D, since 4·255=29²+179 and 9·255=46²+179 but 255≠w²+179v². Neither observation refutes the unrestricted conjecture. No separate harder conjecture is asserted.

**Logged details.**

- 2026-12-13T07:53:13Z · released · 33m

**Lean files.** [`All.lean`](lean/All.lean), [`Avoid.lean`](lean/unverified/Avoid.lean), [`Bin.lean`](lean/unverified/Bin.lean), [`Blocks.lean`](lean/unverified/Blocks.lean), [`Bound.lean`](lean/unverified/Bound.lean), [`Cert.lean`](lean/unverified/Cert.lean), [`Checks.lean`](lean/unverified/Checks.lean), [`Core.lean`](lean/Core.lean), [`Dens.lean`](lean/Dens.lean), [`DenseAvoid.lean`](lean/DenseAvoid.lean), [`Density.lean`](lean/unverified/Density.lean), [`Finish.lean`](lean/unverified/Finish.lean), [`Full.lean`](lean/Full.lean), [`G.lean`](lean/G.lean), [`Gap.lean`](lean/unverified/Gap.lean), [`H1.lean`](lean/H1.lean), [`Head.lean`](lean/Head.lean), [`Initial.lean`](lean/Initial.lean), [`LL.lean`](lean/LL.lean), [`Last.lean`](lean/unverified/Last.lean), [`Line.lean`](lean/Line.lean), [`Obstruct.lean`](lean/unverified/Obstruct.lean), [`Reduce.lean`](lean/unverified/Reduce.lean), [`Sieve.lean`](lean/Sieve.lean), [`Sun.lean`](lean/unverified/Sun.lean), [`SunTest.lean`](lean/unverified/SunTest.lean), [`Trial.lean`](lean/Trial.lean), [`Try.lean`](lean/Try.lean), [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`All.lean`](lean/All.lean)

**verified.**

- `ThreeSquares.BRed.comp` · line 21 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquares.BRed.comp {A B C A1 B1 C1 : ℤ} (p q r s : ℤ) (hd : p * s - q * r = 1) (hA : A1 = ThreeSquares.bA A B C p r)
  (hB : B1 = ThreeSquares.bB A B C p q r s) (hC : C1 = ThreeSquares.bA A B C q s) (h : ThreeSquares.BRed A1 B1 C1) :
  ThreeSquares.BRed A B C
```

- `ThreeSquares.round_exists` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.round_exists (a b : ℤ) (ha : 0 < a) : ∃ k, -a ≤ 2 * (b - k * a) ∧ 2 * (b - k * a) ≤ a
```

- `ThreeSquares.bred` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.bred (n : ℕ) (A B C : ℤ) : A ≤ ↑n → 0 < A → 0 < A * C - B ^ 2 → ThreeSquares.BRed A B C
```

- `ThreeSquares.bred_bound` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.bred_bound (A B C : ℤ) (hA : 0 < A) (hD : 0 < A * C - B ^ 2) :
  ∃ p q r s,
    p * s - q * r = 1 ∧
      0 < ThreeSquares.bA A B C p r ∧
        -ThreeSquares.bA A B C p r ≤ 2 * ThreeSquares.bB A B C p q r s ∧
          2 * ThreeSquares.bB A B C p q r s ≤ ThreeSquares.bA A B C p r ∧
            ThreeSquares.bA A B C p r ≤ ThreeSquares.bA A B C q s ∧
              ThreeSquares.bA A B C p r * ThreeSquares.bA A B C q s - ThreeSquares.bB A B C p q r s ^ 2 = A * C - B ^ 2
```

- `ThreeSquares.aux_bound` · line 100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.aux_bound (A B C D : ℤ) (hpos : 0 < A) (hl : -A ≤ 2 * B) (hu : 2 * B ≤ A) (hle : A ≤ C)
  (hdet : A * C - B ^ 2 = D) : 3 * A ^ 2 ≤ 4 * D
```

- `ThreeSquares.aux_lt` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.aux_lt (a c22 c12 A : ℤ) (hge : 2 ≤ a) (hminor : c22 * a - c12 ^ 2 = A) (hpos : 0 < A)
  (hbound : 3 * A ^ 2 ≤ 4 * a) (hk1 : -a ≤ 2 * c12) (hk2 : 2 * c12 ≤ a) : c22 < a
```

- `ThreeSquares.IsSum3.of_subst` · line 134 · verified · axioms `propext`

```lean
ThreeSquares.IsSum3.of_subst {f g : ℤ → ℤ → ℤ → ℤ} (m11 m12 m13 m21 m22 m23 m31 m32 m33 : ℤ)
  (hfg :
    ∀ (x y z : ℤ),
      f x y z = g (m11 * x + m12 * y + m13 * z) (m21 * x + m22 * y + m23 * z) (m31 * x + m32 * y + m33 * z))
  (h : ThreeSquares.IsSum3 g) : ThreeSquares.IsSum3 f
```

- `ThreeSquares.tern_one` · line 148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.tern_one (a12 a13 a22 a23 a33 : ℤ) (h2 : 0 < a22 - a12 ^ 2)
  (h3 : a22 * a33 + 2 * a12 * a13 * a23 - a23 ^ 2 - a22 * a13 ^ 2 - a33 * a12 ^ 2 = 1) :
  ThreeSquares.IsSum3 (ThreeSquares.tform 1 a12 a13 a22 a23 a33)
```

- `ThreeSquares.tern` · line 183 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.tern (n : ℕ) (a11 a12 a13 a22 a23 a33 : ℤ) :
  a11 ≤ ↑n →
    0 < a11 →
      0 < a11 * a22 - a12 ^ 2 →
        a11 * a22 * a33 + 2 * a12 * a13 * a23 - a11 * a23 ^ 2 - a22 * a13 ^ 2 - a33 * a12 ^ 2 = 1 →
          ThreeSquares.IsSum3 (ThreeSquares.tform a11 a12 a13 a22 a23 a33)
```

- `ThreeSquares.forms_main` · line 257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.forms_main (a11 a12 a13 a22 a23 a33 : ℤ) (h1 : 0 < a11) (h2 : 0 < a11 * a22 - a12 ^ 2)
  (h3 : a11 * a22 * a33 + 2 * a12 * a13 * a23 - a11 * a23 ^ 2 - a22 * a13 ^ 2 - a33 * a12 ^ 2 = 1) :
  ∃ u11 u12 u13 u21 u22 u23 u31 u32 u33,
    ∀ (x y z : ℤ),
      a11 * x ^ 2 + a22 * y ^ 2 + a33 * z ^ 2 + 2 * a12 * x * y + 2 * a13 * x * z + 2 * a23 * y * z =
        (u11 * x + u12 * y + u13 * z) ^ 2 + (u21 * x + u22 * y + u23 * z) ^ 2 + (u31 * x + u32 * y + u33 * z) ^ 2
```

- `ThreeSquares.exists_sq_of_jacobi` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.exists_sq_of_jacobi (p d : ℕ) (hp : Nat.Prime p) (h : jacobiSym (-↑d) p = 1) : ∃ b, ↑p ∣ b ^ 2 + ↑d
```

- `ThreeSquares.jacobi_neg` · line 287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.jacobi_neg (p d : ℕ) : jacobiSym (-↑d) p = jacobiSym (-1) p * jacobiSym (↑d) p
```

- `ThreeSquares.jacobi_case_one` · line 292 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.jacobi_case_one (p d : ℕ) (hp4 : p % 4 = 1) (hd4 : d % 4 = 1) (hdvd : d ∣ p + 1) : jacobiSym (-↑d) p = 1
```

- `ThreeSquares.jacobi_p_d` · line 312 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.jacobi_p_d (p d : ℕ) (hd8 : d % 8 = 1 ∨ d % 8 = 3) (hdvd : d ∣ 2 * p + 1) : jacobiSym (↑p) d = 1
```

- `ThreeSquares.jacobi_case_two` · line 333 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.jacobi_case_two (p d : ℕ) (hres : p % 4 = 1 ∧ (d % 8 = 1 ∨ d % 8 = 3) ∨ p % 4 = 3 ∧ d % 8 = 3)
  (hdvd : d ∣ 2 * p + 1) : jacobiSym (-↑d) p = 1
```

- `ThreeSquares.exists_prime_in_progression` · line 349 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.exists_prime_in_progression (N r : ℕ) (hN : 0 < N) (hr : r.Coprime (4 * N)) (hlt : r < 4 * N) :
  ∃ p j, Nat.Prime p ∧ p = 4 * N * j + r
```

- `ThreeSquares.coprime_four_mul` · line 363 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.coprime_four_mul (N r a b : ℕ) (hodd : r % 2 = 1) (h : a * r + 1 = b * N) : r.Coprime (4 * N)
```

- `ThreeSquares.lift_two` · line 376 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.lift_two (p d : ℕ) (hp2 : p % 2 = 1) (hd : d % 2 = 1) (b0 : ℤ) (h : ↑p ∣ b0 ^ 2 + ↑d) :
  ∃ b, 2 * ↑p ∣ b ^ 2 + ↑d
```

- `ThreeSquares.arith_odd` · line 396 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.arith_odd (N r c : ℕ) (hN : 2 ≤ N) (hrel : 2 * r + 1 = c * N) (hc : c % 2 = 1)
  (hres : r % 4 = 1 ∧ (c % 8 = 1 ∨ c % 8 = 3) ∨ r % 4 = 3 ∧ c % 8 = 3) (hlt : r < 4 * N) :
  ∃ d b, 0 < d ∧ 0 < d * ↑N - 1 ∧ d * ↑N - 1 ∣ b ^ 2 + d
```

- `ThreeSquares.arith_even` · line 425 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.arith_even (N : ℕ) (hN : N % 4 = 2) : ∃ d b, 0 < d ∧ 0 < d * ↑N - 1 ∧ d * ↑N - 1 ∣ b ^ 2 + d
```

- `ThreeSquares.arith_main` · line 451 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.arith_main (n : ℤ) (hn : 2 ≤ n) (h4 : n % 4 ≠ 0) (h8 : n % 8 ≠ 7) :
  ∃ d b, 0 < d ∧ 0 < d * n - 1 ∧ d * n - 1 ∣ b ^ 2 + d
```

- `ThreeSquares.sum_three_sq_of_good` · line 466 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.sum_three_sq_of_good (n : ℤ) (hn : 0 ≤ n) (h4 : n % 4 ≠ 0) (h8 : n % 8 ≠ 7) :
  ∃ x y z, x ^ 2 + y ^ 2 + z ^ 2 = n
```

- `FourSquares13.reduce_root` · line 495 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.reduce_root {D n : ℕ} (hd : 0 < D) (hn : 0 < n) (h : FourSquares13.Root D n) :
  ∃ A B C x y,
    0 < A ∧
      -A ≤ 2 * B ∧
        2 * B ≤ A ∧ A ≤ C ∧ A * C - B ^ 2 = ↑D ∧ 3 * A ^ 2 ≤ 4 * ↑D ∧ ↑n = A * x ^ 2 + 2 * B * x * y + C * y ^ 2
```

- `FourSquares13.small_forms` · line 507 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.small_forms {A B C D : ℤ} (hd : D = 6 ∨ D = 14 ∨ D = 22) (ha : 0 < A) (hb : -A ≤ 2 * B) (hb' : 2 * B ≤ A)
  (hc : A ≤ C) (he : A * C - B ^ 2 = D) (hl : 3 * A ^ 2 ≤ 4 * D) :
  A = 1 ∧ B = 0 ∧ C = D ∨ A = 2 ∧ B = 0 ∧ 2 * C = D ∨ D = 14 ∧ A = 3 ∧ (B = 1 ∨ B = -1) ∧ C = 5
```

- `FourSquares13.square_eight` · line 517 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.square_eight (x : ℤ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4
```

- `FourSquares13.diagonal_norm` · line 523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.diagonal_norm {D n : ℕ} (hd : D = 6 ∨ D = 22) (hn : n % 8 = 7) (h : FourSquares13.Root D n) :
  ∃ x y, ↑n = x ^ 2 + ↑D * y ^ 2
```

- `FourSquares13.form14` · line 539 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.form14 {n : ℕ} (hn : n % 8 = 3 ∨ n % 8 = 5) (h : FourSquares13.Root 14 n) :
  ∃ x y, ↑n = 3 * x ^ 2 + 2 * x * y + 5 * y ^ 2
```

- `FourSquares13.mixed_norm` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.mixed_norm {a b : ℕ} (ha : a % 8 = 3) (hb : b % 8 = 5) (h : FourSquares13.Root 14 (a * b)) :
  ∃ x y, ↑(a * b) = x ^ 2 + 14 * y ^ 2
```

- `FourSquares13.square_factor_of_product_neg_one` · line 573 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.square_factor_of_product_neg_one.{u_1} {K : Type u_1} [Field K] [Fintype K] [DecidableEq K]
  (hn : ¬IsSquare (-1)) {x y : K} (h : x * y = -1) : IsSquare x ∨ IsSquare y
```

- `FourSquares13.square_or_neg_square` · line 582 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.square_or_neg_square.{u_1} {K : Type u_1} [Field K] [Fintype K] [DecidableEq K] (hn : ¬IsSquare (-1))
  (x : K) : IsSquare x ∨ IsSquare (-x)
```

- `FourSquares13.square_parameter` · line 589 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.square_parameter.{u_1} {K : Type u_1} [Field K] [Fintype K] [DecidableEq K] (hn : ¬IsSquare (-1))
  (h2 : 2 ≠ 0) (c : K) (hc : c ≠ 0) : ∃ a, (IsSquare 2 → a ≠ 0) ∧ ¬IsSquare (1 + (c * (a ^ 2 - 1)) ^ 2)
```

- `FourSquares13.prime_direction` · line 641 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.prime_direction {p : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
  ∃ u s r, r ≠ 0 ∧ u + 4 * s ≠ 0 ∧ r ^ 2 + FourSquares13.dir u s = 0
```

- `FourSquares13.nat_prime_direction` · line 682 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.nat_prime_direction {p : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
  ∃ u s r, ¬p ∣ r ∧ p ∣ r ^ 2 + FourSquares13.dir u s * (u + 4 * s) ^ 2
```

- `FourSquares13.lift_root` · line 694 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.lift_root {p D r : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) (hr : ¬p ∣ r) (h : p ∣ r ^ 2 + D) (e : ℕ) :
  ∃ t, ¬p ∣ t ∧ p ^ (e + 1) ∣ t ^ 2 + D
```

- `FourSquares13.difference_squares` · line 717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.difference_squares {m r D : ℕ} (h2 : Nat.Coprime 2 m) (hr : r.Coprime m) (hd : m ∣ r ^ 2 + D) (n : ℕ) :
  ∃ v w, w ^ 2 + D * v ^ 2 ≡ n [MOD m]
```

- `FourSquares13.odd_local` · line 733 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.odd_local {p : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) (n e : ℕ) :
  ∃ u s v w, w ^ 2 + FourSquares13.dir u s * (u + 4 * s) ^ 2 * v ^ 2 ≡ n [MOD p ^ e]
```

- `FourSquares13.lift_two` · line 742 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.lift_two {n : ℕ} (hn : n % 8 = 7) (e : ℕ) : ∃ b q, (2 * b + 1) ^ 2 + 550 = n + 2 ^ (e + 3) * q
```

- `FourSquares13.value_congr` · line 756 · verified · axioms `propext`

```lean
FourSquares13.value_congr {m u s v w a b c d : ℕ} (hu : u ≡ a [MOD m]) (hs : s ≡ b [MOD m]) (hv : v ≡ c [MOD m])
  (hw : w ≡ d [MOD m]) : FourSquares13.value u s v w ≡ FourSquares13.value a b c d [MOD m]
```

- `FourSquares13.local_value` · line 763 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.local_value {n : ℕ} (hn : n % 8 = 7) (m : ℕ) (hm : m ≠ 0) :
  ∃ u s v w, FourSquares13.value u s v w ≡ n [MOD m]
```

- `FourSquares13.dir_square` · line 789 · verified · axioms `propext`

```lean
FourSquares13.dir_square (u s v : ℕ) :
  have x := 2 * u ^ 2 * v;
  have y := s * (u + 2 * s) * v;
  IsSquare ((x + 3 * y + 13 * y) * x * y * y)
```

- `FourSquares13.integral_ratio_congruence` · line 795 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.integral_ratio_congruence {n : ℕ} (hn : n % 8 = 7) (m : ℕ) (hm : m ≠ 0) :
  ∃ x y w,
    0 < x ∧ 0 < y ∧ 0 < w ∧ n ≡ x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 [MOD m] ∧ ∃ a, x * y * y = (x + 3 * y + 13 * y) * a ^ 2
```

- `FourSquares13.simultaneous_congruence` · line 817 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.simultaneous_congruence {n : ℕ} (hn : n % 8 = 7) (m : ℕ) (hm : m ≠ 0) :
  ∃ x y w,
    0 < x ∧ 0 < y ∧ 0 < w ∧ n ≡ x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 [MOD m] ∧ IsSquare ((x + 3 * y + 13 * y) * x * y * y)
```

- `FourSquares13.sq_mod_eight` · line 824 · verified · axioms `propext`

```lean
FourSquares13.sq_mod_eight (x : ℕ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4
```

- `FourSquares13.not_three` · line 830 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquares13.not_three {n : ℕ} (hn : n % 8 = 7) (a b c : ℕ) : n ≠ a ^ 2 + b ^ 2 + c ^ 2
```

- `FourSquares13.forced_factor` · line 842 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.forced_factor {K n : ℕ} (hn : n % 8 = 7) (hk : K.factorial ∣ n + 1) : FourSquares13.NeedsLarge K n
```

- `FourSquares13.progression` · line 862 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.progression {K n : ℕ} (h : 8 * K.factorial ∣ n + 1) : n % 8 = 7 ∧ FourSquares13.NeedsLarge K n
```

- `FourSquares13.prime_obstruction` · line 868 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.prime_obstruction (K N : ℕ) : ∃ p > N, Nat.Prime p ∧ p % 8 = 7 ∧ FourSquares13.NeedsLarge K p
```

- `FourSquares13.exact_large_factor_examples` · line 883 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.exact_large_factor_examples (K N : ℕ) :
  ∃ n > N, n % 8 = 7 ∧ FourSquares13.NeedsLarge K n ∧ FourSquares13.Good n
```

- `FourSquares13.split_square` · line 900 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.split_square {L H : ℕ} (hL : 0 < L) (hs : IsSquare (L * H)) :
  ∃ g b a, 0 < g ∧ b.Coprime a ∧ L = g * b ^ 2 ∧ H = g * a ^ 2
```

- `FourSquares13.sharp_linear_bound` · line 918 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.sharp_linear_bound {x y z w : ℕ} (hzy : z ≤ y) :
  (x + 3 * y + 13 * z) ^ 2 ≤ 129 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2)
```

- `FourSquares13.divisor_criterion` · line 935 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.divisor_criterion {n : ℕ} (hn : n % 8 = 7) : FourSquares13.Good n ↔ FourSquares13.DivisorCover n
```

- `FourSquares13.Good.scale` · line 969 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.Good.scale {n : ℕ} (h : FourSquares13.Good n) {k : ℕ} (hk : 0 < k) : FourSquares13.Good (k ^ 2 * n)
```

- `FourSquares13.good_of_three` · line 975 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquares13.good_of_three {n : ℕ} (hn : 0 < n) {a b c : ℕ} (h : n = a ^ 2 + b ^ 2 + c ^ 2) : FourSquares13.Good n
```

- `FourSquares13.not_equal_39` · line 984 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.not_equal_39 : ¬∃ x y w, 39 = x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 ∧ IsSquare ((x + 3 * y + 13 * y) * x * y * y)
```

- `FourSquares13.good39` · line 993 · verified · axioms `propext`

```lean
FourSquares13.good39 : FourSquares13.Good 39
```

- `FourSquares13.strict_local_gap` · line 995 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.strict_local_gap :
  (∀ (m : ℕ),
      m ≠ 0 →
        ∃ x y w,
          0 < x ∧
            0 < y ∧
              0 < w ∧ 39 ≡ x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 [MOD m] ∧ ∃ a, x * y * y = (x + 3 * y + 13 * y) * a ^ 2) ∧
    (¬∃ x y w, 39 = x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 ∧ IsSquare ((x + 3 * y + 13 * y) * x * y * y)) ∧ FourSquares13.Good 39
```

- `FourSquares13.nonexceptional` · line 1003 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.nonexceptional {m : ℕ} (hm : 0 < m) (hs : Squarefree m) (h7 : m % 8 ≠ 7) : FourSquares13.Good m
```

- `FourSquares13.squarefree_reduction` · line 1012 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.squarefree_reduction :
  (∀ (n : ℕ), 0 < n → FourSquares13.Good n) ↔ ∀ (m : ℕ), Squarefree m → m % 8 = 7 → FourSquares13.DivisorCover m
```

- `FourSquares13.small_norm_good` · line 1034 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquares13.small_norm_good {D n : ℕ} (hn : n % 8 = 7) (hd : D = 6 ∨ D = 14 ∨ D = 22)
  (h : ∃ x y, ↑n = x ^ 2 + ↑D * y ^ 2) : FourSquares13.Good n
```

- `FourSquares13.easy_good` · line 1056 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.easy_good {n : ℕ} (hn : n % 8 = 7) (h : FourSquares13.EasyNorm n) : FourSquares13.Good n
```

- `FourSquares13.reduction` · line 1062 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.reduction :
  (∀ (n : ℕ), 0 < n → FourSquares13.Good n) ↔
    ∀ (m : ℕ), Squarefree m → m % 8 = 7 → ¬FourSquares13.EasyNorm m → FourSquares13.DivisorCover m
```

- `FourSquares13.row_sound` · line 1091 · verified · axioms `propext`

```lean
FourSquares13.row_sound {n a : ℕ} (h : FourSquares13.rowOK n a = true) : FourSquares13.Good n
```

- `FourSquares13.rows_sound` · line 1097 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.rows_sound {i k a : ℕ} (h : FourSquares13.rowsOK a i k = true) (j : ℕ) :
  i ≤ j → j < i + k → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.append_blocks` · line 1109 · verified · axioms `propext`

```lean
FourSquares13.append_blocks {i k l : ℕ} (hl : ∀ (j : ℕ), i ≤ j → j < k → FourSquares13.Good (8 * j + 7))
  (hr : ∀ (j : ℕ), k ≤ j → j < l → FourSquares13.Good (8 * j + 7)) (j : ℕ) :
  i ≤ j → j < l → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block0` · line 1115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block0 (j : ℕ) : 0 ≤ j → j < 0 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block128` · line 1118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block128 (j : ℕ) : 128 ≤ j → j < 128 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block256` · line 1121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block256 (j : ℕ) : 256 ≤ j → j < 256 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block384` · line 1124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block384 (j : ℕ) : 384 ≤ j → j < 384 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block512` · line 1127 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block512 (j : ℕ) : 512 ≤ j → j < 512 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block640` · line 1130 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block640 (j : ℕ) : 640 ≤ j → j < 640 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block768` · line 1133 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block768 (j : ℕ) : 768 ≤ j → j < 768 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block896` · line 1136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block896 (j : ℕ) : 896 ≤ j → j < 896 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block1024` · line 1139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block1024 (j : ℕ) : 1024 ≤ j → j < 1024 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block1152` · line 1142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block1152 (j : ℕ) : 1152 ≤ j → j < 1152 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block1280` · line 1145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block1280 (j : ℕ) : 1280 ≤ j → j < 1280 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block1408` · line 1148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block1408 (j : ℕ) : 1408 ≤ j → j < 1408 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block1536` · line 1151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block1536 (j : ℕ) : 1536 ≤ j → j < 1536 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block1664` · line 1154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block1664 (j : ℕ) : 1664 ≤ j → j < 1664 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block1792` · line 1157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block1792 (j : ℕ) : 1792 ≤ j → j < 1792 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block1920` · line 1160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block1920 (j : ℕ) : 1920 ≤ j → j < 1920 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block2048` · line 1163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block2048 (j : ℕ) : 2048 ≤ j → j < 2048 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block2176` · line 1166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block2176 (j : ℕ) : 2176 ≤ j → j < 2176 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block2304` · line 1169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block2304 (j : ℕ) : 2304 ≤ j → j < 2304 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block2432` · line 1172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block2432 (j : ℕ) : 2432 ≤ j → j < 2432 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block2560` · line 1175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block2560 (j : ℕ) : 2560 ≤ j → j < 2560 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block2688` · line 1178 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block2688 (j : ℕ) : 2688 ≤ j → j < 2688 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block2816` · line 1181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block2816 (j : ℕ) : 2816 ≤ j → j < 2816 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block2944` · line 1184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block2944 (j : ℕ) : 2944 ≤ j → j < 2944 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block3072` · line 1187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block3072 (j : ℕ) : 3072 ≤ j → j < 3072 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block3200` · line 1190 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block3200 (j : ℕ) : 3200 ≤ j → j < 3200 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block3328` · line 1193 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block3328 (j : ℕ) : 3328 ≤ j → j < 3328 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block3456` · line 1196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block3456 (j : ℕ) : 3456 ≤ j → j < 3456 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block3584` · line 1199 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block3584 (j : ℕ) : 3584 ≤ j → j < 3584 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block3712` · line 1202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block3712 (j : ℕ) : 3712 ≤ j → j < 3712 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block3840` · line 1205 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block3840 (j : ℕ) : 3840 ≤ j → j < 3840 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block3968` · line 1208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block3968 (j : ℕ) : 3968 ≤ j → j < 3968 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block4096` · line 1211 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block4096 (j : ℕ) : 4096 ≤ j → j < 4096 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block4224` · line 1214 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block4224 (j : ℕ) : 4224 ≤ j → j < 4224 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block4352` · line 1217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block4352 (j : ℕ) : 4352 ≤ j → j < 4352 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block4480` · line 1220 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block4480 (j : ℕ) : 4480 ≤ j → j < 4480 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block4608` · line 1223 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block4608 (j : ℕ) : 4608 ≤ j → j < 4608 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block4736` · line 1226 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block4736 (j : ℕ) : 4736 ≤ j → j < 4736 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block4864` · line 1229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block4864 (j : ℕ) : 4864 ≤ j → j < 4864 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block4992` · line 1232 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block4992 (j : ℕ) : 4992 ≤ j → j < 4992 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block5120` · line 1235 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block5120 (j : ℕ) : 5120 ≤ j → j < 5120 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block5248` · line 1238 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block5248 (j : ℕ) : 5248 ≤ j → j < 5248 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block5376` · line 1241 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block5376 (j : ℕ) : 5376 ≤ j → j < 5376 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block5504` · line 1244 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block5504 (j : ℕ) : 5504 ≤ j → j < 5504 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block5632` · line 1247 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block5632 (j : ℕ) : 5632 ≤ j → j < 5632 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block5760` · line 1250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block5760 (j : ℕ) : 5760 ≤ j → j < 5760 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block5888` · line 1253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block5888 (j : ℕ) : 5888 ≤ j → j < 5888 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block6016` · line 1256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block6016 (j : ℕ) : 6016 ≤ j → j < 6016 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block6144` · line 1259 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block6144 (j : ℕ) : 6144 ≤ j → j < 6144 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block6272` · line 1262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block6272 (j : ℕ) : 6272 ≤ j → j < 6272 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block6400` · line 1265 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block6400 (j : ℕ) : 6400 ≤ j → j < 6400 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block6528` · line 1268 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block6528 (j : ℕ) : 6528 ≤ j → j < 6528 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block6656` · line 1271 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block6656 (j : ℕ) : 6656 ≤ j → j < 6656 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block6784` · line 1274 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block6784 (j : ℕ) : 6784 ≤ j → j < 6784 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block6912` · line 1277 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block6912 (j : ℕ) : 6912 ≤ j → j < 6912 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block7040` · line 1280 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block7040 (j : ℕ) : 7040 ≤ j → j < 7040 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block7168` · line 1283 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block7168 (j : ℕ) : 7168 ≤ j → j < 7168 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block7296` · line 1286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block7296 (j : ℕ) : 7296 ≤ j → j < 7296 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block7424` · line 1289 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block7424 (j : ℕ) : 7424 ≤ j → j < 7424 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block7552` · line 1292 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block7552 (j : ℕ) : 7552 ≤ j → j < 7552 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block7680` · line 1295 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block7680 (j : ℕ) : 7680 ≤ j → j < 7680 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block7808` · line 1298 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block7808 (j : ℕ) : 7808 ≤ j → j < 7808 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block7936` · line 1301 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block7936 (j : ℕ) : 7936 ≤ j → j < 7936 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block8064` · line 1304 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block8064 (j : ℕ) : 8064 ≤ j → j < 8064 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.all_blocks` · line 1307 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.all_blocks (j : ℕ) : 0 ≤ j → j < 8192 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.seven_small` · line 1310 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.seven_small {m : ℕ} (hm : m ≤ 65536) (h7 : m % 8 = 7) : FourSquares13.Good m
```

- `FourSquares13.small_squarefree_part` · line 1314 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.small_squarefree_part {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hs : Squarefree m) (h : m ≤ 65536) :
  FourSquares13.Good (k ^ 2 * m)
```

- `FourSquares13.through_65536` · line 1321 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.through_65536 {n : ℕ} (hn : 0 < n) (h : n ≤ 65536) : FourSquares13.Good n
```

- `FourSquares13.remaining_iff` · line 1327 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.remaining_iff :
  (∀ (n : ℕ), 0 < n → FourSquares13.Good n) ↔
    ∀ (m : ℕ), 65536 < m → Squarefree m → m % 8 = 7 → ¬FourSquares13.EasyNorm m → FourSquares13.DivisorCover m
```

### [`Avoid.lean`](lean/unverified/Avoid.lean)

**unverified — fails.**

First error

> Function expected at
>   Good
> but this term has type
>   ?m.1
> 
> Note: Expected a function because this term is being applied to the argument
>   k
> 
> Hint: The identifier `Good` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.

- `small_prime_square` · line 5 · unverified · axioms unavailable

```lean
lemma small_prime_square {p K : ℕ} [hp : Fact p.Prime] (h7 : p % 8 = 7)
    (hk : K.factorial ∣ p+1) {q : ℕ} (hq : q.Prime) (h : q ≤ K) :
    IsSquare (q : ZMod p)
```

- `smooth_square` · line 27 · unverified · axioms unavailable

```lean
lemma smooth_square {p K : ℕ} [hp : Fact p.Prime] (h7 : p%8=7)
    (hk : K.factorial ∣ p+1) (D : ℕ) (h : Smooth K D) :
    IsSquare (D : ZMod p)
```

- `excludes_smooth` · line 39 · unverified · axioms unavailable

```lean
lemma excludes_smooth {p K n : ℕ} [hp : Fact p.Prime] (h7 : p%8=7)
    (hk : K.factorial ∣ p+1) (hpk : K < p) (hn : Squarefree n) (hd : p ∣ n)
    {w D v : ℕ} (he : n = w^2 + D*v^2) : ¬Smooth K D
```

- `minus_primes` · line 62 · unverified · axioms unavailable

```lean
lemma minus_primes {n m : ℕ} (hs : Squarefree n) (h7 : n%8=7) (hm : 0 < m) (K : ℕ) :
    ∃ p u : ℕ, p.Prime ∧ K < p ∧ p%8=7 ∧ K.factorial ∣ p+1 ∧
      Squarefree u ∧ u%8=7 ∧ u ≡ n [MOD m] ∧ p ∣ u
```

- `dense_escaping` · line 89 · unverified · axioms unavailable

```lean
theorem dense_escaping {n : ℕ} (hs : Squarefree n) (h7 : n%8=7)
    {m : ℕ} (hm : 0 < m) (K N : ℕ) :
    ∃ k > N, Squarefree k ∧ k%8=7 ∧ k ≡ n [MOD m] ∧ Good k ∧
      ∀ w D v : ℕ, k = w^2 + D*v^2 → ¬Smooth K D
```

### [`Bin.lean`](lean/unverified/Bin.lean)

**unverified — fails.**

First error

> unknown namespace `ThreeSquares`

- `reduce_root` · line 6 · unverified · axioms unavailable

```lean
lemma reduce_root {D n : ℕ} (hd : 0 < D) (hn : 0 < n) (h : Root D n) :
    ∃ A B C x y : ℤ, 0 < A ∧ -A ≤ 2*B ∧ 2*B ≤ A ∧ A ≤ C ∧
      A*C-B^2 = D ∧ 3*A^2 ≤ 4*D ∧ (n:ℤ) = A*x^2+2*B*x*y+C*y^2
```

- `small_forms` · line 18 · unverified · axioms unavailable

```lean
lemma small_forms {A B C D : ℤ} (hd : D=6 ∨ D=14 ∨ D=22)
    (ha : 0<A) (hb : -A ≤ 2*B) (hb' : 2*B ≤ A) (hc : A ≤ C)
    (he : A*C-B^2=D) (hl : 3*A^2 ≤ 4*D) :
    (A=1 ∧ B=0 ∧ C=D) ∨ (A=2 ∧ B=0 ∧ 2*C=D) ∨
      (D=14 ∧ A=3 ∧ (B=1 ∨ B= -1) ∧ C=5)
```

- `square_eight` · line 28 · unverified · axioms unavailable

```lean
lemma square_eight (x : ℤ) : x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4
```

- `diagonal_norm` · line 34 · unverified · axioms unavailable

```lean
lemma diagonal_norm {D n : ℕ} (hd : D=6 ∨ D=22) (hn : n%8=7) (h : Root D n) :
    ∃ x y : ℤ, (n:ℤ) = x^2 + D*y^2
```

- `form14` · line 50 · unverified · axioms unavailable

```lean
lemma form14 {n : ℕ} (hn : n%8=3 ∨ n%8=5) (h : Root 14 n) :
    ∃ x y : ℤ, (n:ℤ) = 3*x^2+2*x*y+5*y^2
```

- `mixed_norm` · line 67 · unverified · axioms unavailable

```lean
lemma mixed_norm {a b : ℕ} (ha : a%8=3) (hb : b%8=5) (h : Root 14 (a*b)) :
    ∃ x y : ℤ, ((a*b:ℕ) : ℤ) = x^2 + 14*y^2
```

### [`Blocks.lean`](lean/unverified/Blocks.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   LE ℕ
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

- `block0` · line 1 · unverified · axioms unavailable

```lean
theorem block0 : ∀ j : ℕ, 0 ≤ j → j < 0+128 → Good (8*j+7)
```

- `block128` · line 4 · unverified · axioms unavailable

```lean
theorem block128 : ∀ j : ℕ, 128 ≤ j → j < 128+128 → Good (8*j+7)
```

- `block256` · line 7 · unverified · axioms unavailable

```lean
theorem block256 : ∀ j : ℕ, 256 ≤ j → j < 256+128 → Good (8*j+7)
```

- `block384` · line 10 · unverified · axioms unavailable

```lean
theorem block384 : ∀ j : ℕ, 384 ≤ j → j < 384+128 → Good (8*j+7)
```

- `block512` · line 13 · unverified · axioms unavailable

```lean
theorem block512 : ∀ j : ℕ, 512 ≤ j → j < 512+128 → Good (8*j+7)
```

- `block640` · line 16 · unverified · axioms unavailable

```lean
theorem block640 : ∀ j : ℕ, 640 ≤ j → j < 640+128 → Good (8*j+7)
```

- `block768` · line 19 · unverified · axioms unavailable

```lean
theorem block768 : ∀ j : ℕ, 768 ≤ j → j < 768+128 → Good (8*j+7)
```

- `block896` · line 22 · unverified · axioms unavailable

```lean
theorem block896 : ∀ j : ℕ, 896 ≤ j → j < 896+128 → Good (8*j+7)
```

- `block1024` · line 25 · unverified · axioms unavailable

```lean
theorem block1024 : ∀ j : ℕ, 1024 ≤ j → j < 1024+128 → Good (8*j+7)
```

- `block1152` · line 28 · unverified · axioms unavailable

```lean
theorem block1152 : ∀ j : ℕ, 1152 ≤ j → j < 1152+128 → Good (8*j+7)
```

- `block1280` · line 31 · unverified · axioms unavailable

```lean
theorem block1280 : ∀ j : ℕ, 1280 ≤ j → j < 1280+128 → Good (8*j+7)
```

- `block1408` · line 34 · unverified · axioms unavailable

```lean
theorem block1408 : ∀ j : ℕ, 1408 ≤ j → j < 1408+128 → Good (8*j+7)
```

- `block1536` · line 37 · unverified · axioms unavailable

```lean
theorem block1536 : ∀ j : ℕ, 1536 ≤ j → j < 1536+128 → Good (8*j+7)
```

- `block1664` · line 40 · unverified · axioms unavailable

```lean
theorem block1664 : ∀ j : ℕ, 1664 ≤ j → j < 1664+128 → Good (8*j+7)
```

- `block1792` · line 43 · unverified · axioms unavailable

```lean
theorem block1792 : ∀ j : ℕ, 1792 ≤ j → j < 1792+128 → Good (8*j+7)
```

- `block1920` · line 46 · unverified · axioms unavailable

```lean
theorem block1920 : ∀ j : ℕ, 1920 ≤ j → j < 1920+128 → Good (8*j+7)
```

- `block2048` · line 49 · unverified · axioms unavailable

```lean
theorem block2048 : ∀ j : ℕ, 2048 ≤ j → j < 2048+128 → Good (8*j+7)
```

- `block2176` · line 52 · unverified · axioms unavailable

```lean
theorem block2176 : ∀ j : ℕ, 2176 ≤ j → j < 2176+128 → Good (8*j+7)
```

- `block2304` · line 55 · unverified · axioms unavailable

```lean
theorem block2304 : ∀ j : ℕ, 2304 ≤ j → j < 2304+128 → Good (8*j+7)
```

- `block2432` · line 58 · unverified · axioms unavailable

```lean
theorem block2432 : ∀ j : ℕ, 2432 ≤ j → j < 2432+128 → Good (8*j+7)
```

- `block2560` · line 61 · unverified · axioms unavailable

```lean
theorem block2560 : ∀ j : ℕ, 2560 ≤ j → j < 2560+128 → Good (8*j+7)
```

- `block2688` · line 64 · unverified · axioms unavailable

```lean
theorem block2688 : ∀ j : ℕ, 2688 ≤ j → j < 2688+128 → Good (8*j+7)
```

- `block2816` · line 67 · unverified · axioms unavailable

```lean
theorem block2816 : ∀ j : ℕ, 2816 ≤ j → j < 2816+128 → Good (8*j+7)
```

- `block2944` · line 70 · unverified · axioms unavailable

```lean
theorem block2944 : ∀ j : ℕ, 2944 ≤ j → j < 2944+128 → Good (8*j+7)
```

- `block3072` · line 73 · unverified · axioms unavailable

```lean
theorem block3072 : ∀ j : ℕ, 3072 ≤ j → j < 3072+128 → Good (8*j+7)
```

- `block3200` · line 76 · unverified · axioms unavailable

```lean
theorem block3200 : ∀ j : ℕ, 3200 ≤ j → j < 3200+128 → Good (8*j+7)
```

- `block3328` · line 79 · unverified · axioms unavailable

```lean
theorem block3328 : ∀ j : ℕ, 3328 ≤ j → j < 3328+128 → Good (8*j+7)
```

- `block3456` · line 82 · unverified · axioms unavailable

```lean
theorem block3456 : ∀ j : ℕ, 3456 ≤ j → j < 3456+128 → Good (8*j+7)
```

- `block3584` · line 85 · unverified · axioms unavailable

```lean
theorem block3584 : ∀ j : ℕ, 3584 ≤ j → j < 3584+128 → Good (8*j+7)
```

- `block3712` · line 88 · unverified · axioms unavailable

```lean
theorem block3712 : ∀ j : ℕ, 3712 ≤ j → j < 3712+128 → Good (8*j+7)
```

- `block3840` · line 91 · unverified · axioms unavailable

```lean
theorem block3840 : ∀ j : ℕ, 3840 ≤ j → j < 3840+128 → Good (8*j+7)
```

- `block3968` · line 94 · unverified · axioms unavailable

```lean
theorem block3968 : ∀ j : ℕ, 3968 ≤ j → j < 3968+128 → Good (8*j+7)
```

- `block4096` · line 97 · unverified · axioms unavailable

```lean
theorem block4096 : ∀ j : ℕ, 4096 ≤ j → j < 4096+128 → Good (8*j+7)
```

- `block4224` · line 100 · unverified · axioms unavailable

```lean
theorem block4224 : ∀ j : ℕ, 4224 ≤ j → j < 4224+128 → Good (8*j+7)
```

- `block4352` · line 103 · unverified · axioms unavailable

```lean
theorem block4352 : ∀ j : ℕ, 4352 ≤ j → j < 4352+128 → Good (8*j+7)
```

- `block4480` · line 106 · unverified · axioms unavailable

```lean
theorem block4480 : ∀ j : ℕ, 4480 ≤ j → j < 4480+128 → Good (8*j+7)
```

- `block4608` · line 109 · unverified · axioms unavailable

```lean
theorem block4608 : ∀ j : ℕ, 4608 ≤ j → j < 4608+128 → Good (8*j+7)
```

- `block4736` · line 112 · unverified · axioms unavailable

```lean
theorem block4736 : ∀ j : ℕ, 4736 ≤ j → j < 4736+128 → Good (8*j+7)
```

- `block4864` · line 115 · unverified · axioms unavailable

```lean
theorem block4864 : ∀ j : ℕ, 4864 ≤ j → j < 4864+128 → Good (8*j+7)
```

- `block4992` · line 118 · unverified · axioms unavailable

```lean
theorem block4992 : ∀ j : ℕ, 4992 ≤ j → j < 4992+128 → Good (8*j+7)
```

- `block5120` · line 121 · unverified · axioms unavailable

```lean
theorem block5120 : ∀ j : ℕ, 5120 ≤ j → j < 5120+128 → Good (8*j+7)
```

- `block5248` · line 124 · unverified · axioms unavailable

```lean
theorem block5248 : ∀ j : ℕ, 5248 ≤ j → j < 5248+128 → Good (8*j+7)
```

- `block5376` · line 127 · unverified · axioms unavailable

```lean
theorem block5376 : ∀ j : ℕ, 5376 ≤ j → j < 5376+128 → Good (8*j+7)
```

- `block5504` · line 130 · unverified · axioms unavailable

```lean
theorem block5504 : ∀ j : ℕ, 5504 ≤ j → j < 5504+128 → Good (8*j+7)
```

- `block5632` · line 133 · unverified · axioms unavailable

```lean
theorem block5632 : ∀ j : ℕ, 5632 ≤ j → j < 5632+128 → Good (8*j+7)
```

- `block5760` · line 136 · unverified · axioms unavailable

```lean
theorem block5760 : ∀ j : ℕ, 5760 ≤ j → j < 5760+128 → Good (8*j+7)
```

- `block5888` · line 139 · unverified · axioms unavailable

```lean
theorem block5888 : ∀ j : ℕ, 5888 ≤ j → j < 5888+128 → Good (8*j+7)
```

- `block6016` · line 142 · unverified · axioms unavailable

```lean
theorem block6016 : ∀ j : ℕ, 6016 ≤ j → j < 6016+128 → Good (8*j+7)
```

- `block6144` · line 145 · unverified · axioms unavailable

```lean
theorem block6144 : ∀ j : ℕ, 6144 ≤ j → j < 6144+128 → Good (8*j+7)
```

- `block6272` · line 148 · unverified · axioms unavailable

```lean
theorem block6272 : ∀ j : ℕ, 6272 ≤ j → j < 6272+128 → Good (8*j+7)
```

- `block6400` · line 151 · unverified · axioms unavailable

```lean
theorem block6400 : ∀ j : ℕ, 6400 ≤ j → j < 6400+128 → Good (8*j+7)
```

- `block6528` · line 154 · unverified · axioms unavailable

```lean
theorem block6528 : ∀ j : ℕ, 6528 ≤ j → j < 6528+128 → Good (8*j+7)
```

- `block6656` · line 157 · unverified · axioms unavailable

```lean
theorem block6656 : ∀ j : ℕ, 6656 ≤ j → j < 6656+128 → Good (8*j+7)
```

- `block6784` · line 160 · unverified · axioms unavailable

```lean
theorem block6784 : ∀ j : ℕ, 6784 ≤ j → j < 6784+128 → Good (8*j+7)
```

- `block6912` · line 163 · unverified · axioms unavailable

```lean
theorem block6912 : ∀ j : ℕ, 6912 ≤ j → j < 6912+128 → Good (8*j+7)
```

- `block7040` · line 166 · unverified · axioms unavailable

```lean
theorem block7040 : ∀ j : ℕ, 7040 ≤ j → j < 7040+128 → Good (8*j+7)
```

- `block7168` · line 169 · unverified · axioms unavailable

```lean
theorem block7168 : ∀ j : ℕ, 7168 ≤ j → j < 7168+128 → Good (8*j+7)
```

- `block7296` · line 172 · unverified · axioms unavailable

```lean
theorem block7296 : ∀ j : ℕ, 7296 ≤ j → j < 7296+128 → Good (8*j+7)
```

- `block7424` · line 175 · unverified · axioms unavailable

```lean
theorem block7424 : ∀ j : ℕ, 7424 ≤ j → j < 7424+128 → Good (8*j+7)
```

- `block7552` · line 178 · unverified · axioms unavailable

```lean
theorem block7552 : ∀ j : ℕ, 7552 ≤ j → j < 7552+128 → Good (8*j+7)
```

- `block7680` · line 181 · unverified · axioms unavailable

```lean
theorem block7680 : ∀ j : ℕ, 7680 ≤ j → j < 7680+128 → Good (8*j+7)
```

- `block7808` · line 184 · unverified · axioms unavailable

```lean
theorem block7808 : ∀ j : ℕ, 7808 ≤ j → j < 7808+128 → Good (8*j+7)
```

- `block7936` · line 187 · unverified · axioms unavailable

```lean
theorem block7936 : ∀ j : ℕ, 7936 ≤ j → j < 7936+128 → Good (8*j+7)
```

- `block8064` · line 190 · unverified · axioms unavailable

```lean
theorem block8064 : ∀ j : ℕ, 8064 ≤ j → j < 8064+128 → Good (8*j+7)
```

- `all_blocks` · line 193 · unverified · axioms unavailable

```lean
theorem all_blocks : ∀ j : ℕ, 0 ≤ j → j < 8192 → Good (8*j+7)
```

### [`Bound.lean`](lean/unverified/Bound.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   LE ℕ
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

- `seven_small` · line 2 · unverified · axioms unavailable

```lean
theorem seven_small {m : ℕ} (hm : m ≤ 65536) (h7 : m%8=7) : Good m
```

- `small_squarefree_part` · line 6 · unverified · axioms unavailable

```lean
theorem small_squarefree_part {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hs : Squarefree m)
    (h : m ≤ 65536) : Good (k^2*m)
```

- `through_65536` · line 13 · unverified · axioms unavailable

```lean
theorem through_65536 {n : ℕ} (hn : 0 < n) (h : n ≤ 65536) : Good n
```

- `remaining_iff` · line 19 · unverified · axioms unavailable

```lean
theorem remaining_iff :
    (∀ n : ℕ, 0 < n → Good n) ↔
      ∀ m : ℕ, 65536 < m → Squarefree m → m%8 = 7 → ¬EasyNorm m → DivisorCover m
```

### [`Cert.lean`](lean/unverified/Cert.lean)

**unverified — fails.**

First error

> failed to synthesize instance of type class
>   HMod ℕ Nat ?m.139
> 
> Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

- `row_sound` · line 17 · unverified · axioms unavailable

```lean
lemma row_sound {n a : ℕ} (h : rowOK n a) : Good n
```

- `rows_sound` · line 23 · unverified · axioms unavailable

```lean
lemma rows_sound {i k a : ℕ} (h : rowsOK a i k) :
    ∀ j : ℕ, i ≤ j → j < i+k → Good (8*j+7)
```

- `append_blocks` · line 35 · unverified · axioms unavailable

```lean
lemma append_blocks {i k l : ℕ}
    (hl : ∀ j : ℕ, i ≤ j → j < k → Good (8*j+7))
    (hr : ∀ j : ℕ, k ≤ j → j < l → Good (8*j+7)) :
    ∀ j : ℕ, i ≤ j → j < l → Good (8*j+7)
```

### [`Checks.lean`](lean/unverified/Checks.lean)

**unverified — fails.**

First error

> Unknown identifier `squarefree_mul`

No named theorems or lemmas found.

### [`Core.lean`](lean/Core.lean)

**verified.**

- `FourSquares13.square_factor_of_product_neg_one` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.square_factor_of_product_neg_one.{u_1} {K : Type u_1} [Field K] [Fintype K] [DecidableEq K]
  (hn : ¬IsSquare (-1)) {x y : K} (h : x * y = -1) : IsSquare x ∨ IsSquare y
```

- `FourSquares13.square_or_neg_square` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.square_or_neg_square.{u_1} {K : Type u_1} [Field K] [Fintype K] [DecidableEq K] (hn : ¬IsSquare (-1))
  (x : K) : IsSquare x ∨ IsSquare (-x)
```

- `FourSquares13.square_parameter` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.square_parameter.{u_1} {K : Type u_1} [Field K] [Fintype K] [DecidableEq K] (hn : ¬IsSquare (-1))
  (h2 : 2 ≠ 0) (c : K) (hc : c ≠ 0) : ∃ a, (IsSquare 2 → a ≠ 0) ∧ ¬IsSquare (1 + (c * (a ^ 2 - 1)) ^ 2)
```

- `FourSquares13.prime_direction` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.prime_direction {p : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
  ∃ u s r, r ≠ 0 ∧ u + 4 * s ≠ 0 ∧ r ^ 2 + dir u s = 0
```

- `FourSquares13.nat_prime_direction` · line 117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.nat_prime_direction {p : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
  ∃ u s r, ¬p ∣ r ∧ p ∣ r ^ 2 + dir u s * (u + 4 * s) ^ 2
```

- `FourSquares13.lift_root` · line 129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.lift_root {p D r : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) (hr : ¬p ∣ r) (h : p ∣ r ^ 2 + D) (e : ℕ) :
  ∃ t, ¬p ∣ t ∧ p ^ (e + 1) ∣ t ^ 2 + D
```

- `FourSquares13.difference_squares` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.difference_squares {m r D : ℕ} (h2 : Nat.Coprime 2 m) (hr : r.Coprime m) (hd : m ∣ r ^ 2 + D) (n : ℕ) :
  ∃ v w, w ^ 2 + D * v ^ 2 ≡ n [MOD m]
```

- `FourSquares13.odd_local` · line 168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.odd_local {p : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) (n e : ℕ) :
  ∃ u s v w, w ^ 2 + dir u s * (u + 4 * s) ^ 2 * v ^ 2 ≡ n [MOD p ^ e]
```

- `FourSquares13.lift_two` · line 177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.lift_two {n : ℕ} (hn : n % 8 = 7) (e : ℕ) : ∃ b q, (2 * b + 1) ^ 2 + 550 = n + 2 ^ (e + 3) * q
```

- `FourSquares13.value_congr` · line 191 · verified · axioms `propext`

```lean
FourSquares13.value_congr {m u s v w a b c d : ℕ} (hu : u ≡ a [MOD m]) (hs : s ≡ b [MOD m]) (hv : v ≡ c [MOD m])
  (hw : w ≡ d [MOD m]) : value u s v w ≡ value a b c d [MOD m]
```

- `FourSquares13.local_value` · line 198 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.local_value {n : ℕ} (hn : n % 8 = 7) (m : ℕ) (hm : m ≠ 0) : ∃ u s v w, value u s v w ≡ n [MOD m]
```

- `FourSquares13.dir_square` · line 224 · verified · axioms `propext`

```lean
FourSquares13.dir_square (u s v : ℕ) :
  have x := 2 * u ^ 2 * v;
  have y := s * (u + 2 * s) * v;
  IsSquare ((x + 3 * y + 13 * y) * x * y * y)
```

- `FourSquares13.integral_ratio_congruence` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.integral_ratio_congruence {n : ℕ} (hn : n % 8 = 7) (m : ℕ) (hm : m ≠ 0) :
  ∃ x y w,
    0 < x ∧ 0 < y ∧ 0 < w ∧ n ≡ x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 [MOD m] ∧ ∃ a, x * y * y = (x + 3 * y + 13 * y) * a ^ 2
```

- `FourSquares13.simultaneous_congruence` · line 252 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.simultaneous_congruence {n : ℕ} (hn : n % 8 = 7) (m : ℕ) (hm : m ≠ 0) :
  ∃ x y w,
    0 < x ∧ 0 < y ∧ 0 < w ∧ n ≡ x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 [MOD m] ∧ IsSquare ((x + 3 * y + 13 * y) * x * y * y)
```

- `FourSquares13.sq_mod_eight` · line 259 · verified · axioms `propext`

```lean
FourSquares13.sq_mod_eight (x : ℕ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4
```

- `FourSquares13.not_three` · line 265 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquares13.not_three {n : ℕ} (hn : n % 8 = 7) (a b c : ℕ) : n ≠ a ^ 2 + b ^ 2 + c ^ 2
```

- `FourSquares13.forced_factor` · line 277 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.forced_factor {K n : ℕ} (hn : n % 8 = 7) (hk : K.factorial ∣ n + 1) : NeedsLarge K n
```

- `FourSquares13.progression` · line 297 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.progression {K n : ℕ} (h : 8 * K.factorial ∣ n + 1) : n % 8 = 7 ∧ NeedsLarge K n
```

- `FourSquares13.prime_obstruction` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.prime_obstruction (K N : ℕ) : ∃ p > N, Nat.Prime p ∧ p % 8 = 7 ∧ NeedsLarge K p
```

- `FourSquares13.exact_large_factor_examples` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.exact_large_factor_examples (K N : ℕ) : ∃ n > N, n % 8 = 7 ∧ NeedsLarge K n ∧ Good n
```

- `FourSquares13.split_square` · line 335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.split_square {L H : ℕ} (hL : 0 < L) (hs : IsSquare (L * H)) :
  ∃ g b a, 0 < g ∧ b.Coprime a ∧ L = g * b ^ 2 ∧ H = g * a ^ 2
```

- `FourSquares13.sharp_linear_bound` · line 353 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.sharp_linear_bound {x y z w : ℕ} (hzy : z ≤ y) :
  (x + 3 * y + 13 * z) ^ 2 ≤ 129 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2)
```

- `FourSquares13.divisor_criterion` · line 370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.divisor_criterion {n : ℕ} (hn : n % 8 = 7) : Good n ↔ DivisorCover n
```

- `FourSquares13.Good.scale` · line 404 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.Good.scale {n : ℕ} (h : Good n) {k : ℕ} (hk : 0 < k) : Good (k ^ 2 * n)
```

- `FourSquares13.good_of_three` · line 410 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquares13.good_of_three {n : ℕ} (hn : 0 < n) {a b c : ℕ} (h : n = a ^ 2 + b ^ 2 + c ^ 2) : Good n
```

- `FourSquares13.not_equal_39` · line 419 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.not_equal_39 : ¬∃ x y w, 39 = x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 ∧ IsSquare ((x + 3 * y + 13 * y) * x * y * y)
```

- `FourSquares13.good39` · line 428 · verified · axioms `propext`

```lean
FourSquares13.good39 : Good 39
```

- `FourSquares13.strict_local_gap` · line 430 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.strict_local_gap :
  (∀ (m : ℕ),
      m ≠ 0 →
        ∃ x y w,
          0 < x ∧
            0 < y ∧
              0 < w ∧ 39 ≡ x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 [MOD m] ∧ ∃ a, x * y * y = (x + 3 * y + 13 * y) * a ^ 2) ∧
    (¬∃ x y w, 39 = x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 ∧ IsSquare ((x + 3 * y + 13 * y) * x * y * y)) ∧ Good 39
```

### [`Dens.lean`](lean/Dens.lean)

**verified.**

- `FourSquares13.square_factor_of_product_neg_one` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.square_factor_of_product_neg_one.{u_1} {K : Type u_1} [Field K] [Fintype K] [DecidableEq K]
  (hn : ¬IsSquare (-1)) {x y : K} (h : x * y = -1) : IsSquare x ∨ IsSquare y
```

- `FourSquares13.square_or_neg_square` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.square_or_neg_square.{u_1} {K : Type u_1} [Field K] [Fintype K] [DecidableEq K] (hn : ¬IsSquare (-1))
  (x : K) : IsSquare x ∨ IsSquare (-x)
```

- `FourSquares13.square_parameter` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.square_parameter.{u_1} {K : Type u_1} [Field K] [Fintype K] [DecidableEq K] (hn : ¬IsSquare (-1))
  (h2 : 2 ≠ 0) (c : K) (hc : c ≠ 0) : ∃ a, (IsSquare 2 → a ≠ 0) ∧ ¬IsSquare (1 + (c * (a ^ 2 - 1)) ^ 2)
```

- `FourSquares13.prime_direction` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.prime_direction {p : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
  ∃ u s r, r ≠ 0 ∧ u + 4 * s ≠ 0 ∧ r ^ 2 + FourSquares13.dir u s = 0
```

- `FourSquares13.nat_prime_direction` · line 117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.nat_prime_direction {p : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
  ∃ u s r, ¬p ∣ r ∧ p ∣ r ^ 2 + FourSquares13.dir u s * (u + 4 * s) ^ 2
```

- `FourSquares13.lift_root` · line 129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.lift_root {p D r : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) (hr : ¬p ∣ r) (h : p ∣ r ^ 2 + D) (e : ℕ) :
  ∃ t, ¬p ∣ t ∧ p ^ (e + 1) ∣ t ^ 2 + D
```

- `FourSquares13.difference_squares` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.difference_squares {m r D : ℕ} (h2 : Nat.Coprime 2 m) (hr : r.Coprime m) (hd : m ∣ r ^ 2 + D) (n : ℕ) :
  ∃ v w, w ^ 2 + D * v ^ 2 ≡ n [MOD m]
```

- `FourSquares13.odd_local` · line 168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.odd_local {p : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) (n e : ℕ) :
  ∃ u s v w, w ^ 2 + FourSquares13.dir u s * (u + 4 * s) ^ 2 * v ^ 2 ≡ n [MOD p ^ e]
```

- `FourSquares13.lift_two` · line 177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.lift_two {n : ℕ} (hn : n % 8 = 7) (e : ℕ) : ∃ b q, (2 * b + 1) ^ 2 + 550 = n + 2 ^ (e + 3) * q
```

- `FourSquares13.value_congr` · line 191 · verified · axioms `propext`

```lean
FourSquares13.value_congr {m u s v w a b c d : ℕ} (hu : u ≡ a [MOD m]) (hs : s ≡ b [MOD m]) (hv : v ≡ c [MOD m])
  (hw : w ≡ d [MOD m]) : FourSquares13.value u s v w ≡ FourSquares13.value a b c d [MOD m]
```

- `FourSquares13.local_value` · line 198 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.local_value {n : ℕ} (hn : n % 8 = 7) (m : ℕ) (hm : m ≠ 0) :
  ∃ u s v w, FourSquares13.value u s v w ≡ n [MOD m]
```

- `FourSquares13.dir_square` · line 224 · verified · axioms `propext`

```lean
FourSquares13.dir_square (u s v : ℕ) :
  have x := 2 * u ^ 2 * v;
  have y := s * (u + 2 * s) * v;
  IsSquare ((x + 3 * y + 13 * y) * x * y * y)
```

- `FourSquares13.integral_ratio_congruence` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.integral_ratio_congruence {n : ℕ} (hn : n % 8 = 7) (m : ℕ) (hm : m ≠ 0) :
  ∃ x y w,
    0 < x ∧ 0 < y ∧ 0 < w ∧ n ≡ x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 [MOD m] ∧ ∃ a, x * y * y = (x + 3 * y + 13 * y) * a ^ 2
```

- `FourSquares13.simultaneous_congruence` · line 252 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.simultaneous_congruence {n : ℕ} (hn : n % 8 = 7) (m : ℕ) (hm : m ≠ 0) :
  ∃ x y w,
    0 < x ∧ 0 < y ∧ 0 < w ∧ n ≡ x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 [MOD m] ∧ IsSquare ((x + 3 * y + 13 * y) * x * y * y)
```

- `FourSquares13.sq_mod_eight` · line 259 · verified · axioms `propext`

```lean
FourSquares13.sq_mod_eight (x : ℕ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4
```

- `FourSquares13.not_three` · line 265 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquares13.not_three {n : ℕ} (hn : n % 8 = 7) (a b c : ℕ) : n ≠ a ^ 2 + b ^ 2 + c ^ 2
```

- `FourSquares13.forced_factor` · line 277 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.forced_factor {K n : ℕ} (hn : n % 8 = 7) (hk : K.factorial ∣ n + 1) : FourSquares13.NeedsLarge K n
```

- `FourSquares13.progression` · line 297 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.progression {K n : ℕ} (h : 8 * K.factorial ∣ n + 1) : n % 8 = 7 ∧ FourSquares13.NeedsLarge K n
```

- `FourSquares13.prime_obstruction` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.prime_obstruction (K N : ℕ) : ∃ p > N, Nat.Prime p ∧ p % 8 = 7 ∧ FourSquares13.NeedsLarge K p
```

- `FourSquares13.exact_large_factor_examples` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.exact_large_factor_examples (K N : ℕ) :
  ∃ n > N, n % 8 = 7 ∧ FourSquares13.NeedsLarge K n ∧ FourSquares13.Good n
```

- `FourSquares13.split_square` · line 335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.split_square {L H : ℕ} (hL : 0 < L) (hs : IsSquare (L * H)) :
  ∃ g b a, 0 < g ∧ b.Coprime a ∧ L = g * b ^ 2 ∧ H = g * a ^ 2
```

- `FourSquares13.sharp_linear_bound` · line 353 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.sharp_linear_bound {x y z w : ℕ} (hzy : z ≤ y) :
  (x + 3 * y + 13 * z) ^ 2 ≤ 129 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2)
```

- `FourSquares13.divisor_criterion` · line 370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.divisor_criterion {n : ℕ} (hn : n % 8 = 7) : FourSquares13.Good n ↔ FourSquares13.DivisorCover n
```

- `FourSquares13.Good.scale` · line 404 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.Good.scale {n : ℕ} (h : FourSquares13.Good n) {k : ℕ} (hk : 0 < k) : FourSquares13.Good (k ^ 2 * n)
```

- `FourSquares13.good_of_three` · line 410 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquares13.good_of_three {n : ℕ} (hn : 0 < n) {a b c : ℕ} (h : n = a ^ 2 + b ^ 2 + c ^ 2) : FourSquares13.Good n
```

- `FourSquares13.not_equal_39` · line 419 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.not_equal_39 : ¬∃ x y w, 39 = x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 ∧ IsSquare ((x + 3 * y + 13 * y) * x * y * y)
```

- `FourSquares13.good39` · line 428 · verified · axioms `propext`

```lean
FourSquares13.good39 : FourSquares13.Good 39
```

- `FourSquares13.strict_local_gap` · line 430 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.strict_local_gap :
  (∀ (m : ℕ),
      m ≠ 0 →
        ∃ x y w,
          0 < x ∧
            0 < y ∧
              0 < w ∧ 39 ≡ x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 [MOD m] ∧ ∃ a, x * y * y = (x + 3 * y + 13 * y) * a ^ 2) ∧
    (¬∃ x y w, 39 = x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 ∧ IsSquare ((x + 3 * y + 13 * y) * x * y * y)) ∧ FourSquares13.Good 39
```

- `FourSquares13.sparse_primes` · line 442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.sparse_primes {C : ℕ} (hc : 0 < C) : ∃ X, 4 ≤ X ∧ 4 * (C * X).primeCounting < X
```

- `FourSquares13.sum_invsq` · line 463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.sum_invsq {s : Finset ℕ} {B : ℕ} (hb : 4 ≤ B) (hs : ∀ p ∈ s, 5 ≤ p ∧ p ≤ B) : ∑ p ∈ s, 1 / ↑p ^ 2 ≤ 1 / 4
```

- `FourSquares13.small_image` · line 497 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.small_image {p D : ℕ} [Fact (Nat.Prime p)] (s : Finset ℕ) (f : ℕ → ZMod p)
  (h : ∀ t ∈ s, f t ^ 2 + ↑D = 0) : (Finset.image f s).card ≤ 2
```

- `FourSquares13.same_root` · line 509 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.same_root {x y p D : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) (hD : ¬p ∣ D) (hx : p ^ 2 ∣ x ^ 2 + D)
  (hy : p ^ 2 ∣ y ^ 2 + D) (h : x ≡ y [MOD p]) : x ≡ y [MOD p ^ 2]
```

- `FourSquares13.bad_bound` · line 527 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.bad_bound {A B D X p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) (ha : ¬p ∣ A) (hd : ¬p ∣ D) :
  (FourSquares13.bad A B D X p).card ≤ (X / p ^ 2 + 1) * 2
```

- `FourSquares13.sieve_card` · line 557 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.sieve_card {A B D X Y : ℕ} (hY : 4 ≤ Y) (hX : 4 * Y.primeCounting < X) (s : Finset ℕ)
  (hs : ∀ p ∈ s, 5 ≤ p ∧ p ≤ Y ∧ Nat.Prime p ∧ ¬p ∣ A ∧ ¬p ∣ D) : (s.biUnion (FourSquares13.bad A B D X)).card < X
```

- `FourSquares13.sieve` · line 586 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.sieve {A B D : ℕ} (ha : 0 < A) (hd : 0 < D)
  (hgood : ∀ (t p : ℕ), Nat.Prime p → p ^ 2 ∣ (A * t + B) ^ 2 + D → 5 ≤ p ∧ ¬p ∣ A ∧ ¬p ∣ D) :
  ∃ t, Squarefree ((A * t + B) ^ 2 + D)
```

- `FourSquares13.remove_primes` · line 618 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.remove_primes {M D : ℕ} (hd : 0 < D) :
  ∃ P, 0 < P ∧ M.Coprime P ∧ P ∣ D ∧ ∀ (p : ℕ), Nat.Prime p → ¬p ∣ M → p ∣ D → p ∣ P
```

- `FourSquares13.squarefree_shift` · line 633 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.squarefree_shift {n M D w : ℕ} (hs : Squarefree n) (hm : 0 < M) (hm6 : 6 ∣ M) (hd : 0 < D)
  (h : n ≡ w ^ 2 + D [MOD M ^ 2]) (N : ℕ) : ∃ W, N < W ∧ W ≡ w [MOD M ^ 2] ∧ Squarefree (W ^ 2 + D)
```

- `FourSquares13.squarefree_progression` · line 674 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.squarefree_progression {n : ℕ} (hs : Squarefree n) (h7 : n % 8 = 7) {m : ℕ} (hm : 0 < m) (N : ℕ) :
  ∃ k > N,
    Squarefree k ∧
      k % 8 = 7 ∧
        k ≡ n [MOD m] ∧
          FourSquares13.Good k ∧
            ∃ x y w a, 0 < x ∧ 0 < y ∧ k = x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 ∧ x * y * y = (x + 16 * y) * a ^ 2
```

- `FourSquares13.large_squarefree_solutions` · line 698 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.large_squarefree_solutions (K N : ℕ) :
  ∃ k > N, Squarefree k ∧ k % 8 = 7 ∧ FourSquares13.NeedsLarge K k ∧ FourSquares13.Good k
```

### [`DenseAvoid.lean`](lean/DenseAvoid.lean)

**verified.**

- `FourSquares13.square_factor_of_product_neg_one` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.square_factor_of_product_neg_one.{u_1} {K : Type u_1} [Field K] [Fintype K] [DecidableEq K]
  (hn : ¬IsSquare (-1)) {x y : K} (h : x * y = -1) : IsSquare x ∨ IsSquare y
```

- `FourSquares13.square_or_neg_square` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.square_or_neg_square.{u_1} {K : Type u_1} [Field K] [Fintype K] [DecidableEq K] (hn : ¬IsSquare (-1))
  (x : K) : IsSquare x ∨ IsSquare (-x)
```

- `FourSquares13.square_parameter` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.square_parameter.{u_1} {K : Type u_1} [Field K] [Fintype K] [DecidableEq K] (hn : ¬IsSquare (-1))
  (h2 : 2 ≠ 0) (c : K) (hc : c ≠ 0) : ∃ a, (IsSquare 2 → a ≠ 0) ∧ ¬IsSquare (1 + (c * (a ^ 2 - 1)) ^ 2)
```

- `FourSquares13.prime_direction` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.prime_direction {p : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
  ∃ u s r, r ≠ 0 ∧ u + 4 * s ≠ 0 ∧ r ^ 2 + FourSquares13.dir u s = 0
```

- `FourSquares13.nat_prime_direction` · line 117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.nat_prime_direction {p : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
  ∃ u s r, ¬p ∣ r ∧ p ∣ r ^ 2 + FourSquares13.dir u s * (u + 4 * s) ^ 2
```

- `FourSquares13.lift_root` · line 129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.lift_root {p D r : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) (hr : ¬p ∣ r) (h : p ∣ r ^ 2 + D) (e : ℕ) :
  ∃ t, ¬p ∣ t ∧ p ^ (e + 1) ∣ t ^ 2 + D
```

- `FourSquares13.difference_squares` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.difference_squares {m r D : ℕ} (h2 : Nat.Coprime 2 m) (hr : r.Coprime m) (hd : m ∣ r ^ 2 + D) (n : ℕ) :
  ∃ v w, w ^ 2 + D * v ^ 2 ≡ n [MOD m]
```

- `FourSquares13.odd_local` · line 168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.odd_local {p : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) (n e : ℕ) :
  ∃ u s v w, w ^ 2 + FourSquares13.dir u s * (u + 4 * s) ^ 2 * v ^ 2 ≡ n [MOD p ^ e]
```

- `FourSquares13.lift_two` · line 177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.lift_two {n : ℕ} (hn : n % 8 = 7) (e : ℕ) : ∃ b q, (2 * b + 1) ^ 2 + 550 = n + 2 ^ (e + 3) * q
```

- `FourSquares13.value_congr` · line 191 · verified · axioms `propext`

```lean
FourSquares13.value_congr {m u s v w a b c d : ℕ} (hu : u ≡ a [MOD m]) (hs : s ≡ b [MOD m]) (hv : v ≡ c [MOD m])
  (hw : w ≡ d [MOD m]) : FourSquares13.value u s v w ≡ FourSquares13.value a b c d [MOD m]
```

- `FourSquares13.local_value` · line 198 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.local_value {n : ℕ} (hn : n % 8 = 7) (m : ℕ) (hm : m ≠ 0) :
  ∃ u s v w, FourSquares13.value u s v w ≡ n [MOD m]
```

- `FourSquares13.dir_square` · line 224 · verified · axioms `propext`

```lean
FourSquares13.dir_square (u s v : ℕ) :
  have x := 2 * u ^ 2 * v;
  have y := s * (u + 2 * s) * v;
  IsSquare ((x + 3 * y + 13 * y) * x * y * y)
```

- `FourSquares13.integral_ratio_congruence` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.integral_ratio_congruence {n : ℕ} (hn : n % 8 = 7) (m : ℕ) (hm : m ≠ 0) :
  ∃ x y w,
    0 < x ∧ 0 < y ∧ 0 < w ∧ n ≡ x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 [MOD m] ∧ ∃ a, x * y * y = (x + 3 * y + 13 * y) * a ^ 2
```

- `FourSquares13.simultaneous_congruence` · line 252 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.simultaneous_congruence {n : ℕ} (hn : n % 8 = 7) (m : ℕ) (hm : m ≠ 0) :
  ∃ x y w,
    0 < x ∧ 0 < y ∧ 0 < w ∧ n ≡ x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 [MOD m] ∧ IsSquare ((x + 3 * y + 13 * y) * x * y * y)
```

- `FourSquares13.sq_mod_eight` · line 259 · verified · axioms `propext`

```lean
FourSquares13.sq_mod_eight (x : ℕ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4
```

- `FourSquares13.not_three` · line 265 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquares13.not_three {n : ℕ} (hn : n % 8 = 7) (a b c : ℕ) : n ≠ a ^ 2 + b ^ 2 + c ^ 2
```

- `FourSquares13.forced_factor` · line 277 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.forced_factor {K n : ℕ} (hn : n % 8 = 7) (hk : K.factorial ∣ n + 1) : FourSquares13.NeedsLarge K n
```

- `FourSquares13.progression` · line 297 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.progression {K n : ℕ} (h : 8 * K.factorial ∣ n + 1) : n % 8 = 7 ∧ FourSquares13.NeedsLarge K n
```

- `FourSquares13.prime_obstruction` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.prime_obstruction (K N : ℕ) : ∃ p > N, Nat.Prime p ∧ p % 8 = 7 ∧ FourSquares13.NeedsLarge K p
```

- `FourSquares13.exact_large_factor_examples` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.exact_large_factor_examples (K N : ℕ) :
  ∃ n > N, n % 8 = 7 ∧ FourSquares13.NeedsLarge K n ∧ FourSquares13.Good n
```

- `FourSquares13.split_square` · line 335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.split_square {L H : ℕ} (hL : 0 < L) (hs : IsSquare (L * H)) :
  ∃ g b a, 0 < g ∧ b.Coprime a ∧ L = g * b ^ 2 ∧ H = g * a ^ 2
```

- `FourSquares13.sharp_linear_bound` · line 353 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.sharp_linear_bound {x y z w : ℕ} (hzy : z ≤ y) :
  (x + 3 * y + 13 * z) ^ 2 ≤ 129 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2)
```

- `FourSquares13.divisor_criterion` · line 370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.divisor_criterion {n : ℕ} (hn : n % 8 = 7) : FourSquares13.Good n ↔ FourSquares13.DivisorCover n
```

- `FourSquares13.Good.scale` · line 404 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.Good.scale {n : ℕ} (h : FourSquares13.Good n) {k : ℕ} (hk : 0 < k) : FourSquares13.Good (k ^ 2 * n)
```

- `FourSquares13.good_of_three` · line 410 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquares13.good_of_three {n : ℕ} (hn : 0 < n) {a b c : ℕ} (h : n = a ^ 2 + b ^ 2 + c ^ 2) : FourSquares13.Good n
```

- `FourSquares13.not_equal_39` · line 419 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.not_equal_39 : ¬∃ x y w, 39 = x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 ∧ IsSquare ((x + 3 * y + 13 * y) * x * y * y)
```

- `FourSquares13.good39` · line 428 · verified · axioms `propext`

```lean
FourSquares13.good39 : FourSquares13.Good 39
```

- `FourSquares13.strict_local_gap` · line 430 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.strict_local_gap :
  (∀ (m : ℕ),
      m ≠ 0 →
        ∃ x y w,
          0 < x ∧
            0 < y ∧
              0 < w ∧ 39 ≡ x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 [MOD m] ∧ ∃ a, x * y * y = (x + 3 * y + 13 * y) * a ^ 2) ∧
    (¬∃ x y w, 39 = x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 ∧ IsSquare ((x + 3 * y + 13 * y) * x * y * y)) ∧ FourSquares13.Good 39
```

- `FourSquares13.sparse_primes` · line 442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.sparse_primes {C : ℕ} (hc : 0 < C) : ∃ X, 4 ≤ X ∧ 4 * (C * X).primeCounting < X
```

- `FourSquares13.sum_invsq` · line 463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.sum_invsq {s : Finset ℕ} {B : ℕ} (hb : 4 ≤ B) (hs : ∀ p ∈ s, 5 ≤ p ∧ p ≤ B) : ∑ p ∈ s, 1 / ↑p ^ 2 ≤ 1 / 4
```

- `FourSquares13.small_image` · line 497 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.small_image {p D : ℕ} [Fact (Nat.Prime p)] (s : Finset ℕ) (f : ℕ → ZMod p)
  (h : ∀ t ∈ s, f t ^ 2 + ↑D = 0) : (Finset.image f s).card ≤ 2
```

- `FourSquares13.same_root` · line 509 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.same_root {x y p D : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) (hD : ¬p ∣ D) (hx : p ^ 2 ∣ x ^ 2 + D)
  (hy : p ^ 2 ∣ y ^ 2 + D) (h : x ≡ y [MOD p]) : x ≡ y [MOD p ^ 2]
```

- `FourSquares13.bad_bound` · line 527 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.bad_bound {A B D X p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) (ha : ¬p ∣ A) (hd : ¬p ∣ D) :
  (FourSquares13.bad A B D X p).card ≤ (X / p ^ 2 + 1) * 2
```

- `FourSquares13.sieve_card` · line 557 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.sieve_card {A B D X Y : ℕ} (hY : 4 ≤ Y) (hX : 4 * Y.primeCounting < X) (s : Finset ℕ)
  (hs : ∀ p ∈ s, 5 ≤ p ∧ p ≤ Y ∧ Nat.Prime p ∧ ¬p ∣ A ∧ ¬p ∣ D) : (s.biUnion (FourSquares13.bad A B D X)).card < X
```

- `FourSquares13.sieve` · line 586 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.sieve {A B D : ℕ} (ha : 0 < A) (hd : 0 < D)
  (hgood : ∀ (t p : ℕ), Nat.Prime p → p ^ 2 ∣ (A * t + B) ^ 2 + D → 5 ≤ p ∧ ¬p ∣ A ∧ ¬p ∣ D) :
  ∃ t, Squarefree ((A * t + B) ^ 2 + D)
```

- `FourSquares13.remove_primes` · line 618 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.remove_primes {M D : ℕ} (hd : 0 < D) :
  ∃ P, 0 < P ∧ M.Coprime P ∧ P ∣ D ∧ ∀ (p : ℕ), Nat.Prime p → ¬p ∣ M → p ∣ D → p ∣ P
```

- `FourSquares13.squarefree_shift` · line 633 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.squarefree_shift {n M D w : ℕ} (hs : Squarefree n) (hm : 0 < M) (hm6 : 6 ∣ M) (hd : 0 < D)
  (h : n ≡ w ^ 2 + D [MOD M ^ 2]) (N : ℕ) : ∃ W, N < W ∧ W ≡ w [MOD M ^ 2] ∧ Squarefree (W ^ 2 + D)
```

- `FourSquares13.squarefree_progression` · line 674 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.squarefree_progression {n : ℕ} (hs : Squarefree n) (h7 : n % 8 = 7) {m : ℕ} (hm : 0 < m) (N : ℕ) :
  ∃ k > N,
    Squarefree k ∧
      k % 8 = 7 ∧
        k ≡ n [MOD m] ∧
          FourSquares13.Good k ∧
            ∃ x y w a, 0 < x ∧ 0 < y ∧ k = x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 ∧ x * y * y = (x + 16 * y) * a ^ 2
```

- `FourSquares13.large_squarefree_solutions` · line 698 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.large_squarefree_solutions (K N : ℕ) :
  ∃ k > N, Squarefree k ∧ k % 8 = 7 ∧ FourSquares13.NeedsLarge K k ∧ FourSquares13.Good k
```

- `FourSquares13.small_prime_square` · line 717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.small_prime_square {p K : ℕ} [hp : Fact (Nat.Prime p)] (h7 : p % 8 = 7) (hk : K.factorial ∣ p + 1) {q : ℕ}
  (hq : Nat.Prime q) (h : q ≤ K) : IsSquare ↑q
```

- `FourSquares13.smooth_square` · line 739 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.smooth_square {p K : ℕ} [hp : Fact (Nat.Prime p)] (h7 : p % 8 = 7) (hk : K.factorial ∣ p + 1) (D : ℕ)
  (h : FourSquares13.Smooth K D) : IsSquare ↑D
```

- `FourSquares13.excludes_smooth` · line 751 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.excludes_smooth {p K n : ℕ} [hp : Fact (Nat.Prime p)] (h7 : p % 8 = 7) (hk : K.factorial ∣ p + 1)
  (hpk : K < p) (hn : Squarefree n) (hd : p ∣ n) {w D v : ℕ} (he : n = w ^ 2 + D * v ^ 2) : ¬FourSquares13.Smooth K D
```

- `FourSquares13.minus_primes` · line 774 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.minus_primes {n m : ℕ} (hs : Squarefree n) (h7 : n % 8 = 7) (hm : 0 < m) (K : ℕ) :
  ∃ p u, Nat.Prime p ∧ K < p ∧ p % 8 = 7 ∧ K.factorial ∣ p + 1 ∧ Squarefree u ∧ u % 8 = 7 ∧ u ≡ n [MOD m] ∧ p ∣ u
```

- `FourSquares13.dense_escaping` · line 801 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.dense_escaping {n : ℕ} (hs : Squarefree n) (h7 : n % 8 = 7) {m : ℕ} (hm : 0 < m) (K N : ℕ) :
  ∃ k > N,
    Squarefree k ∧
      k % 8 = 7 ∧
        k ≡ n [MOD m] ∧ FourSquares13.Good k ∧ ∀ (w D v : ℕ), k = w ^ 2 + D * v ^ 2 → ¬FourSquares13.Smooth K D
```

### [`Density.lean`](lean/unverified/Density.lean)

**unverified — fails.**

First error

> Details omitted by the publication scan.

- `squarefree_progression` · line 2 · unverified · axioms unavailable

```lean
theorem squarefree_progression {n : ℕ} (hs : Squarefree n) (h7 : n%8=7)
    {m : ℕ} (hm : 0 < m) (N : ℕ) :
    ∃ k > N, Squarefree k ∧ k%8=7 ∧ k ≡ n [MOD m] ∧ Good k ∧
      ∃ x y w a : ℕ, 0 < x ∧ 0 < y ∧ k = x^2+y^2+y^2+w^2 ∧ x*y*y = (x+16*y)*a^2
```

- `large_squarefree_solutions` · line 26 · unverified · axioms unavailable

```lean
theorem large_squarefree_solutions (K N : ℕ) :
    ∃ k > N, Squarefree k ∧ k%8=7 ∧ NeedsLarge K k ∧ Good k
```

### [`Finish.lean`](lean/unverified/Finish.lean)

**unverified — fails.**

First error

> unexpected identifier; expected command

- `small_norm_good` · line 4 · unverified · axioms unavailable

```lean
lemma small_norm_good {D n : ℕ} (hn : n%8=7) (hd : D=6 ∨ D=14 ∨ D=22)
    (h : ∃ x y : ℤ, (n:ℤ) = x^2 + D*y^2) : Good n
```

- `easy_good` · line 26 · unverified · axioms unavailable

```lean
lemma easy_good {n : ℕ} (hn : n%8=7) (h : EasyNorm n) : Good n
```

- `reduction` · line 32 · unverified · axioms unavailable

```lean
theorem reduction :
    (∀ n : ℕ, 0 < n → Good n) ↔
      ∀ m : ℕ, Squarefree m → m%8 = 7 → ¬EasyNorm m → DivisorCover m
```

### [`Full.lean`](lean/Full.lean)

**verified.**

- `ThreeSquares.BRed.comp` · line 21 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquares.BRed.comp {A B C A1 B1 C1 : ℤ} (p q r s : ℤ) (hd : p * s - q * r = 1) (hA : A1 = ThreeSquares.bA A B C p r)
  (hB : B1 = ThreeSquares.bB A B C p q r s) (hC : C1 = ThreeSquares.bA A B C q s) (h : ThreeSquares.BRed A1 B1 C1) :
  ThreeSquares.BRed A B C
```

- `ThreeSquares.round_exists` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.round_exists (a b : ℤ) (ha : 0 < a) : ∃ k, -a ≤ 2 * (b - k * a) ∧ 2 * (b - k * a) ≤ a
```

- `ThreeSquares.bred` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.bred (n : ℕ) (A B C : ℤ) : A ≤ ↑n → 0 < A → 0 < A * C - B ^ 2 → ThreeSquares.BRed A B C
```

- `ThreeSquares.bred_bound` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.bred_bound (A B C : ℤ) (hA : 0 < A) (hD : 0 < A * C - B ^ 2) :
  ∃ p q r s,
    p * s - q * r = 1 ∧
      0 < ThreeSquares.bA A B C p r ∧
        -ThreeSquares.bA A B C p r ≤ 2 * ThreeSquares.bB A B C p q r s ∧
          2 * ThreeSquares.bB A B C p q r s ≤ ThreeSquares.bA A B C p r ∧
            ThreeSquares.bA A B C p r ≤ ThreeSquares.bA A B C q s ∧
              ThreeSquares.bA A B C p r * ThreeSquares.bA A B C q s - ThreeSquares.bB A B C p q r s ^ 2 = A * C - B ^ 2
```

- `ThreeSquares.aux_bound` · line 100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.aux_bound (A B C D : ℤ) (hpos : 0 < A) (hl : -A ≤ 2 * B) (hu : 2 * B ≤ A) (hle : A ≤ C)
  (hdet : A * C - B ^ 2 = D) : 3 * A ^ 2 ≤ 4 * D
```

- `ThreeSquares.aux_lt` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.aux_lt (a c22 c12 A : ℤ) (hge : 2 ≤ a) (hminor : c22 * a - c12 ^ 2 = A) (hpos : 0 < A)
  (hbound : 3 * A ^ 2 ≤ 4 * a) (hk1 : -a ≤ 2 * c12) (hk2 : 2 * c12 ≤ a) : c22 < a
```

- `ThreeSquares.IsSum3.of_subst` · line 134 · verified · axioms `propext`

```lean
ThreeSquares.IsSum3.of_subst {f g : ℤ → ℤ → ℤ → ℤ} (m11 m12 m13 m21 m22 m23 m31 m32 m33 : ℤ)
  (hfg :
    ∀ (x y z : ℤ),
      f x y z = g (m11 * x + m12 * y + m13 * z) (m21 * x + m22 * y + m23 * z) (m31 * x + m32 * y + m33 * z))
  (h : ThreeSquares.IsSum3 g) : ThreeSquares.IsSum3 f
```

- `ThreeSquares.tern_one` · line 148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.tern_one (a12 a13 a22 a23 a33 : ℤ) (h2 : 0 < a22 - a12 ^ 2)
  (h3 : a22 * a33 + 2 * a12 * a13 * a23 - a23 ^ 2 - a22 * a13 ^ 2 - a33 * a12 ^ 2 = 1) :
  ThreeSquares.IsSum3 (ThreeSquares.tform 1 a12 a13 a22 a23 a33)
```

- `ThreeSquares.tern` · line 183 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.tern (n : ℕ) (a11 a12 a13 a22 a23 a33 : ℤ) :
  a11 ≤ ↑n →
    0 < a11 →
      0 < a11 * a22 - a12 ^ 2 →
        a11 * a22 * a33 + 2 * a12 * a13 * a23 - a11 * a23 ^ 2 - a22 * a13 ^ 2 - a33 * a12 ^ 2 = 1 →
          ThreeSquares.IsSum3 (ThreeSquares.tform a11 a12 a13 a22 a23 a33)
```

- `ThreeSquares.forms_main` · line 257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.forms_main (a11 a12 a13 a22 a23 a33 : ℤ) (h1 : 0 < a11) (h2 : 0 < a11 * a22 - a12 ^ 2)
  (h3 : a11 * a22 * a33 + 2 * a12 * a13 * a23 - a11 * a23 ^ 2 - a22 * a13 ^ 2 - a33 * a12 ^ 2 = 1) :
  ∃ u11 u12 u13 u21 u22 u23 u31 u32 u33,
    ∀ (x y z : ℤ),
      a11 * x ^ 2 + a22 * y ^ 2 + a33 * z ^ 2 + 2 * a12 * x * y + 2 * a13 * x * z + 2 * a23 * y * z =
        (u11 * x + u12 * y + u13 * z) ^ 2 + (u21 * x + u22 * y + u23 * z) ^ 2 + (u31 * x + u32 * y + u33 * z) ^ 2
```

- `ThreeSquares.exists_sq_of_jacobi` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.exists_sq_of_jacobi (p d : ℕ) (hp : Nat.Prime p) (h : jacobiSym (-↑d) p = 1) : ∃ b, ↑p ∣ b ^ 2 + ↑d
```

- `ThreeSquares.jacobi_neg` · line 287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.jacobi_neg (p d : ℕ) : jacobiSym (-↑d) p = jacobiSym (-1) p * jacobiSym (↑d) p
```

- `ThreeSquares.jacobi_case_one` · line 292 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.jacobi_case_one (p d : ℕ) (hp4 : p % 4 = 1) (hd4 : d % 4 = 1) (hdvd : d ∣ p + 1) : jacobiSym (-↑d) p = 1
```

- `ThreeSquares.jacobi_p_d` · line 312 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.jacobi_p_d (p d : ℕ) (hd8 : d % 8 = 1 ∨ d % 8 = 3) (hdvd : d ∣ 2 * p + 1) : jacobiSym (↑p) d = 1
```

- `ThreeSquares.jacobi_case_two` · line 333 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.jacobi_case_two (p d : ℕ) (hres : p % 4 = 1 ∧ (d % 8 = 1 ∨ d % 8 = 3) ∨ p % 4 = 3 ∧ d % 8 = 3)
  (hdvd : d ∣ 2 * p + 1) : jacobiSym (-↑d) p = 1
```

- `ThreeSquares.exists_prime_in_progression` · line 349 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.exists_prime_in_progression (N r : ℕ) (hN : 0 < N) (hr : r.Coprime (4 * N)) (hlt : r < 4 * N) :
  ∃ p j, Nat.Prime p ∧ p = 4 * N * j + r
```

- `ThreeSquares.coprime_four_mul` · line 363 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.coprime_four_mul (N r a b : ℕ) (hodd : r % 2 = 1) (h : a * r + 1 = b * N) : r.Coprime (4 * N)
```

- `ThreeSquares.lift_two` · line 376 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.lift_two (p d : ℕ) (hp2 : p % 2 = 1) (hd : d % 2 = 1) (b0 : ℤ) (h : ↑p ∣ b0 ^ 2 + ↑d) :
  ∃ b, 2 * ↑p ∣ b ^ 2 + ↑d
```

- `ThreeSquares.arith_odd` · line 396 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.arith_odd (N r c : ℕ) (hN : 2 ≤ N) (hrel : 2 * r + 1 = c * N) (hc : c % 2 = 1)
  (hres : r % 4 = 1 ∧ (c % 8 = 1 ∨ c % 8 = 3) ∨ r % 4 = 3 ∧ c % 8 = 3) (hlt : r < 4 * N) :
  ∃ d b, 0 < d ∧ 0 < d * ↑N - 1 ∧ d * ↑N - 1 ∣ b ^ 2 + d
```

- `ThreeSquares.arith_even` · line 425 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.arith_even (N : ℕ) (hN : N % 4 = 2) : ∃ d b, 0 < d ∧ 0 < d * ↑N - 1 ∧ d * ↑N - 1 ∣ b ^ 2 + d
```

- `ThreeSquares.arith_main` · line 451 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.arith_main (n : ℤ) (hn : 2 ≤ n) (h4 : n % 4 ≠ 0) (h8 : n % 8 ≠ 7) :
  ∃ d b, 0 < d ∧ 0 < d * n - 1 ∧ d * n - 1 ∣ b ^ 2 + d
```

- `ThreeSquares.sum_three_sq_of_good` · line 466 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.sum_three_sq_of_good (n : ℤ) (hn : 0 ≤ n) (h4 : n % 4 ≠ 0) (h8 : n % 8 ≠ 7) :
  ∃ x y z, x ^ 2 + y ^ 2 + z ^ 2 = n
```

- `FourSquares13.reduce_root` · line 495 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.reduce_root {D n : ℕ} (hd : 0 < D) (hn : 0 < n) (h : FourSquares13.Root D n) :
  ∃ A B C x y,
    0 < A ∧
      -A ≤ 2 * B ∧
        2 * B ≤ A ∧ A ≤ C ∧ A * C - B ^ 2 = ↑D ∧ 3 * A ^ 2 ≤ 4 * ↑D ∧ ↑n = A * x ^ 2 + 2 * B * x * y + C * y ^ 2
```

- `FourSquares13.small_forms` · line 507 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.small_forms {A B C D : ℤ} (hd : D = 6 ∨ D = 14 ∨ D = 22) (ha : 0 < A) (hb : -A ≤ 2 * B) (hb' : 2 * B ≤ A)
  (hc : A ≤ C) (he : A * C - B ^ 2 = D) (hl : 3 * A ^ 2 ≤ 4 * D) :
  A = 1 ∧ B = 0 ∧ C = D ∨ A = 2 ∧ B = 0 ∧ 2 * C = D ∨ D = 14 ∧ A = 3 ∧ (B = 1 ∨ B = -1) ∧ C = 5
```

- `FourSquares13.square_eight` · line 517 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.square_eight (x : ℤ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4
```

- `FourSquares13.diagonal_norm` · line 523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.diagonal_norm {D n : ℕ} (hd : D = 6 ∨ D = 22) (hn : n % 8 = 7) (h : FourSquares13.Root D n) :
  ∃ x y, ↑n = x ^ 2 + ↑D * y ^ 2
```

- `FourSquares13.form14` · line 539 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.form14 {n : ℕ} (hn : n % 8 = 3 ∨ n % 8 = 5) (h : FourSquares13.Root 14 n) :
  ∃ x y, ↑n = 3 * x ^ 2 + 2 * x * y + 5 * y ^ 2
```

- `FourSquares13.mixed_norm` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.mixed_norm {a b : ℕ} (ha : a % 8 = 3) (hb : b % 8 = 5) (h : FourSquares13.Root 14 (a * b)) :
  ∃ x y, ↑(a * b) = x ^ 2 + 14 * y ^ 2
```

- `FourSquares13.square_factor_of_product_neg_one` · line 573 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.square_factor_of_product_neg_one.{u_1} {K : Type u_1} [Field K] [Fintype K] [DecidableEq K]
  (hn : ¬IsSquare (-1)) {x y : K} (h : x * y = -1) : IsSquare x ∨ IsSquare y
```

- `FourSquares13.square_or_neg_square` · line 582 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.square_or_neg_square.{u_1} {K : Type u_1} [Field K] [Fintype K] [DecidableEq K] (hn : ¬IsSquare (-1))
  (x : K) : IsSquare x ∨ IsSquare (-x)
```

- `FourSquares13.square_parameter` · line 589 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.square_parameter.{u_1} {K : Type u_1} [Field K] [Fintype K] [DecidableEq K] (hn : ¬IsSquare (-1))
  (h2 : 2 ≠ 0) (c : K) (hc : c ≠ 0) : ∃ a, (IsSquare 2 → a ≠ 0) ∧ ¬IsSquare (1 + (c * (a ^ 2 - 1)) ^ 2)
```

- `FourSquares13.prime_direction` · line 641 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.prime_direction {p : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
  ∃ u s r, r ≠ 0 ∧ u + 4 * s ≠ 0 ∧ r ^ 2 + FourSquares13.dir u s = 0
```

- `FourSquares13.nat_prime_direction` · line 682 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.nat_prime_direction {p : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
  ∃ u s r, ¬p ∣ r ∧ p ∣ r ^ 2 + FourSquares13.dir u s * (u + 4 * s) ^ 2
```

- `FourSquares13.lift_root` · line 694 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.lift_root {p D r : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) (hr : ¬p ∣ r) (h : p ∣ r ^ 2 + D) (e : ℕ) :
  ∃ t, ¬p ∣ t ∧ p ^ (e + 1) ∣ t ^ 2 + D
```

- `FourSquares13.difference_squares` · line 717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.difference_squares {m r D : ℕ} (h2 : Nat.Coprime 2 m) (hr : r.Coprime m) (hd : m ∣ r ^ 2 + D) (n : ℕ) :
  ∃ v w, w ^ 2 + D * v ^ 2 ≡ n [MOD m]
```

- `FourSquares13.odd_local` · line 733 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.odd_local {p : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) (n e : ℕ) :
  ∃ u s v w, w ^ 2 + FourSquares13.dir u s * (u + 4 * s) ^ 2 * v ^ 2 ≡ n [MOD p ^ e]
```

- `FourSquares13.lift_two` · line 742 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.lift_two {n : ℕ} (hn : n % 8 = 7) (e : ℕ) : ∃ b q, (2 * b + 1) ^ 2 + 550 = n + 2 ^ (e + 3) * q
```

- `FourSquares13.value_congr` · line 756 · verified · axioms `propext`

```lean
FourSquares13.value_congr {m u s v w a b c d : ℕ} (hu : u ≡ a [MOD m]) (hs : s ≡ b [MOD m]) (hv : v ≡ c [MOD m])
  (hw : w ≡ d [MOD m]) : FourSquares13.value u s v w ≡ FourSquares13.value a b c d [MOD m]
```

- `FourSquares13.local_value` · line 763 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.local_value {n : ℕ} (hn : n % 8 = 7) (m : ℕ) (hm : m ≠ 0) :
  ∃ u s v w, FourSquares13.value u s v w ≡ n [MOD m]
```

- `FourSquares13.dir_square` · line 789 · verified · axioms `propext`

```lean
FourSquares13.dir_square (u s v : ℕ) :
  have x := 2 * u ^ 2 * v;
  have y := s * (u + 2 * s) * v;
  IsSquare ((x + 3 * y + 13 * y) * x * y * y)
```

- `FourSquares13.integral_ratio_congruence` · line 795 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.integral_ratio_congruence {n : ℕ} (hn : n % 8 = 7) (m : ℕ) (hm : m ≠ 0) :
  ∃ x y w,
    0 < x ∧ 0 < y ∧ 0 < w ∧ n ≡ x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 [MOD m] ∧ ∃ a, x * y * y = (x + 3 * y + 13 * y) * a ^ 2
```

- `FourSquares13.simultaneous_congruence` · line 817 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.simultaneous_congruence {n : ℕ} (hn : n % 8 = 7) (m : ℕ) (hm : m ≠ 0) :
  ∃ x y w,
    0 < x ∧ 0 < y ∧ 0 < w ∧ n ≡ x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 [MOD m] ∧ IsSquare ((x + 3 * y + 13 * y) * x * y * y)
```

- `FourSquares13.sq_mod_eight` · line 824 · verified · axioms `propext`

```lean
FourSquares13.sq_mod_eight (x : ℕ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4
```

- `FourSquares13.not_three` · line 830 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquares13.not_three {n : ℕ} (hn : n % 8 = 7) (a b c : ℕ) : n ≠ a ^ 2 + b ^ 2 + c ^ 2
```

- `FourSquares13.forced_factor` · line 842 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.forced_factor {K n : ℕ} (hn : n % 8 = 7) (hk : K.factorial ∣ n + 1) : FourSquares13.NeedsLarge K n
```

- `FourSquares13.progression` · line 862 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.progression {K n : ℕ} (h : 8 * K.factorial ∣ n + 1) : n % 8 = 7 ∧ FourSquares13.NeedsLarge K n
```

- `FourSquares13.prime_obstruction` · line 868 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.prime_obstruction (K N : ℕ) : ∃ p > N, Nat.Prime p ∧ p % 8 = 7 ∧ FourSquares13.NeedsLarge K p
```

- `FourSquares13.exact_large_factor_examples` · line 883 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.exact_large_factor_examples (K N : ℕ) :
  ∃ n > N, n % 8 = 7 ∧ FourSquares13.NeedsLarge K n ∧ FourSquares13.Good n
```

- `FourSquares13.split_square` · line 900 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.split_square {L H : ℕ} (hL : 0 < L) (hs : IsSquare (L * H)) :
  ∃ g b a, 0 < g ∧ b.Coprime a ∧ L = g * b ^ 2 ∧ H = g * a ^ 2
```

- `FourSquares13.sharp_linear_bound` · line 918 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.sharp_linear_bound {x y z w : ℕ} (hzy : z ≤ y) :
  (x + 3 * y + 13 * z) ^ 2 ≤ 129 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2)
```

- `FourSquares13.divisor_criterion` · line 935 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.divisor_criterion {n : ℕ} (hn : n % 8 = 7) : FourSquares13.Good n ↔ FourSquares13.DivisorCover n
```

- `FourSquares13.Good.scale` · line 969 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.Good.scale {n : ℕ} (h : FourSquares13.Good n) {k : ℕ} (hk : 0 < k) : FourSquares13.Good (k ^ 2 * n)
```

- `FourSquares13.good_of_three` · line 975 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquares13.good_of_three {n : ℕ} (hn : 0 < n) {a b c : ℕ} (h : n = a ^ 2 + b ^ 2 + c ^ 2) : FourSquares13.Good n
```

- `FourSquares13.not_equal_39` · line 984 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.not_equal_39 : ¬∃ x y w, 39 = x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 ∧ IsSquare ((x + 3 * y + 13 * y) * x * y * y)
```

- `FourSquares13.good39` · line 993 · verified · axioms `propext`

```lean
FourSquares13.good39 : FourSquares13.Good 39
```

- `FourSquares13.strict_local_gap` · line 995 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.strict_local_gap :
  (∀ (m : ℕ),
      m ≠ 0 →
        ∃ x y w,
          0 < x ∧
            0 < y ∧
              0 < w ∧ 39 ≡ x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 [MOD m] ∧ ∃ a, x * y * y = (x + 3 * y + 13 * y) * a ^ 2) ∧
    (¬∃ x y w, 39 = x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 ∧ IsSquare ((x + 3 * y + 13 * y) * x * y * y)) ∧ FourSquares13.Good 39
```

- `FourSquares13.nonexceptional` · line 1003 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.nonexceptional {m : ℕ} (hm : 0 < m) (hs : Squarefree m) (h7 : m % 8 ≠ 7) : FourSquares13.Good m
```

- `FourSquares13.squarefree_reduction` · line 1012 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.squarefree_reduction :
  (∀ (n : ℕ), 0 < n → FourSquares13.Good n) ↔ ∀ (m : ℕ), Squarefree m → m % 8 = 7 → FourSquares13.DivisorCover m
```

- `FourSquares13.small_norm_good` · line 1034 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquares13.small_norm_good {D n : ℕ} (hn : n % 8 = 7) (hd : D = 6 ∨ D = 14 ∨ D = 22)
  (h : ∃ x y, ↑n = x ^ 2 + ↑D * y ^ 2) : FourSquares13.Good n
```

- `FourSquares13.easy_good` · line 1056 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.easy_good {n : ℕ} (hn : n % 8 = 7) (h : FourSquares13.EasyNorm n) : FourSquares13.Good n
```

- `FourSquares13.reduction` · line 1062 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.reduction :
  (∀ (n : ℕ), 0 < n → FourSquares13.Good n) ↔
    ∀ (m : ℕ), Squarefree m → m % 8 = 7 → ¬FourSquares13.EasyNorm m → FourSquares13.DivisorCover m
```

### [`G.lean`](lean/G.lean)

**verified.**

- `FourSquares13.descent_gap` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.descent_gap :
  IsSquare ((9 + 3 * 7 + 13 * 7) * 9 * 7 * 7) ∧
    2 ^ 2 * 255 = 29 ^ 2 + 179 ∧
      3 ^ 2 * 255 = 46 ^ 2 + 179 ∧ (¬∃ w v, 255 = w ^ 2 + 179 * v ^ 2) ∧ FourSquares13.Good 255
```

### [`Gap.lean`](lean/unverified/Gap.lean)

**unverified — fails.**

First error

> unexpected identifier; expected command

- `descent_gap` · line 3 · unverified · axioms unavailable

```lean
lemma descent_gap :
    IsSquare ((9+3*7+13*7)*9*7*7 : ℕ) ∧
    2^2*255 = (29^2+179 : ℕ) ∧ 3^2*255 = (46^2+179 : ℕ) ∧
    (¬∃ w v : ℕ, 255 = w^2 + 179*v^2) ∧ Good 255
```

### [`H1.lean`](lean/H1.lean)

**verified.**

- `ThreeSquares.BRed.comp` · line 21 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquares.BRed.comp {A B C A1 B1 C1 : ℤ} (p q r s : ℤ) (hd : p * s - q * r = 1) (hA : A1 = ThreeSquares.bA A B C p r)
  (hB : B1 = ThreeSquares.bB A B C p q r s) (hC : C1 = ThreeSquares.bA A B C q s) (h : ThreeSquares.BRed A1 B1 C1) :
  ThreeSquares.BRed A B C
```

- `ThreeSquares.round_exists` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.round_exists (a b : ℤ) (ha : 0 < a) : ∃ k, -a ≤ 2 * (b - k * a) ∧ 2 * (b - k * a) ≤ a
```

- `ThreeSquares.bred` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.bred (n : ℕ) (A B C : ℤ) : A ≤ ↑n → 0 < A → 0 < A * C - B ^ 2 → ThreeSquares.BRed A B C
```

- `ThreeSquares.bred_bound` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.bred_bound (A B C : ℤ) (hA : 0 < A) (hD : 0 < A * C - B ^ 2) :
  ∃ p q r s,
    p * s - q * r = 1 ∧
      0 < ThreeSquares.bA A B C p r ∧
        -ThreeSquares.bA A B C p r ≤ 2 * ThreeSquares.bB A B C p q r s ∧
          2 * ThreeSquares.bB A B C p q r s ≤ ThreeSquares.bA A B C p r ∧
            ThreeSquares.bA A B C p r ≤ ThreeSquares.bA A B C q s ∧
              ThreeSquares.bA A B C p r * ThreeSquares.bA A B C q s - ThreeSquares.bB A B C p q r s ^ 2 = A * C - B ^ 2
```

- `ThreeSquares.aux_bound` · line 100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.aux_bound (A B C D : ℤ) (hpos : 0 < A) (hl : -A ≤ 2 * B) (hu : 2 * B ≤ A) (hle : A ≤ C)
  (hdet : A * C - B ^ 2 = D) : 3 * A ^ 2 ≤ 4 * D
```

- `ThreeSquares.aux_lt` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.aux_lt (a c22 c12 A : ℤ) (hge : 2 ≤ a) (hminor : c22 * a - c12 ^ 2 = A) (hpos : 0 < A)
  (hbound : 3 * A ^ 2 ≤ 4 * a) (hk1 : -a ≤ 2 * c12) (hk2 : 2 * c12 ≤ a) : c22 < a
```

- `ThreeSquares.IsSum3.of_subst` · line 134 · verified · axioms `propext`

```lean
ThreeSquares.IsSum3.of_subst {f g : ℤ → ℤ → ℤ → ℤ} (m11 m12 m13 m21 m22 m23 m31 m32 m33 : ℤ)
  (hfg :
    ∀ (x y z : ℤ),
      f x y z = g (m11 * x + m12 * y + m13 * z) (m21 * x + m22 * y + m23 * z) (m31 * x + m32 * y + m33 * z))
  (h : ThreeSquares.IsSum3 g) : ThreeSquares.IsSum3 f
```

- `ThreeSquares.tern_one` · line 148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.tern_one (a12 a13 a22 a23 a33 : ℤ) (h2 : 0 < a22 - a12 ^ 2)
  (h3 : a22 * a33 + 2 * a12 * a13 * a23 - a23 ^ 2 - a22 * a13 ^ 2 - a33 * a12 ^ 2 = 1) :
  ThreeSquares.IsSum3 (ThreeSquares.tform 1 a12 a13 a22 a23 a33)
```

- `ThreeSquares.tern` · line 183 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.tern (n : ℕ) (a11 a12 a13 a22 a23 a33 : ℤ) :
  a11 ≤ ↑n →
    0 < a11 →
      0 < a11 * a22 - a12 ^ 2 →
        a11 * a22 * a33 + 2 * a12 * a13 * a23 - a11 * a23 ^ 2 - a22 * a13 ^ 2 - a33 * a12 ^ 2 = 1 →
          ThreeSquares.IsSum3 (ThreeSquares.tform a11 a12 a13 a22 a23 a33)
```

- `ThreeSquares.forms_main` · line 257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.forms_main (a11 a12 a13 a22 a23 a33 : ℤ) (h1 : 0 < a11) (h2 : 0 < a11 * a22 - a12 ^ 2)
  (h3 : a11 * a22 * a33 + 2 * a12 * a13 * a23 - a11 * a23 ^ 2 - a22 * a13 ^ 2 - a33 * a12 ^ 2 = 1) :
  ∃ u11 u12 u13 u21 u22 u23 u31 u32 u33,
    ∀ (x y z : ℤ),
      a11 * x ^ 2 + a22 * y ^ 2 + a33 * z ^ 2 + 2 * a12 * x * y + 2 * a13 * x * z + 2 * a23 * y * z =
        (u11 * x + u12 * y + u13 * z) ^ 2 + (u21 * x + u22 * y + u23 * z) ^ 2 + (u31 * x + u32 * y + u33 * z) ^ 2
```

- `ThreeSquares.exists_sq_of_jacobi` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.exists_sq_of_jacobi (p d : ℕ) (hp : Nat.Prime p) (h : jacobiSym (-↑d) p = 1) : ∃ b, ↑p ∣ b ^ 2 + ↑d
```

- `ThreeSquares.jacobi_neg` · line 287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.jacobi_neg (p d : ℕ) : jacobiSym (-↑d) p = jacobiSym (-1) p * jacobiSym (↑d) p
```

- `ThreeSquares.jacobi_case_one` · line 292 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.jacobi_case_one (p d : ℕ) (hp4 : p % 4 = 1) (hd4 : d % 4 = 1) (hdvd : d ∣ p + 1) : jacobiSym (-↑d) p = 1
```

- `ThreeSquares.jacobi_p_d` · line 312 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.jacobi_p_d (p d : ℕ) (hd8 : d % 8 = 1 ∨ d % 8 = 3) (hdvd : d ∣ 2 * p + 1) : jacobiSym (↑p) d = 1
```

- `ThreeSquares.jacobi_case_two` · line 333 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.jacobi_case_two (p d : ℕ) (hres : p % 4 = 1 ∧ (d % 8 = 1 ∨ d % 8 = 3) ∨ p % 4 = 3 ∧ d % 8 = 3)
  (hdvd : d ∣ 2 * p + 1) : jacobiSym (-↑d) p = 1
```

- `ThreeSquares.exists_prime_in_progression` · line 349 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.exists_prime_in_progression (N r : ℕ) (hN : 0 < N) (hr : r.Coprime (4 * N)) (hlt : r < 4 * N) :
  ∃ p j, Nat.Prime p ∧ p = 4 * N * j + r
```

- `ThreeSquares.coprime_four_mul` · line 363 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.coprime_four_mul (N r a b : ℕ) (hodd : r % 2 = 1) (h : a * r + 1 = b * N) : r.Coprime (4 * N)
```

- `ThreeSquares.lift_two` · line 376 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.lift_two (p d : ℕ) (hp2 : p % 2 = 1) (hd : d % 2 = 1) (b0 : ℤ) (h : ↑p ∣ b0 ^ 2 + ↑d) :
  ∃ b, 2 * ↑p ∣ b ^ 2 + ↑d
```

- `ThreeSquares.arith_odd` · line 396 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.arith_odd (N r c : ℕ) (hN : 2 ≤ N) (hrel : 2 * r + 1 = c * N) (hc : c % 2 = 1)
  (hres : r % 4 = 1 ∧ (c % 8 = 1 ∨ c % 8 = 3) ∨ r % 4 = 3 ∧ c % 8 = 3) (hlt : r < 4 * N) :
  ∃ d b, 0 < d ∧ 0 < d * ↑N - 1 ∧ d * ↑N - 1 ∣ b ^ 2 + d
```

- `ThreeSquares.arith_even` · line 425 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.arith_even (N : ℕ) (hN : N % 4 = 2) : ∃ d b, 0 < d ∧ 0 < d * ↑N - 1 ∧ d * ↑N - 1 ∣ b ^ 2 + d
```

- `ThreeSquares.arith_main` · line 451 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.arith_main (n : ℤ) (hn : 2 ≤ n) (h4 : n % 4 ≠ 0) (h8 : n % 8 ≠ 7) :
  ∃ d b, 0 < d ∧ 0 < d * n - 1 ∧ d * n - 1 ∣ b ^ 2 + d
```

- `ThreeSquares.sum_three_sq_of_good` · line 466 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.sum_three_sq_of_good (n : ℤ) (hn : 0 ≤ n) (h4 : n % 4 ≠ 0) (h8 : n % 8 ≠ 7) :
  ∃ x y z, x ^ 2 + y ^ 2 + z ^ 2 = n
```

### [`Head.lean`](lean/Head.lean)

**verified.**

- `ThreeSquares.BRed.comp` · line 21 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquares.BRed.comp {A B C A1 B1 C1 : ℤ} (p q r s : ℤ) (hd : p * s - q * r = 1) (hA : A1 = bA A B C p r)
  (hB : B1 = bB A B C p q r s) (hC : C1 = bA A B C q s) (h : BRed A1 B1 C1) : BRed A B C
```

- `ThreeSquares.round_exists` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.round_exists (a b : ℤ) (ha : 0 < a) : ∃ k, -a ≤ 2 * (b - k * a) ∧ 2 * (b - k * a) ≤ a
```

- `ThreeSquares.bred` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.bred (n : ℕ) (A B C : ℤ) : A ≤ ↑n → 0 < A → 0 < A * C - B ^ 2 → BRed A B C
```

- `ThreeSquares.bred_bound` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.bred_bound (A B C : ℤ) (hA : 0 < A) (hD : 0 < A * C - B ^ 2) :
  ∃ p q r s,
    p * s - q * r = 1 ∧
      0 < bA A B C p r ∧
        -bA A B C p r ≤ 2 * bB A B C p q r s ∧
          2 * bB A B C p q r s ≤ bA A B C p r ∧
            bA A B C p r ≤ bA A B C q s ∧ bA A B C p r * bA A B C q s - bB A B C p q r s ^ 2 = A * C - B ^ 2
```

- `ThreeSquares.aux_bound` · line 100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.aux_bound (A B C D : ℤ) (hpos : 0 < A) (hl : -A ≤ 2 * B) (hu : 2 * B ≤ A) (hle : A ≤ C)
  (hdet : A * C - B ^ 2 = D) : 3 * A ^ 2 ≤ 4 * D
```

### [`Initial.lean`](lean/Initial.lean)

**verified.**

- `FourSquares13.square_factor_of_product_neg_one` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.square_factor_of_product_neg_one.{u_1} {K : Type u_1} [Field K] [Fintype K] [DecidableEq K]
  (hn : ¬IsSquare (-1)) {x y : K} (h : x * y = -1) : IsSquare x ∨ IsSquare y
```

- `FourSquares13.square_or_neg_square` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.square_or_neg_square.{u_1} {K : Type u_1} [Field K] [Fintype K] [DecidableEq K] (hn : ¬IsSquare (-1))
  (x : K) : IsSquare x ∨ IsSquare (-x)
```

- `FourSquares13.square_parameter` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.square_parameter.{u_1} {K : Type u_1} [Field K] [Fintype K] [DecidableEq K] (hn : ¬IsSquare (-1))
  (h2 : 2 ≠ 0) (c : K) (hc : c ≠ 0) : ∃ a, ¬IsSquare (1 + (c * (a ^ 2 - 1)) ^ 2)
```

- `FourSquares13.prime_direction` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.prime_direction {p : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) : ∃ u s r, r ≠ 0 ∧ r ^ 2 + dir u s = 0
```

- `FourSquares13.nat_prime_direction` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.nat_prime_direction {p : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
  ∃ u s r, ¬p ∣ r ∧ p ∣ r ^ 2 + dir u s
```

- `FourSquares13.lift_root` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.lift_root {p D r : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) (hr : ¬p ∣ r) (h : p ∣ r ^ 2 + D) (e : ℕ) :
  ∃ t, ¬p ∣ t ∧ p ^ (e + 1) ∣ t ^ 2 + D
```

- `FourSquares13.difference_squares` · line 129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.difference_squares {m r D : ℕ} (h2 : Nat.Coprime 2 m) (hr : r.Coprime m) (hd : m ∣ r ^ 2 + D) (n : ℕ) :
  ∃ v w, w ^ 2 + D * v ^ 2 ≡ n [MOD m]
```

- `FourSquares13.odd_local` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.odd_local {p : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) (n e : ℕ) :
  ∃ u s v w, w ^ 2 + dir u s * v ^ 2 ≡ n [MOD p ^ e]
```

- `FourSquares13.lift_two` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.lift_two {n : ℕ} (hn : n % 8 = 7) (e : ℕ) : ∃ b q, (2 * b + 1) ^ 2 + 22 = n + 2 ^ (e + 3) * q
```

- `FourSquares13.value_congr` · line 168 · verified · axioms `propext`

```lean
FourSquares13.value_congr {m u s v w a b c d : ℕ} (hu : u ≡ a [MOD m]) (hs : s ≡ b [MOD m]) (hv : v ≡ c [MOD m])
  (hw : w ≡ d [MOD m]) : value u s v w ≡ value a b c d [MOD m]
```

- `FourSquares13.local_value` · line 175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.local_value {n : ℕ} (hn : n % 8 = 7) (m : ℕ) (hm : m ≠ 0) : ∃ u s v w, value u s v w ≡ n [MOD m]
```

- `FourSquares13.dir_square` · line 201 · verified · axioms `propext`

```lean
FourSquares13.dir_square (u s v : ℕ) :
  have x := 2 * u ^ 2 * v;
  have y := s * (u + 2 * s) * v;
  IsSquare ((x + 3 * y + 13 * y) * x * y * y)
```

- `FourSquares13.simultaneous_congruence` · line 207 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.simultaneous_congruence {n : ℕ} (hn : n % 8 = 7) (m : ℕ) (hm : m ≠ 0) :
  ∃ x y w,
    0 < x ∧ 0 < y ∧ 0 < w ∧ n ≡ x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 [MOD m] ∧ IsSquare ((x + 3 * y + 13 * y) * x * y * y)
```

- `FourSquares13.sq_mod_eight` · line 223 · verified · axioms `propext`

```lean
FourSquares13.sq_mod_eight (x : ℕ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4
```

- `FourSquares13.not_three` · line 229 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquares13.not_three {n : ℕ} (hn : n % 8 = 7) (a b c : ℕ) : n ≠ a ^ 2 + b ^ 2 + c ^ 2
```

- `FourSquares13.forced_factor` · line 241 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.forced_factor {K n : ℕ} (hn : n % 8 = 7) (hk : K.factorial ∣ n + 1) : NeedsLarge K n
```

- `FourSquares13.progression` · line 261 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.progression {K n : ℕ} (h : 8 * K.factorial ∣ n + 1) : n % 8 = 7 ∧ NeedsLarge K n
```

- `FourSquares13.prime_obstruction` · line 267 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.prime_obstruction (K N : ℕ) : ∃ p > N, Nat.Prime p ∧ p % 8 = 7 ∧ NeedsLarge K p
```

- `FourSquares13.exact_large_factor_examples` · line 282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.exact_large_factor_examples (K N : ℕ) : ∃ n > N, n % 8 = 7 ∧ NeedsLarge K n ∧ Good n
```

- `FourSquares13.split_square` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.split_square {L H : ℕ} (hL : 0 < L) (hs : IsSquare (L * H)) :
  ∃ g b a, 0 < g ∧ b.Coprime a ∧ L = g * b ^ 2 ∧ H = g * a ^ 2
```

- `FourSquares13.sharp_linear_bound` · line 317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.sharp_linear_bound {x y z w : ℕ} (hzy : z ≤ y) :
  (x + 3 * y + 13 * z) ^ 2 ≤ 129 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2)
```

- `FourSquares13.divisor_criterion` · line 334 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.divisor_criterion {n : ℕ} (hn : n % 8 = 7) : Good n ↔ DivisorCover n
```

### [`LL.lean`](lean/LL.lean)

**verified.**

- `FourSquares13.simple_root` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.simple_root {a b c d e f g h : ℕ} (ha : 0 < a)
  (hs : ∀ (t : ℕ), IsSquare ((a * t + b) * ((c * t + d) * (e * t + f) * (g * t + h)))) :
  a * d = c * b ∨ a * f = e * b ∨ a * h = g * b
```

- `FourSquares13.affine_pair` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.affine_pair {a b c d e f i j k : ℕ} (ha : 0 < a) (hc : 0 < c) (he : 0 < e) (hi : 0 < i) (hj : 0 < j)
  (hs :
    ∀ (t : ℕ),
      IsSquare ((a * t + b) * (c * t + d) * (e * t + f) * ((i * a + j * c + k * e) * t + (i * b + j * d + k * f)))) :
  a * d = c * b
```

- `FourSquares13.affine_rigidity` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.affine_rigidity {a b c d e f : ℕ} (ha : 0 < a) (hc : 0 < c) (he : 0 < e)
  (hs :
    ∀ (t : ℕ), IsSquare ((a * t + b + 3 * (c * t + d) + 13 * (e * t + f)) * (a * t + b) * (c * t + d) * (e * t + f))) :
  a * d = c * b ∧ a * f = e * b
```

- `FourSquares13.normalize_ray` · line 87 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.normalize_ray {a c e x y z : ℕ} (ha : 0 < a) (h1 : a * y = c * x) (h2 : a * z = e * x) :
  ∃ D v, D ≤ a ^ 2 + c ^ 2 + e ^ 2 ∧ x ^ 2 + y ^ 2 + z ^ 2 = D * v ^ 2
```

- `FourSquares13.square_factor_of_product_neg_one` · line 119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.square_factor_of_product_neg_one.{u_1} {K : Type u_1} [Field K] [Fintype K] [DecidableEq K]
  (hn : ¬IsSquare (-1)) {x y : K} (h : x * y = -1) : IsSquare x ∨ IsSquare y
```

- `FourSquares13.square_or_neg_square` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.square_or_neg_square.{u_1} {K : Type u_1} [Field K] [Fintype K] [DecidableEq K] (hn : ¬IsSquare (-1))
  (x : K) : IsSquare x ∨ IsSquare (-x)
```

- `FourSquares13.square_parameter` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.square_parameter.{u_1} {K : Type u_1} [Field K] [Fintype K] [DecidableEq K] (hn : ¬IsSquare (-1))
  (h2 : 2 ≠ 0) (c : K) (hc : c ≠ 0) : ∃ a, (IsSquare 2 → a ≠ 0) ∧ ¬IsSquare (1 + (c * (a ^ 2 - 1)) ^ 2)
```

- `FourSquares13.prime_direction` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.prime_direction {p : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
  ∃ u s r, r ≠ 0 ∧ u + 4 * s ≠ 0 ∧ r ^ 2 + FourSquares13.dir u s = 0
```

- `FourSquares13.nat_prime_direction` · line 228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.nat_prime_direction {p : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
  ∃ u s r, ¬p ∣ r ∧ p ∣ r ^ 2 + FourSquares13.dir u s * (u + 4 * s) ^ 2
```

- `FourSquares13.lift_root` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.lift_root {p D r : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) (hr : ¬p ∣ r) (h : p ∣ r ^ 2 + D) (e : ℕ) :
  ∃ t, ¬p ∣ t ∧ p ^ (e + 1) ∣ t ^ 2 + D
```

- `FourSquares13.difference_squares` · line 263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.difference_squares {m r D : ℕ} (h2 : Nat.Coprime 2 m) (hr : r.Coprime m) (hd : m ∣ r ^ 2 + D) (n : ℕ) :
  ∃ v w, w ^ 2 + D * v ^ 2 ≡ n [MOD m]
```

- `FourSquares13.odd_local` · line 279 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.odd_local {p : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) (n e : ℕ) :
  ∃ u s v w, w ^ 2 + FourSquares13.dir u s * (u + 4 * s) ^ 2 * v ^ 2 ≡ n [MOD p ^ e]
```

- `FourSquares13.lift_two` · line 288 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.lift_two {n : ℕ} (hn : n % 8 = 7) (e : ℕ) : ∃ b q, (2 * b + 1) ^ 2 + 550 = n + 2 ^ (e + 3) * q
```

- `FourSquares13.value_congr` · line 302 · verified · axioms `propext`

```lean
FourSquares13.value_congr {m u s v w a b c d : ℕ} (hu : u ≡ a [MOD m]) (hs : s ≡ b [MOD m]) (hv : v ≡ c [MOD m])
  (hw : w ≡ d [MOD m]) : FourSquares13.value u s v w ≡ FourSquares13.value a b c d [MOD m]
```

- `FourSquares13.local_value` · line 309 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.local_value {n : ℕ} (hn : n % 8 = 7) (m : ℕ) (hm : m ≠ 0) :
  ∃ u s v w, FourSquares13.value u s v w ≡ n [MOD m]
```

- `FourSquares13.dir_square` · line 335 · verified · axioms `propext`

```lean
FourSquares13.dir_square (u s v : ℕ) :
  have x := 2 * u ^ 2 * v;
  have y := s * (u + 2 * s) * v;
  IsSquare ((x + 3 * y + 13 * y) * x * y * y)
```

- `FourSquares13.integral_ratio_congruence` · line 341 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.integral_ratio_congruence {n : ℕ} (hn : n % 8 = 7) (m : ℕ) (hm : m ≠ 0) :
  ∃ x y w,
    0 < x ∧ 0 < y ∧ 0 < w ∧ n ≡ x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 [MOD m] ∧ ∃ a, x * y * y = (x + 3 * y + 13 * y) * a ^ 2
```

- `FourSquares13.simultaneous_congruence` · line 363 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.simultaneous_congruence {n : ℕ} (hn : n % 8 = 7) (m : ℕ) (hm : m ≠ 0) :
  ∃ x y w,
    0 < x ∧ 0 < y ∧ 0 < w ∧ n ≡ x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 [MOD m] ∧ IsSquare ((x + 3 * y + 13 * y) * x * y * y)
```

- `FourSquares13.sq_mod_eight` · line 370 · verified · axioms `propext`

```lean
FourSquares13.sq_mod_eight (x : ℕ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4
```

- `FourSquares13.not_three` · line 376 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquares13.not_three {n : ℕ} (hn : n % 8 = 7) (a b c : ℕ) : n ≠ a ^ 2 + b ^ 2 + c ^ 2
```

- `FourSquares13.forced_factor` · line 388 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.forced_factor {K n : ℕ} (hn : n % 8 = 7) (hk : K.factorial ∣ n + 1) : FourSquares13.NeedsLarge K n
```

- `FourSquares13.progression` · line 408 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.progression {K n : ℕ} (h : 8 * K.factorial ∣ n + 1) : n % 8 = 7 ∧ FourSquares13.NeedsLarge K n
```

- `FourSquares13.prime_obstruction` · line 414 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.prime_obstruction (K N : ℕ) : ∃ p > N, Nat.Prime p ∧ p % 8 = 7 ∧ FourSquares13.NeedsLarge K p
```

- `FourSquares13.exact_large_factor_examples` · line 429 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.exact_large_factor_examples (K N : ℕ) :
  ∃ n > N, n % 8 = 7 ∧ FourSquares13.NeedsLarge K n ∧ FourSquares13.Good n
```

- `FourSquares13.split_square` · line 446 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.split_square {L H : ℕ} (hL : 0 < L) (hs : IsSquare (L * H)) :
  ∃ g b a, 0 < g ∧ b.Coprime a ∧ L = g * b ^ 2 ∧ H = g * a ^ 2
```

- `FourSquares13.sharp_linear_bound` · line 464 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.sharp_linear_bound {x y z w : ℕ} (hzy : z ≤ y) :
  (x + 3 * y + 13 * z) ^ 2 ≤ 129 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2)
```

- `FourSquares13.divisor_criterion` · line 481 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.divisor_criterion {n : ℕ} (hn : n % 8 = 7) : FourSquares13.Good n ↔ FourSquares13.DivisorCover n
```

- `FourSquares13.Good.scale` · line 515 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.Good.scale {n : ℕ} (h : FourSquares13.Good n) {k : ℕ} (hk : 0 < k) : FourSquares13.Good (k ^ 2 * n)
```

- `FourSquares13.good_of_three` · line 521 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquares13.good_of_three {n : ℕ} (hn : 0 < n) {a b c : ℕ} (h : n = a ^ 2 + b ^ 2 + c ^ 2) : FourSquares13.Good n
```

- `FourSquares13.not_equal_39` · line 530 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.not_equal_39 : ¬∃ x y w, 39 = x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 ∧ IsSquare ((x + 3 * y + 13 * y) * x * y * y)
```

- `FourSquares13.good39` · line 539 · verified · axioms `propext`

```lean
FourSquares13.good39 : FourSquares13.Good 39
```

- `FourSquares13.strict_local_gap` · line 541 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.strict_local_gap :
  (∀ (m : ℕ),
      m ≠ 0 →
        ∃ x y w,
          0 < x ∧
            0 < y ∧
              0 < w ∧ 39 ≡ x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 [MOD m] ∧ ∃ a, x * y * y = (x + 3 * y + 13 * y) * a ^ 2) ∧
    (¬∃ x y w, 39 = x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 ∧ IsSquare ((x + 3 * y + 13 * y) * x * y * y)) ∧ FourSquares13.Good 39
```

- `FourSquares13.no_bounded_lines` · line 552 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.no_bounded_lines (K N : ℕ) :
  ∃ p > N,
    Nat.Prime p ∧
      p % 8 = 7 ∧
        ∀ (a b c d e f : ℕ),
          0 < a →
            0 < c →
              0 < e →
                a ^ 2 + c ^ 2 + e ^ 2 ≤ K →
                  (∀ (t : ℕ),
                      IsSquare
                        ((a * t + b + 3 * (c * t + d) + 13 * (e * t + f)) * (a * t + b) * (c * t + d) * (e * t + f))) →
                    ∀ (t w : ℕ), p ≠ (a * t + b) ^ 2 + (c * t + d) ^ 2 + (e * t + f) ^ 2 + w ^ 2
```

### [`Last.lean`](lean/unverified/Last.lean)

**unverified — fails.**

First error

> Details omitted by the publication scan.

- `dense_residual` · line 4 · unverified · axioms unavailable

```lean
theorem dense_residual {n : ℕ} (hs : Squarefree n) (h7 : n%8=7)
    {m : ℕ} (hm : 0 < m) (N : ℕ) :
    ∃ k > N, 65536 < k ∧ Squarefree k ∧ k%8=7 ∧ k ≡ n [MOD m] ∧
      ¬EasyNorm k ∧ DivisorCover k
```

- `residual_iff_sun` · line 23 · unverified · axioms unavailable

```lean
theorem residual_iff_sun :
    (∀ m : ℕ, 65536 < m → Squarefree m → m%8 = 7 → ¬EasyNorm m → DivisorCover m) ↔
      Sun413ii
```

### [`Line.lean`](lean/Line.lean)

**verified.**

- `FourSquares13.simple_root` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.simple_root {a b c d e f g h : ℕ} (ha : 0 < a)
  (hs : ∀ (t : ℕ), IsSquare ((a * t + b) * ((c * t + d) * (e * t + f) * (g * t + h)))) :
  a * d = c * b ∨ a * f = e * b ∨ a * h = g * b
```

- `FourSquares13.affine_pair` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.affine_pair {a b c d e f i j k : ℕ} (ha : 0 < a) (hc : 0 < c) (he : 0 < e) (hi : 0 < i) (hj : 0 < j)
  (hs :
    ∀ (t : ℕ),
      IsSquare ((a * t + b) * (c * t + d) * (e * t + f) * ((i * a + j * c + k * e) * t + (i * b + j * d + k * f)))) :
  a * d = c * b
```

- `FourSquares13.affine_rigidity` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.affine_rigidity {a b c d e f : ℕ} (ha : 0 < a) (hc : 0 < c) (he : 0 < e)
  (hs :
    ∀ (t : ℕ), IsSquare ((a * t + b + 3 * (c * t + d) + 13 * (e * t + f)) * (a * t + b) * (c * t + d) * (e * t + f))) :
  a * d = c * b ∧ a * f = e * b
```

- `FourSquares13.normalize_ray` · line 87 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.normalize_ray {a c e x y z : ℕ} (ha : 0 < a) (h1 : a * y = c * x) (h2 : a * z = e * x) :
  ∃ D v, D ≤ a ^ 2 + c ^ 2 + e ^ 2 ∧ x ^ 2 + y ^ 2 + z ^ 2 = D * v ^ 2
```

### [`Obstruct.lean`](lean/unverified/Obstruct.lean)

**unverified — fails.**

First error

> unknown tactic

- `no_bounded_lines` · line 4 · unverified · axioms unavailable

```lean
theorem no_bounded_lines (K N : ℕ) : ∃ p > N, p.Prime ∧ p%8=7 ∧
    ∀ a b c d e f : ℕ, 0 < a → 0 < c → 0 < e → a^2+c^2+e^2 ≤ K →
      (∀ t : ℕ, IsSquare (((a*t+b)+3*(c*t+d)+13*(e*t+f))*(a*t+b)*(c*t+d)*(e*t+f))) →
      ∀ t w : ℕ, p ≠ (a*t+b)^2 + (c*t+d)^2 + (e*t+f)^2 + w^2
```

### [`Reduce.lean`](lean/unverified/Reduce.lean)

**unverified — fails.**

First error

> unexpected identifier; expected command

- `nonexceptional` · line 2 · unverified · axioms unavailable

```lean
lemma nonexceptional {m : ℕ} (hm : 0 < m) (hs : Squarefree m) (h7 : m%8 ≠ 7) :
    Good m
```

- `squarefree_reduction` · line 11 · unverified · axioms unavailable

```lean
theorem squarefree_reduction :
    (∀ n : ℕ, 0 < n → Good n) ↔
      ∀ m : ℕ, Squarefree m → m%8 = 7 → DivisorCover m
```

### [`Sieve.lean`](lean/Sieve.lean)

**verified.**

- `FourSquares13.sparse_primes` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.sparse_primes {C : ℕ} (hc : 0 < C) : ∃ X, 4 ≤ X ∧ 4 * (C * X).primeCounting < X
```

- `FourSquares13.sum_invsq` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.sum_invsq {s : Finset ℕ} {B : ℕ} (hb : 4 ≤ B) (hs : ∀ p ∈ s, 5 ≤ p ∧ p ≤ B) : ∑ p ∈ s, 1 / ↑p ^ 2 ≤ 1 / 4
```

- `FourSquares13.small_image` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.small_image {p D : ℕ} [Fact (Nat.Prime p)] (s : Finset ℕ) (f : ℕ → ZMod p)
  (h : ∀ t ∈ s, f t ^ 2 + ↑D = 0) : #(image f s) ≤ 2
```

- `FourSquares13.same_root` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.same_root {x y p D : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) (hD : ¬p ∣ D) (hx : p ^ 2 ∣ x ^ 2 + D)
  (hy : p ^ 2 ∣ y ^ 2 + D) (h : x ≡ y [MOD p]) : x ≡ y [MOD p ^ 2]
```

- `FourSquares13.bad_bound` · line 91 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.bad_bound {A B D X p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) (ha : ¬p ∣ A) (hd : ¬p ∣ D) :
  #(bad A B D X p) ≤ (X / p ^ 2 + 1) * 2
```

- `FourSquares13.sieve_card` · line 121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.sieve_card {A B D X Y : ℕ} (hY : 4 ≤ Y) (hX : 4 * Y.primeCounting < X) (s : Finset ℕ)
  (hs : ∀ p ∈ s, 5 ≤ p ∧ p ≤ Y ∧ Nat.Prime p ∧ ¬p ∣ A ∧ ¬p ∣ D) : #(s.biUnion (bad A B D X)) < X
```

- `FourSquares13.sieve` · line 150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.sieve {A B D : ℕ} (ha : 0 < A) (hd : 0 < D)
  (hgood : ∀ (t p : ℕ), Nat.Prime p → p ^ 2 ∣ (A * t + B) ^ 2 + D → 5 ≤ p ∧ ¬p ∣ A ∧ ¬p ∣ D) :
  ∃ t, Squarefree ((A * t + B) ^ 2 + D)
```

- `FourSquares13.remove_primes` · line 182 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.remove_primes {M D : ℕ} (hd : 0 < D) :
  ∃ P, 0 < P ∧ M.Coprime P ∧ P ∣ D ∧ ∀ (p : ℕ), Nat.Prime p → ¬p ∣ M → p ∣ D → p ∣ P
```

- `FourSquares13.squarefree_shift` · line 197 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.squarefree_shift {n M D w : ℕ} (hs : Squarefree n) (hm : 0 < M) (hm6 : 6 ∣ M) (hd : 0 < D)
  (h : n ≡ w ^ 2 + D [MOD M ^ 2]) (N : ℕ) : ∃ W, N < W ∧ W ≡ w [MOD M ^ 2] ∧ Squarefree (W ^ 2 + D)
```

### [`Sun.lean`](lean/unverified/Sun.lean)

**unverified — fails.**

First error

> Unknown identifier `ℤ`
> 
> Hint: Perhaps you meant `Int` in place of `ℤ`:
>   [apply] `Int`

- `sun_equivalence` · line 11 · unverified · axioms unavailable

```lean
theorem sun_equivalence : (∀ n : ℕ, 0 < n → Good n) ↔ Sun413ii
```

### [`SunTest.lean`](lean/unverified/SunTest.lean)

**unverified — fails.**

First error

> Tactic `rewrite` failed: Did not find an occurrence of the pattern
>   ↑(Int.natAbs ?n)
> in the target expression
>   (↑x + 3 * ↑y + 13 * ↑z) * ↑x * ↑y * ↑z = |r| ^ 2
> 
> case mpr.refine_2
> h : Sun413ii
> n : ℕ
> hn : 0 < n
> r : ℤ
> x : ℕ
> hx : 0 < ↑x
> y z : ℕ
> hzy : ↑y ≥ ↑z
> hr : ↑x * ↑y * ↑z * (↑x + 3 * ↑y + 13 * ↑z) = r ^ 2
> w : ℕ
> he : ↑n = ↑x ^ 2 + ↑y ^ 2 + ↑z ^ 2 + ↑w ^ 2
> ⊢ (↑x + 3 * ↑y + 13 * ↑z) * ↑x * ↑y * ↑z = |r| ^ 2

- `sun_equivalence` · line 18 · unverified · axioms unavailable

```lean
theorem sun_equivalence : (∀ n : ℕ, 0 < n → Good n) ↔ Sun413ii
```

### [`Trial.lean`](lean/Trial.lean)

**verified.**

- `FourSquares13.row_sound` · line 24 · verified · axioms `propext`

```lean
FourSquares13.row_sound {n a : ℕ} (h : rowOK n a = true) : Good n
```

- `FourSquares13.rows_sound` · line 30 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.rows_sound {i k a : ℕ} (h : rowsOK a i k = true) (j : ℕ) : i ≤ j → j < i + k → Good (8 * j + 7)
```

- `FourSquares13.block0` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block0 (j : ℕ) : 0 ≤ j → j < 0 + 128 → Good (8 * j + 7)
```

### [`Try.lean`](lean/Try.lean)

**verified.**

- `ThreeSquares.BRed.comp` · line 21 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquares.BRed.comp {A B C A1 B1 C1 : ℤ} (p q r s : ℤ) (hd : p * s - q * r = 1) (hA : A1 = bA A B C p r)
  (hB : B1 = bB A B C p q r s) (hC : C1 = bA A B C q s) (h : BRed A1 B1 C1) : BRed A B C
```

- `ThreeSquares.round_exists` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.round_exists (a b : ℤ) (ha : 0 < a) : ∃ k, -a ≤ 2 * (b - k * a) ∧ 2 * (b - k * a) ≤ a
```

- `ThreeSquares.bred` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.bred (n : ℕ) (A B C : ℤ) : A ≤ ↑n → 0 < A → 0 < A * C - B ^ 2 → BRed A B C
```

- `ThreeSquares.bred_bound` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.bred_bound (A B C : ℤ) (hA : 0 < A) (hD : 0 < A * C - B ^ 2) :
  ∃ p q r s,
    p * s - q * r = 1 ∧
      0 < bA A B C p r ∧
        -bA A B C p r ≤ 2 * bB A B C p q r s ∧
          2 * bB A B C p q r s ≤ bA A B C p r ∧
            bA A B C p r ≤ bA A B C q s ∧ bA A B C p r * bA A B C q s - bB A B C p q r s ^ 2 = A * C - B ^ 2
```

- `ThreeSquares.aux_bound` · line 100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.aux_bound (A B C D : ℤ) (hpos : 0 < A) (hl : -A ≤ 2 * B) (hu : 2 * B ≤ A) (hle : A ≤ C)
  (hdet : A * C - B ^ 2 = D) : 3 * A ^ 2 ≤ 4 * D
```

- `ThreeSquares.FourSquares13.reduce_root` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.FourSquares13.reduce_root {D n : ℕ} (hd : 0 < D) (hn : 0 < n) (h : Root D n) :
  ∃ A B C x y,
    0 < A ∧
      -A ≤ 2 * B ∧
        2 * B ≤ A ∧ A ≤ C ∧ A * C - B ^ 2 = ↑D ∧ 3 * A ^ 2 ≤ 4 * ↑D ∧ ↑n = A * x ^ 2 + 2 * B * x * y + C * y ^ 2
```

- `ThreeSquares.FourSquares13.small_forms` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.FourSquares13.small_forms {A B C D : ℤ} (hd : D = 6 ∨ D = 14 ∨ D = 22) (ha : 0 < A) (hb : -A ≤ 2 * B)
  (hb' : 2 * B ≤ A) (hc : A ≤ C) (he : A * C - B ^ 2 = D) (hl : 3 * A ^ 2 ≤ 4 * D) :
  A = 1 ∧ B = 0 ∧ C = D ∨ A = 2 ∧ B = 0 ∧ 2 * C = D ∨ D = 14 ∧ A = 3 ∧ (B = 1 ∨ B = -1) ∧ C = 5
```

- `ThreeSquares.FourSquares13.square_eight` · line 134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.FourSquares13.square_eight (x : ℤ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4
```

- `ThreeSquares.FourSquares13.diagonal_norm` · line 140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.FourSquares13.diagonal_norm {D n : ℕ} (hd : D = 6 ∨ D = 22) (hn : n % 8 = 7) (h : Root D n) :
  ∃ x y, ↑n = x ^ 2 + ↑D * y ^ 2
```

- `ThreeSquares.FourSquares13.form14` · line 156 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.FourSquares13.form14 {n : ℕ} (hn : n % 8 = 3 ∨ n % 8 = 5) (h : Root 14 n) :
  ∃ x y, ↑n = 3 * x ^ 2 + 2 * x * y + 5 * y ^ 2
```

- `ThreeSquares.FourSquares13.mixed_norm` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.FourSquares13.mixed_norm {a b : ℕ} (ha : a % 8 = 3) (hb : b % 8 = 5) (h : Root 14 (a * b)) :
  ∃ x y, ↑(a * b) = x ^ 2 + 14 * y ^ 2
```

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `ThreeSquares.BRed.comp` · line 30 · verified · axioms `Quot.sound`, `propext`

```lean
ThreeSquares.BRed.comp {A B C A1 B1 C1 : ℤ} (p q r s : ℤ) (hd : p * s - q * r = 1) (hA : A1 = ThreeSquares.bA A B C p r)
  (hB : B1 = ThreeSquares.bB A B C p q r s) (hC : C1 = ThreeSquares.bA A B C q s) (h : ThreeSquares.BRed A1 B1 C1) :
  ThreeSquares.BRed A B C
```

- `ThreeSquares.round_exists` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.round_exists (a b : ℤ) (ha : 0 < a) : ∃ k, -a ≤ 2 * (b - k * a) ∧ 2 * (b - k * a) ≤ a
```

- `ThreeSquares.bred` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.bred (n : ℕ) (A B C : ℤ) : A ≤ ↑n → 0 < A → 0 < A * C - B ^ 2 → ThreeSquares.BRed A B C
```

- `ThreeSquares.bred_bound` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.bred_bound (A B C : ℤ) (hA : 0 < A) (hD : 0 < A * C - B ^ 2) :
  ∃ p q r s,
    p * s - q * r = 1 ∧
      0 < ThreeSquares.bA A B C p r ∧
        -ThreeSquares.bA A B C p r ≤ 2 * ThreeSquares.bB A B C p q r s ∧
          2 * ThreeSquares.bB A B C p q r s ≤ ThreeSquares.bA A B C p r ∧
            ThreeSquares.bA A B C p r ≤ ThreeSquares.bA A B C q s ∧
              ThreeSquares.bA A B C p r * ThreeSquares.bA A B C q s - ThreeSquares.bB A B C p q r s ^ 2 = A * C - B ^ 2
```

- `ThreeSquares.aux_bound` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.aux_bound (A B C D : ℤ) (hpos : 0 < A) (hl : -A ≤ 2 * B) (hu : 2 * B ≤ A) (hle : A ≤ C)
  (hdet : A * C - B ^ 2 = D) : 3 * A ^ 2 ≤ 4 * D
```

- `ThreeSquares.aux_lt` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.aux_lt (a c22 c12 A : ℤ) (hge : 2 ≤ a) (hminor : c22 * a - c12 ^ 2 = A) (hpos : 0 < A)
  (hbound : 3 * A ^ 2 ≤ 4 * a) (hk1 : -a ≤ 2 * c12) (hk2 : 2 * c12 ≤ a) : c22 < a
```

- `ThreeSquares.IsSum3.of_subst` · line 143 · verified · axioms `propext`

```lean
ThreeSquares.IsSum3.of_subst {f g : ℤ → ℤ → ℤ → ℤ} (m11 m12 m13 m21 m22 m23 m31 m32 m33 : ℤ)
  (hfg :
    ∀ (x y z : ℤ),
      f x y z = g (m11 * x + m12 * y + m13 * z) (m21 * x + m22 * y + m23 * z) (m31 * x + m32 * y + m33 * z))
  (h : ThreeSquares.IsSum3 g) : ThreeSquares.IsSum3 f
```

- `ThreeSquares.tern_one` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.tern_one (a12 a13 a22 a23 a33 : ℤ) (h2 : 0 < a22 - a12 ^ 2)
  (h3 : a22 * a33 + 2 * a12 * a13 * a23 - a23 ^ 2 - a22 * a13 ^ 2 - a33 * a12 ^ 2 = 1) :
  ThreeSquares.IsSum3 (ThreeSquares.tform 1 a12 a13 a22 a23 a33)
```

- `ThreeSquares.tern` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.tern (n : ℕ) (a11 a12 a13 a22 a23 a33 : ℤ) :
  a11 ≤ ↑n →
    0 < a11 →
      0 < a11 * a22 - a12 ^ 2 →
        a11 * a22 * a33 + 2 * a12 * a13 * a23 - a11 * a23 ^ 2 - a22 * a13 ^ 2 - a33 * a12 ^ 2 = 1 →
          ThreeSquares.IsSum3 (ThreeSquares.tform a11 a12 a13 a22 a23 a33)
```

- `ThreeSquares.forms_main` · line 266 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.forms_main (a11 a12 a13 a22 a23 a33 : ℤ) (h1 : 0 < a11) (h2 : 0 < a11 * a22 - a12 ^ 2)
  (h3 : a11 * a22 * a33 + 2 * a12 * a13 * a23 - a11 * a23 ^ 2 - a22 * a13 ^ 2 - a33 * a12 ^ 2 = 1) :
  ∃ u11 u12 u13 u21 u22 u23 u31 u32 u33,
    ∀ (x y z : ℤ),
      a11 * x ^ 2 + a22 * y ^ 2 + a33 * z ^ 2 + 2 * a12 * x * y + 2 * a13 * x * z + 2 * a23 * y * z =
        (u11 * x + u12 * y + u13 * z) ^ 2 + (u21 * x + u22 * y + u23 * z) ^ 2 + (u31 * x + u32 * y + u33 * z) ^ 2
```

- `ThreeSquares.exists_sq_of_jacobi` · line 279 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.exists_sq_of_jacobi (p d : ℕ) (hp : Nat.Prime p) (h : jacobiSym (-↑d) p = 1) : ∃ b, ↑p ∣ b ^ 2 + ↑d
```

- `ThreeSquares.jacobi_neg` · line 296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.jacobi_neg (p d : ℕ) : jacobiSym (-↑d) p = jacobiSym (-1) p * jacobiSym (↑d) p
```

- `ThreeSquares.jacobi_case_one` · line 301 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.jacobi_case_one (p d : ℕ) (hp4 : p % 4 = 1) (hd4 : d % 4 = 1) (hdvd : d ∣ p + 1) : jacobiSym (-↑d) p = 1
```

- `ThreeSquares.jacobi_p_d` · line 321 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.jacobi_p_d (p d : ℕ) (hd8 : d % 8 = 1 ∨ d % 8 = 3) (hdvd : d ∣ 2 * p + 1) : jacobiSym (↑p) d = 1
```

- `ThreeSquares.jacobi_case_two` · line 342 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.jacobi_case_two (p d : ℕ) (hres : p % 4 = 1 ∧ (d % 8 = 1 ∨ d % 8 = 3) ∨ p % 4 = 3 ∧ d % 8 = 3)
  (hdvd : d ∣ 2 * p + 1) : jacobiSym (-↑d) p = 1
```

- `ThreeSquares.exists_prime_in_progression` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.exists_prime_in_progression (N r : ℕ) (hN : 0 < N) (hr : r.Coprime (4 * N)) (hlt : r < 4 * N) :
  ∃ p j, Nat.Prime p ∧ p = 4 * N * j + r
```

- `ThreeSquares.coprime_four_mul` · line 372 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.coprime_four_mul (N r a b : ℕ) (hodd : r % 2 = 1) (h : a * r + 1 = b * N) : r.Coprime (4 * N)
```

- `ThreeSquares.lift_two` · line 385 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.lift_two (p d : ℕ) (hp2 : p % 2 = 1) (hd : d % 2 = 1) (b0 : ℤ) (h : ↑p ∣ b0 ^ 2 + ↑d) :
  ∃ b, 2 * ↑p ∣ b ^ 2 + ↑d
```

- `ThreeSquares.arith_odd` · line 405 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.arith_odd (N r c : ℕ) (hN : 2 ≤ N) (hrel : 2 * r + 1 = c * N) (hc : c % 2 = 1)
  (hres : r % 4 = 1 ∧ (c % 8 = 1 ∨ c % 8 = 3) ∨ r % 4 = 3 ∧ c % 8 = 3) (hlt : r < 4 * N) :
  ∃ d b, 0 < d ∧ 0 < d * ↑N - 1 ∧ d * ↑N - 1 ∣ b ^ 2 + d
```

- `ThreeSquares.arith_even` · line 434 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.arith_even (N : ℕ) (hN : N % 4 = 2) : ∃ d b, 0 < d ∧ 0 < d * ↑N - 1 ∧ d * ↑N - 1 ∣ b ^ 2 + d
```

- `ThreeSquares.arith_main` · line 460 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.arith_main (n : ℤ) (hn : 2 ≤ n) (h4 : n % 4 ≠ 0) (h8 : n % 8 ≠ 7) :
  ∃ d b, 0 < d ∧ 0 < d * n - 1 ∧ d * n - 1 ∣ b ^ 2 + d
```

- `ThreeSquares.sum_three_sq_of_good` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ThreeSquares.sum_three_sq_of_good (n : ℤ) (hn : 0 ≤ n) (h4 : n % 4 ≠ 0) (h8 : n % 8 ≠ 7) :
  ∃ x y z, x ^ 2 + y ^ 2 + z ^ 2 = n
```

- `FourSquares13.reduce_root` · line 504 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.reduce_root {D n : ℕ} (hd : 0 < D) (hn : 0 < n) (h : FourSquares13.Root D n) :
  ∃ A B C x y,
    0 < A ∧
      -A ≤ 2 * B ∧
        2 * B ≤ A ∧ A ≤ C ∧ A * C - B ^ 2 = ↑D ∧ 3 * A ^ 2 ≤ 4 * ↑D ∧ ↑n = A * x ^ 2 + 2 * B * x * y + C * y ^ 2
```

- `FourSquares13.small_forms` · line 516 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.small_forms {A B C D : ℤ} (hd : D = 6 ∨ D = 14 ∨ D = 22) (ha : 0 < A) (hb : -A ≤ 2 * B) (hb' : 2 * B ≤ A)
  (hc : A ≤ C) (he : A * C - B ^ 2 = D) (hl : 3 * A ^ 2 ≤ 4 * D) :
  A = 1 ∧ B = 0 ∧ C = D ∨ A = 2 ∧ B = 0 ∧ 2 * C = D ∨ D = 14 ∧ A = 3 ∧ (B = 1 ∨ B = -1) ∧ C = 5
```

- `FourSquares13.square_eight` · line 526 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.square_eight (x : ℤ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4
```

- `FourSquares13.diagonal_norm` · line 532 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.diagonal_norm {D n : ℕ} (hd : D = 6 ∨ D = 22) (hn : n % 8 = 7) (h : FourSquares13.Root D n) :
  ∃ x y, ↑n = x ^ 2 + ↑D * y ^ 2
```

- `FourSquares13.form14` · line 548 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.form14 {n : ℕ} (hn : n % 8 = 3 ∨ n % 8 = 5) (h : FourSquares13.Root 14 n) :
  ∃ x y, ↑n = 3 * x ^ 2 + 2 * x * y + 5 * y ^ 2
```

- `FourSquares13.mixed_norm` · line 565 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.mixed_norm {a b : ℕ} (ha : a % 8 = 3) (hb : b % 8 = 5) (h : FourSquares13.Root 14 (a * b)) :
  ∃ x y, ↑(a * b) = x ^ 2 + 14 * y ^ 2
```

- `FourSquares13.square_factor_of_product_neg_one` · line 582 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.square_factor_of_product_neg_one.{u_1} {K : Type u_1} [Field K] [Fintype K] [DecidableEq K]
  (hn : ¬IsSquare (-1)) {x y : K} (h : x * y = -1) : IsSquare x ∨ IsSquare y
```

- `FourSquares13.square_or_neg_square` · line 591 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.square_or_neg_square.{u_1} {K : Type u_1} [Field K] [Fintype K] [DecidableEq K] (hn : ¬IsSquare (-1))
  (x : K) : IsSquare x ∨ IsSquare (-x)
```

- `FourSquares13.square_parameter` · line 598 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.square_parameter.{u_1} {K : Type u_1} [Field K] [Fintype K] [DecidableEq K] (hn : ¬IsSquare (-1))
  (h2 : 2 ≠ 0) (c : K) (hc : c ≠ 0) : ∃ a, (IsSquare 2 → a ≠ 0) ∧ ¬IsSquare (1 + (c * (a ^ 2 - 1)) ^ 2)
```

- `FourSquares13.prime_direction` · line 650 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.prime_direction {p : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
  ∃ u s r, r ≠ 0 ∧ u + 4 * s ≠ 0 ∧ r ^ 2 + FourSquares13.dir u s = 0
```

- `FourSquares13.nat_prime_direction` · line 691 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.nat_prime_direction {p : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
  ∃ u s r, ¬p ∣ r ∧ p ∣ r ^ 2 + FourSquares13.dir u s * (u + 4 * s) ^ 2
```

- `FourSquares13.lift_root` · line 703 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.lift_root {p D r : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) (hr : ¬p ∣ r) (h : p ∣ r ^ 2 + D) (e : ℕ) :
  ∃ t, ¬p ∣ t ∧ p ^ (e + 1) ∣ t ^ 2 + D
```

- `FourSquares13.difference_squares` · line 726 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.difference_squares {m r D : ℕ} (h2 : Nat.Coprime 2 m) (hr : r.Coprime m) (hd : m ∣ r ^ 2 + D) (n : ℕ) :
  ∃ v w, w ^ 2 + D * v ^ 2 ≡ n [MOD m]
```

- `FourSquares13.odd_local` · line 742 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.odd_local {p : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) (n e : ℕ) :
  ∃ u s v w, w ^ 2 + FourSquares13.dir u s * (u + 4 * s) ^ 2 * v ^ 2 ≡ n [MOD p ^ e]
```

- `FourSquares13.lift_two` · line 751 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.lift_two {n : ℕ} (hn : n % 8 = 7) (e : ℕ) : ∃ b q, (2 * b + 1) ^ 2 + 550 = n + 2 ^ (e + 3) * q
```

- `FourSquares13.value_congr` · line 765 · verified · axioms `propext`

```lean
FourSquares13.value_congr {m u s v w a b c d : ℕ} (hu : u ≡ a [MOD m]) (hs : s ≡ b [MOD m]) (hv : v ≡ c [MOD m])
  (hw : w ≡ d [MOD m]) : FourSquares13.value u s v w ≡ FourSquares13.value a b c d [MOD m]
```

- `FourSquares13.local_value` · line 772 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.local_value {n : ℕ} (hn : n % 8 = 7) (m : ℕ) (hm : m ≠ 0) :
  ∃ u s v w, FourSquares13.value u s v w ≡ n [MOD m]
```

- `FourSquares13.dir_square` · line 798 · verified · axioms `propext`

```lean
FourSquares13.dir_square (u s v : ℕ) :
  have x := 2 * u ^ 2 * v;
  have y := s * (u + 2 * s) * v;
  IsSquare ((x + 3 * y + 13 * y) * x * y * y)
```

- `FourSquares13.integral_ratio_congruence` · line 804 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.integral_ratio_congruence {n : ℕ} (hn : n % 8 = 7) (m : ℕ) (hm : m ≠ 0) :
  ∃ x y w,
    0 < x ∧ 0 < y ∧ 0 < w ∧ n ≡ x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 [MOD m] ∧ ∃ a, x * y * y = (x + 3 * y + 13 * y) * a ^ 2
```

- `FourSquares13.simultaneous_congruence` · line 826 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.simultaneous_congruence {n : ℕ} (hn : n % 8 = 7) (m : ℕ) (hm : m ≠ 0) :
  ∃ x y w,
    0 < x ∧ 0 < y ∧ 0 < w ∧ n ≡ x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 [MOD m] ∧ IsSquare ((x + 3 * y + 13 * y) * x * y * y)
```

- `FourSquares13.sq_mod_eight` · line 833 · verified · axioms `propext`

```lean
FourSquares13.sq_mod_eight (x : ℕ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4
```

- `FourSquares13.not_three` · line 839 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquares13.not_three {n : ℕ} (hn : n % 8 = 7) (a b c : ℕ) : n ≠ a ^ 2 + b ^ 2 + c ^ 2
```

- `FourSquares13.forced_factor` · line 851 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.forced_factor {K n : ℕ} (hn : n % 8 = 7) (hk : K.factorial ∣ n + 1) : FourSquares13.NeedsLarge K n
```

- `FourSquares13.progression` · line 871 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.progression {K n : ℕ} (h : 8 * K.factorial ∣ n + 1) : n % 8 = 7 ∧ FourSquares13.NeedsLarge K n
```

- `FourSquares13.prime_obstruction` · line 877 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.prime_obstruction (K N : ℕ) : ∃ p > N, Nat.Prime p ∧ p % 8 = 7 ∧ FourSquares13.NeedsLarge K p
```

- `FourSquares13.exact_large_factor_examples` · line 892 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.exact_large_factor_examples (K N : ℕ) :
  ∃ n > N, n % 8 = 7 ∧ FourSquares13.NeedsLarge K n ∧ FourSquares13.Good n
```

- `FourSquares13.split_square` · line 909 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.split_square {L H : ℕ} (hL : 0 < L) (hs : IsSquare (L * H)) :
  ∃ g b a, 0 < g ∧ b.Coprime a ∧ L = g * b ^ 2 ∧ H = g * a ^ 2
```

- `FourSquares13.sharp_linear_bound` · line 927 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.sharp_linear_bound {x y z w : ℕ} (hzy : z ≤ y) :
  (x + 3 * y + 13 * z) ^ 2 ≤ 129 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2)
```

- `FourSquares13.divisor_criterion` · line 944 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.divisor_criterion {n : ℕ} (hn : n % 8 = 7) : FourSquares13.Good n ↔ FourSquares13.DivisorCover n
```

- `FourSquares13.Good.scale` · line 978 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.Good.scale {n : ℕ} (h : FourSquares13.Good n) {k : ℕ} (hk : 0 < k) : FourSquares13.Good (k ^ 2 * n)
```

- `FourSquares13.good_of_three` · line 984 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquares13.good_of_three {n : ℕ} (hn : 0 < n) {a b c : ℕ} (h : n = a ^ 2 + b ^ 2 + c ^ 2) : FourSquares13.Good n
```

- `FourSquares13.not_equal_39` · line 993 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.not_equal_39 : ¬∃ x y w, 39 = x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 ∧ IsSquare ((x + 3 * y + 13 * y) * x * y * y)
```

- `FourSquares13.good39` · line 1002 · verified · axioms `propext`

```lean
FourSquares13.good39 : FourSquares13.Good 39
```

- `FourSquares13.strict_local_gap` · line 1004 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.strict_local_gap :
  (∀ (m : ℕ),
      m ≠ 0 →
        ∃ x y w,
          0 < x ∧
            0 < y ∧
              0 < w ∧ 39 ≡ x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 [MOD m] ∧ ∃ a, x * y * y = (x + 3 * y + 13 * y) * a ^ 2) ∧
    (¬∃ x y w, 39 = x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 ∧ IsSquare ((x + 3 * y + 13 * y) * x * y * y)) ∧ FourSquares13.Good 39
```

- `FourSquares13.nonexceptional` · line 1012 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.nonexceptional {m : ℕ} (hm : 0 < m) (hs : Squarefree m) (h7 : m % 8 ≠ 7) : FourSquares13.Good m
```

- `FourSquares13.squarefree_reduction` · line 1021 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.squarefree_reduction :
  (∀ (n : ℕ), 0 < n → FourSquares13.Good n) ↔ ∀ (m : ℕ), Squarefree m → m % 8 = 7 → FourSquares13.DivisorCover m
```

- `FourSquares13.small_norm_good` · line 1039 · verified · axioms `Quot.sound`, `propext`

```lean
FourSquares13.small_norm_good {D n : ℕ} (hn : n % 8 = 7) (hd : D = 6 ∨ D = 14 ∨ D = 22)
  (h : ∃ x y, ↑n = x ^ 2 + ↑D * y ^ 2) : FourSquares13.Good n
```

- `FourSquares13.easy_good` · line 1061 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.easy_good {n : ℕ} (hn : n % 8 = 7) (h : FourSquares13.EasyNorm n) : FourSquares13.Good n
```

- `FourSquares13.reduction` · line 1067 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.reduction :
  (∀ (n : ℕ), 0 < n → FourSquares13.Good n) ↔
    ∀ (m : ℕ), Squarefree m → m % 8 = 7 → ¬FourSquares13.EasyNorm m → FourSquares13.DivisorCover m
```

- `FourSquares13.row_sound` · line 1095 · verified · axioms `propext`

```lean
FourSquares13.row_sound {n a : ℕ} (h : FourSquares13.rowOK n a = true) : FourSquares13.Good n
```

- `FourSquares13.rows_sound` · line 1101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.rows_sound {i k a : ℕ} (h : FourSquares13.rowsOK a i k = true) (j : ℕ) :
  i ≤ j → j < i + k → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.append_blocks` · line 1113 · verified · axioms `propext`

```lean
FourSquares13.append_blocks {i k l : ℕ} (hl : ∀ (j : ℕ), i ≤ j → j < k → FourSquares13.Good (8 * j + 7))
  (hr : ∀ (j : ℕ), k ≤ j → j < l → FourSquares13.Good (8 * j + 7)) (j : ℕ) :
  i ≤ j → j < l → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block0` · line 1119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block0 (j : ℕ) : 0 ≤ j → j < 0 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block128` · line 1122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block128 (j : ℕ) : 128 ≤ j → j < 128 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block256` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block256 (j : ℕ) : 256 ≤ j → j < 256 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block384` · line 1128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block384 (j : ℕ) : 384 ≤ j → j < 384 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block512` · line 1131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block512 (j : ℕ) : 512 ≤ j → j < 512 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block640` · line 1134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block640 (j : ℕ) : 640 ≤ j → j < 640 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block768` · line 1137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block768 (j : ℕ) : 768 ≤ j → j < 768 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block896` · line 1140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block896 (j : ℕ) : 896 ≤ j → j < 896 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block1024` · line 1143 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block1024 (j : ℕ) : 1024 ≤ j → j < 1024 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block1152` · line 1146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block1152 (j : ℕ) : 1152 ≤ j → j < 1152 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block1280` · line 1149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block1280 (j : ℕ) : 1280 ≤ j → j < 1280 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block1408` · line 1152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block1408 (j : ℕ) : 1408 ≤ j → j < 1408 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block1536` · line 1155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block1536 (j : ℕ) : 1536 ≤ j → j < 1536 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block1664` · line 1158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block1664 (j : ℕ) : 1664 ≤ j → j < 1664 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block1792` · line 1161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block1792 (j : ℕ) : 1792 ≤ j → j < 1792 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block1920` · line 1164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block1920 (j : ℕ) : 1920 ≤ j → j < 1920 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block2048` · line 1167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block2048 (j : ℕ) : 2048 ≤ j → j < 2048 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block2176` · line 1170 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block2176 (j : ℕ) : 2176 ≤ j → j < 2176 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block2304` · line 1173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block2304 (j : ℕ) : 2304 ≤ j → j < 2304 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block2432` · line 1176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block2432 (j : ℕ) : 2432 ≤ j → j < 2432 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block2560` · line 1179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block2560 (j : ℕ) : 2560 ≤ j → j < 2560 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block2688` · line 1182 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block2688 (j : ℕ) : 2688 ≤ j → j < 2688 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block2816` · line 1185 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block2816 (j : ℕ) : 2816 ≤ j → j < 2816 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block2944` · line 1188 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block2944 (j : ℕ) : 2944 ≤ j → j < 2944 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block3072` · line 1191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block3072 (j : ℕ) : 3072 ≤ j → j < 3072 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block3200` · line 1194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block3200 (j : ℕ) : 3200 ≤ j → j < 3200 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block3328` · line 1197 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block3328 (j : ℕ) : 3328 ≤ j → j < 3328 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block3456` · line 1200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block3456 (j : ℕ) : 3456 ≤ j → j < 3456 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block3584` · line 1203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block3584 (j : ℕ) : 3584 ≤ j → j < 3584 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block3712` · line 1206 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block3712 (j : ℕ) : 3712 ≤ j → j < 3712 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block3840` · line 1209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block3840 (j : ℕ) : 3840 ≤ j → j < 3840 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block3968` · line 1212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block3968 (j : ℕ) : 3968 ≤ j → j < 3968 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block4096` · line 1215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block4096 (j : ℕ) : 4096 ≤ j → j < 4096 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block4224` · line 1218 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block4224 (j : ℕ) : 4224 ≤ j → j < 4224 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block4352` · line 1221 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block4352 (j : ℕ) : 4352 ≤ j → j < 4352 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block4480` · line 1224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block4480 (j : ℕ) : 4480 ≤ j → j < 4480 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block4608` · line 1227 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block4608 (j : ℕ) : 4608 ≤ j → j < 4608 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block4736` · line 1230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block4736 (j : ℕ) : 4736 ≤ j → j < 4736 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block4864` · line 1233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block4864 (j : ℕ) : 4864 ≤ j → j < 4864 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block4992` · line 1236 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block4992 (j : ℕ) : 4992 ≤ j → j < 4992 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block5120` · line 1239 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block5120 (j : ℕ) : 5120 ≤ j → j < 5120 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block5248` · line 1242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block5248 (j : ℕ) : 5248 ≤ j → j < 5248 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block5376` · line 1245 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block5376 (j : ℕ) : 5376 ≤ j → j < 5376 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block5504` · line 1248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block5504 (j : ℕ) : 5504 ≤ j → j < 5504 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block5632` · line 1251 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block5632 (j : ℕ) : 5632 ≤ j → j < 5632 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block5760` · line 1254 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block5760 (j : ℕ) : 5760 ≤ j → j < 5760 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block5888` · line 1257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block5888 (j : ℕ) : 5888 ≤ j → j < 5888 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block6016` · line 1260 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block6016 (j : ℕ) : 6016 ≤ j → j < 6016 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block6144` · line 1263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block6144 (j : ℕ) : 6144 ≤ j → j < 6144 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block6272` · line 1266 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block6272 (j : ℕ) : 6272 ≤ j → j < 6272 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block6400` · line 1269 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block6400 (j : ℕ) : 6400 ≤ j → j < 6400 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block6528` · line 1272 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block6528 (j : ℕ) : 6528 ≤ j → j < 6528 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block6656` · line 1275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block6656 (j : ℕ) : 6656 ≤ j → j < 6656 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block6784` · line 1278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block6784 (j : ℕ) : 6784 ≤ j → j < 6784 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block6912` · line 1281 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block6912 (j : ℕ) : 6912 ≤ j → j < 6912 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block7040` · line 1284 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block7040 (j : ℕ) : 7040 ≤ j → j < 7040 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block7168` · line 1287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block7168 (j : ℕ) : 7168 ≤ j → j < 7168 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block7296` · line 1290 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block7296 (j : ℕ) : 7296 ≤ j → j < 7296 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block7424` · line 1293 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block7424 (j : ℕ) : 7424 ≤ j → j < 7424 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block7552` · line 1296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block7552 (j : ℕ) : 7552 ≤ j → j < 7552 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block7680` · line 1299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block7680 (j : ℕ) : 7680 ≤ j → j < 7680 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block7808` · line 1302 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block7808 (j : ℕ) : 7808 ≤ j → j < 7808 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block7936` · line 1305 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block7936 (j : ℕ) : 7936 ≤ j → j < 7936 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.block8064` · line 1308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.block8064 (j : ℕ) : 8064 ≤ j → j < 8064 + 128 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.all_blocks` · line 1311 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.all_blocks (j : ℕ) : 0 ≤ j → j < 8192 → FourSquares13.Good (8 * j + 7)
```

- `FourSquares13.seven_small` · line 1314 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.seven_small {m : ℕ} (hm : m ≤ 65536) (h7 : m % 8 = 7) : FourSquares13.Good m
```

- `FourSquares13.small_squarefree_part` · line 1318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.small_squarefree_part {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hs : Squarefree m) (h : m ≤ 65536) :
  FourSquares13.Good (k ^ 2 * m)
```

- `FourSquares13.through_65536` · line 1325 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.through_65536 {n : ℕ} (hn : 0 < n) (h : n ≤ 65536) : FourSquares13.Good n
```

- `FourSquares13.remaining_iff` · line 1331 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.remaining_iff :
  (∀ (n : ℕ), 0 < n → FourSquares13.Good n) ↔
    ∀ (m : ℕ), 65536 < m → Squarefree m → m % 8 = 7 → ¬FourSquares13.EasyNorm m → FourSquares13.DivisorCover m
```

- `FourSquares13.descent_gap` · line 1346 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.descent_gap :
  IsSquare ((9 + 3 * 7 + 13 * 7) * 9 * 7 * 7) ∧
    2 ^ 2 * 255 = 29 ^ 2 + 179 ∧
      3 ^ 2 * 255 = 46 ^ 2 + 179 ∧ (¬∃ w v, 255 = w ^ 2 + 179 * v ^ 2) ∧ FourSquares13.Good 255
```

- `FourSquares13.simple_root` · line 1359 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.simple_root {a b c d e f g h : ℕ} (ha : 0 < a)
  (hs : ∀ (t : ℕ), IsSquare ((a * t + b) * ((c * t + d) * (e * t + f) * (g * t + h)))) :
  a * d = c * b ∨ a * f = e * b ∨ a * h = g * b
```

- `FourSquares13.affine_pair` · line 1399 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.affine_pair {a b c d e f i j k : ℕ} (ha : 0 < a) (hc : 0 < c) (he : 0 < e) (hi : 0 < i) (hj : 0 < j)
  (hs :
    ∀ (t : ℕ),
      IsSquare ((a * t + b) * (c * t + d) * (e * t + f) * ((i * a + j * c + k * e) * t + (i * b + j * d + k * f)))) :
  a * d = c * b
```

- `FourSquares13.affine_rigidity` · line 1425 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.affine_rigidity {a b c d e f : ℕ} (ha : 0 < a) (hc : 0 < c) (he : 0 < e)
  (hs :
    ∀ (t : ℕ), IsSquare ((a * t + b + 3 * (c * t + d) + 13 * (e * t + f)) * (a * t + b) * (c * t + d) * (e * t + f))) :
  a * d = c * b ∧ a * f = e * b
```

- `FourSquares13.normalize_ray` · line 1442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.normalize_ray {a c e x y z : ℕ} (ha : 0 < a) (h1 : a * y = c * x) (h2 : a * z = e * x) :
  ∃ D v, D ≤ a ^ 2 + c ^ 2 + e ^ 2 ∧ x ^ 2 + y ^ 2 + z ^ 2 = D * v ^ 2
```

- `FourSquares13.no_bounded_lines` · line 1471 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.no_bounded_lines (K N : ℕ) :
  ∃ p > N,
    Nat.Prime p ∧
      p % 8 = 7 ∧
        ∀ (a b c d e f : ℕ),
          0 < a →
            0 < c →
              0 < e →
                a ^ 2 + c ^ 2 + e ^ 2 ≤ K →
                  (∀ (t : ℕ),
                      IsSquare
                        ((a * t + b + 3 * (c * t + d) + 13 * (e * t + f)) * (a * t + b) * (c * t + d) * (e * t + f))) →
                    ∀ (t w : ℕ), p ≠ (a * t + b) ^ 2 + (c * t + d) ^ 2 + (e * t + f) ^ 2 + w ^ 2
```

- `FourSquares13.sparse_primes` · line 1494 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.sparse_primes {C : ℕ} (hc : 0 < C) : ∃ X, 4 ≤ X ∧ 4 * (C * X).primeCounting < X
```

- `FourSquares13.sum_invsq` · line 1515 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.sum_invsq {s : Finset ℕ} {B : ℕ} (hb : 4 ≤ B) (hs : ∀ p ∈ s, 5 ≤ p ∧ p ≤ B) : ∑ p ∈ s, 1 / ↑p ^ 2 ≤ 1 / 4
```

- `FourSquares13.small_image` · line 1549 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.small_image {p D : ℕ} [Fact (Nat.Prime p)] (s : Finset ℕ) (f : ℕ → ZMod p)
  (h : ∀ t ∈ s, f t ^ 2 + ↑D = 0) : (Finset.image f s).card ≤ 2
```

- `FourSquares13.same_root` · line 1561 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.same_root {x y p D : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) (hD : ¬p ∣ D) (hx : p ^ 2 ∣ x ^ 2 + D)
  (hy : p ^ 2 ∣ y ^ 2 + D) (h : x ≡ y [MOD p]) : x ≡ y [MOD p ^ 2]
```

- `FourSquares13.bad_bound` · line 1579 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.bad_bound {A B D X p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) (ha : ¬p ∣ A) (hd : ¬p ∣ D) :
  (FourSquares13.bad A B D X p).card ≤ (X / p ^ 2 + 1) * 2
```

- `FourSquares13.sieve_card` · line 1609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.sieve_card {A B D X Y : ℕ} (hY : 4 ≤ Y) (hX : 4 * Y.primeCounting < X) (s : Finset ℕ)
  (hs : ∀ p ∈ s, 5 ≤ p ∧ p ≤ Y ∧ Nat.Prime p ∧ ¬p ∣ A ∧ ¬p ∣ D) : (s.biUnion (FourSquares13.bad A B D X)).card < X
```

- `FourSquares13.sieve` · line 1638 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.sieve {A B D : ℕ} (ha : 0 < A) (hd : 0 < D)
  (hgood : ∀ (t p : ℕ), Nat.Prime p → p ^ 2 ∣ (A * t + B) ^ 2 + D → 5 ≤ p ∧ ¬p ∣ A ∧ ¬p ∣ D) :
  ∃ t, Squarefree ((A * t + B) ^ 2 + D)
```

- `FourSquares13.remove_primes` · line 1670 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.remove_primes {M D : ℕ} (hd : 0 < D) :
  ∃ P, 0 < P ∧ M.Coprime P ∧ P ∣ D ∧ ∀ (p : ℕ), Nat.Prime p → ¬p ∣ M → p ∣ D → p ∣ P
```

- `FourSquares13.squarefree_shift` · line 1685 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.squarefree_shift {n M D w : ℕ} (hs : Squarefree n) (hm : 0 < M) (hm6 : 6 ∣ M) (hd : 0 < D)
  (h : n ≡ w ^ 2 + D [MOD M ^ 2]) (N : ℕ) : ∃ W, N < W ∧ W ≡ w [MOD M ^ 2] ∧ Squarefree (W ^ 2 + D)
```

- `FourSquares13.squarefree_progression` · line 1726 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.squarefree_progression {n : ℕ} (hs : Squarefree n) (h7 : n % 8 = 7) {m : ℕ} (hm : 0 < m) (N : ℕ) :
  ∃ k > N,
    Squarefree k ∧
      k % 8 = 7 ∧
        k ≡ n [MOD m] ∧
          FourSquares13.Good k ∧
            ∃ x y w a, 0 < x ∧ 0 < y ∧ k = x ^ 2 + y ^ 2 + y ^ 2 + w ^ 2 ∧ x * y * y = (x + 16 * y) * a ^ 2
```

- `FourSquares13.large_squarefree_solutions` · line 1750 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.large_squarefree_solutions (K N : ℕ) :
  ∃ k > N, Squarefree k ∧ k % 8 = 7 ∧ FourSquares13.NeedsLarge K k ∧ FourSquares13.Good k
```

- `FourSquares13.small_prime_square` · line 1767 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.small_prime_square {p K : ℕ} [hp : Fact (Nat.Prime p)] (h7 : p % 8 = 7) (hk : K.factorial ∣ p + 1) {q : ℕ}
  (hq : Nat.Prime q) (h : q ≤ K) : IsSquare ↑q
```

- `FourSquares13.smooth_square` · line 1789 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.smooth_square {p K : ℕ} [hp : Fact (Nat.Prime p)] (h7 : p % 8 = 7) (hk : K.factorial ∣ p + 1) (D : ℕ)
  (h : FourSquares13.Smooth K D) : IsSquare ↑D
```

- `FourSquares13.excludes_smooth` · line 1801 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.excludes_smooth {p K n : ℕ} [hp : Fact (Nat.Prime p)] (h7 : p % 8 = 7) (hk : K.factorial ∣ p + 1)
  (hpk : K < p) (hn : Squarefree n) (hd : p ∣ n) {w D v : ℕ} (he : n = w ^ 2 + D * v ^ 2) : ¬FourSquares13.Smooth K D
```

- `FourSquares13.minus_primes` · line 1824 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.minus_primes {n m : ℕ} (hs : Squarefree n) (h7 : n % 8 = 7) (hm : 0 < m) (K : ℕ) :
  ∃ p u, Nat.Prime p ∧ K < p ∧ p % 8 = 7 ∧ K.factorial ∣ p + 1 ∧ Squarefree u ∧ u % 8 = 7 ∧ u ≡ n [MOD m] ∧ p ∣ u
```

- `FourSquares13.dense_escaping` · line 1851 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.dense_escaping {n : ℕ} (hs : Squarefree n) (h7 : n % 8 = 7) {m : ℕ} (hm : 0 < m) (K N : ℕ) :
  ∃ k > N,
    Squarefree k ∧
      k % 8 = 7 ∧
        k ≡ n [MOD m] ∧ FourSquares13.Good k ∧ ∀ (w D v : ℕ), k = w ^ 2 + D * v ^ 2 → ¬FourSquares13.Smooth K D
```

- `FourSquares13.sun_equivalence` · line 1874 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.sun_equivalence : (∀ (n : ℕ), 0 < n → FourSquares13.Good n) ↔ FourSquares13.Sun413ii
```

- `FourSquares13.dense_residual` · line 1900 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.dense_residual {n : ℕ} (hs : Squarefree n) (h7 : n % 8 = 7) {m : ℕ} (hm : 0 < m) (N : ℕ) :
  ∃ k > N,
    65536 < k ∧ Squarefree k ∧ k % 8 = 7 ∧ k ≡ n [MOD m] ∧ ¬FourSquares13.EasyNorm k ∧ FourSquares13.DivisorCover k
```

- `FourSquares13.residual_iff_sun` · line 1919 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
FourSquares13.residual_iff_sun :
  (∀ (m : ℕ), 65536 < m → Squarefree m → m % 8 = 7 → ¬FourSquares13.EasyNorm m → FourSquares13.DivisorCover m) ↔
    FourSquares13.Sun413ii
```

## Beaten and unfiled work

- [`oeis-a260625.lean`](unfiled/oeis-a260625.lean) · unfiled · Proof attempt for A260625: Number of ordered ways to write n as x^2 + y^2 + z^2 + w^2 with (x+3*y+13*z)*x*y*z a square, where x is a positive integer, and y, · `type_of% @OMA.S_oeis_a260625.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms propext, sorryAx · Unknown (no submission recorded)
