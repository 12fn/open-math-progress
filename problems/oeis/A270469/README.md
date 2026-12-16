# oeis-a270469

A270469: Number of ordered ways to write n = x^3 + y*(y+1) + z*(3*z+2), where x and y are nonnegative integers and z is a nonzero integer.

[Left to Solve](https://lefttosolve.com/p/oeis-a270469) · [OEIS A270469](https://oeis.org/A270469)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-14T08:07:39Z
- Time spent · unknown
- Outcome · no outcome logged

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** Unrecorded.

**Dead-end summary.**

No surviving summary.

**Lean files.** None published for this attempt.

### Attempt 2

- Date in UTC · 2026-12-14T10:47:00Z
- Time spent · 8 min
- Outcome · released (known_barrier)

**Approach.** Assume 0 < a m for every positive m. With M = (18t)^3 and T = 182t^9 + 3402t^3, represent T + M m by five cubes via the two pairs centered at 3t^3 and 4t^3. Use the Chinese remainder theorem with twenty auxiliary primes and one varying prime to get N = r^3 + w^9 + T + M m with m positive and 4 modulo 25, and w bounded.

**Where it broke.** The unproved step is existence of a Sun representation for every positive m. Even its restriction to m congruent to 4 modulo 25 implies the open mixed Waring case (3,3,3,3,3,3,9) for all sufficiently large N with the ninth power bounded. This also gives an absolute bound on the smallest cube in a representation by seven positive cubes, the bounded endpoint of six cubes and a minicube.

**Salvage.** `Minicube.pair_expansion`, `Minicube.no_zero_cube_mod`, `Minicube.cube_pos`, `Minicube.pair_pos`, `Minicube.choose_index`, `Minicube.minicube_of_parameters`, `Minicube.mod_nine_cover`, `Minicube.mod_twenty_five_cover`, `Minicube.net_error`, `Minicube.ninth_power_of_parameters`

**Closeness (self-estimate).** 0/100

**Recorded Lean result.** No Lean error in the conditional reduction. No unconditional proof of the positivity premise.

**Dead-end summary.**

DEAD END: Positivity in A270469 would settle the bounded case of six cubes and a minicube, and the mixed Waring problem for six cubes and a ninth power.

The reduction below is conditional. The parameter construction is an informal proof. The algebra from those parameters and the positivity hypothesis to six positive cubes after subtracting the small power is checked in Lean. Direct counting up to 1,000,000 gives the twelve stated exceptions and no zero values on the positive range.

# A consequence of positivity in A270469

Assume every positive integer m has the representation in A270469. I prove the bounded case of the six cubes and a minicube problem. There is an absolute constant C such that every sufficiently large N is a sum of seven **positive** cubes, one at most C. In particular the six positive cubes have bounded gaps. Brüdern and Wooley, [On Waring’s problem: three cubes and a minicube, §7, Theorem 7.1](https://www.math.purdue.edu/~twooley/publ/2010wpminicube.pdf#page=24), give a growing bound of N^(43/168) on the small cube. The consequence here has exponent zero with a constant. It does not claim that six cubes suffice without a seventh summand.

## From a representation to cubes

Put M = (18t)^3, T = 182t^9 + 3402t^3. For m = x^3 + y(y+1) + z(3z+2), set U = 9(2y+1) and V = 9(3z+1). Then

    T + M m = (18tx)^3 + (3t^3 + U)^3 + (3t^3 - U)^3
                        + (4t^3 + V)^3 + (4t^3 - V)^3.

Indeed the constant terms from the centers give 182t^9, and the quadratic terms give 18t^3 U^2 + 24t^3 V^2. When 0 < T + M m ≤ 192t^9 and t > 0, each of those quadratic terms is at most 10t^9. Thus |U| < 3t^3 and |V| < 4t^3. Moreover m ≡ 4 mod 25 forces x > 0. Otherwise 12m+7 = (6z+2)^2 + 3(2y+1)^2 is 5 mod 25, impossible since divisibility by 5 forces both coordinates to be divisible by 5.

Consequently it suffices to arrange positive integers t,r,s with s bounded independently of N and

    191t^9 ≤ N ≤ 192t^9,    t^3 < r < 2t^3,
    N - r^3 - s^3 ≡ T + 4M (mod 25M).

Indeed N - r^3 - s^3 - T > t^9 - 3402t^3 - s^3 > 0 for large N. Apply positivity to m = (N - r^3 - s^3 - T)/M. The displayed identity gives five positive cubes in addition to r^3 and s^3.

## Choice of fixed moduli

Fix twenty distinct primes q_i > 10000 congruent to 1 mod 3, and let Q be their product. Write

    D = 25 · 36^3 · Q^3,    t = c Q p,    c ∈ {1,2},
    L = 25 M = B p^3,       B = 25 · (18cQ)^3.

We will take p prime congruent to -1 mod D. Then B divides D, so T, M and L are known modulo D before p is chosen. We first construct s in [1,B] and local choices of r modulo B satisfying

    r^3 + s^3 ≡ N - T - 4M (mod B).

Modulo 9 we have T ≡ 2t^9, which is -2 for c = 1 and 2 for c = 2. The shifts by -2 and 2 of {-2,-1,0,1,2} cover every residue modulo 9. Choose c accordingly. Every member of that set is a sum of two residues from {-1,0,1} with at least one nonzero. This lifts to the required sum modulo 3^6 since unit cubes modulo 3^6 are precisely the units congruent to ±1 modulo 9. To lift a unit cube from modulus 3^j to 3^(j+1), j ≥ 2, change its base by a multiple of 3^(j-1). Modulo the 2-part of B every odd residue is a cube, so two cubes suffice. Modulo 25 all units are cubes and every residue is a sum of two units.

## Ensuring r is small enough

For each q = q_i, first solve a^3 + b^3 ≡ N mod q with a,b nonzero. If q divides N take 1,-1. Otherwise the smooth projective cubic X^3 + Y^3 = N Z^3 has a rational point at infinity and at least q+1-2√q points by Hasse's bound. At most nine points lie on the three coordinate lines. This gives the desired solution. Here T and M both vanish modulo q^3.

Let ω be a nontrivial cube root of unity modulo q^3 with ω - 1 a unit. For a lift u of a modulo q^3, take h in [0,q^3) given by

    h ≡ (ω - 1)u (L/q^3)^(-1) (mod q^3).

The factor L/q^3 modulo q^3 is known because p ≡ -1 mod D. As u ranges over all lifts, h ranges over one entire residue class modulo q. Choose u so that |h/q^3 - 2^(-i)| ≤ 1/q^2, for i = 1,...,20. Lift b to v with u^3+v^3 ≡ N mod q^3, possible since 3b^2 is a unit. Take s ≡ v and allow r ≡ u or ωu at this factor. Combining the congruences for s by the Chinese remainder theorem gives 1 ≤ s ≤ B. No actual choice of p beyond its prescribed residue was used.

Now choose p ≡ -1 mod D in the interval

    (N/192)^(1/9)/(cQ) ≤ p ≤ (N/191)^(1/9)/(cQ)

with p not dividing N - s^3. The prime number theorem in arithmetic progressions gives arbitrarily many primes there as N grows, since D is fixed and the endpoint ratio is fixed and greater than one. At most nine distinct such primes can divide N - s^3 for sufficiently large N, since the product of ten exceeds N. As p ≡ 2 mod 3, cubing permutes units modulo p^3. Solve r^3 ≡ N - s^3 mod p^3 there.

Combine all choices for r by the Chinese remainder theorem modulo L. Starting from the choice u at every q, switching to ωu at q changes r/L modulo 1 by h/q^3, because the change in r is congruent to (L/q^3)h modulo L. These switches are independent. Their subset sums approximate every j/2^20, 0 ≤ j < 2^20, with error at most 20/10000^2 by binary expansion. Thus the obtainable fractions r/L lie within 2^(-21) + 20/10000^2 of every point on the circle. This is less than 1/(2 · 25 · 18^3), half the length of the interval (t^3/L,2t^3/L). Target its midpoint and use the positive representative of r. All required conditions follow with C = D^3.

The argument uses only the existence clause of A270469. It gives an implication to an open Waring problem, leaving the existence clause itself unproved.

## A specific mixed Waring case

The same implication gives every sufficiently large N as **six positive cubes and one positive ninth power**. This is the exponent tuple (3,3,3,3,3,3,9) in [Vaughan and Wooley, Waring’s Problem: A Survey, §15, (15.1) and (15.3)](https://www.math.purdue.edu/~twooley/publ/2002%20wps.pdf#page=20). The reciprocal sum is 2 + 1/9. In fact the ninth power may be bounded independently of N.

Choose all twenty q_i congruent to 4 modulo 9, possible by Dirichlet's theorem. Require s = w^3 and construct 1 ≤ w ≤ B instead of s. At each q_i the unit group modulo q_i^3 is cyclic of order divisible by 3 exactly once. Its ninth powers are therefore precisely its cubes. After choosing u and v as before, impose w^9 ≡ v^3 mod q_i^3. At the 2-part and modulo 25, ninth powers still give every unit. Modulo 9 represent each of -2,-1,0,1,2 as ε + δ with ε = ±1 and δ in {-1,0,1}. Set w = δ locally and lift the unit r with r^3 ≡ ε mod 9 to solve the congruence for r^3 + w^9 modulo 729. Now w is fixed before choosing p. Exclude the primes dividing N - w^9 and proceed as before, giving the bound D^9. This works unchanged for every fixed exponent 3^j with j ≥ 1, replacing w^9 by w^(3^j) and s by w^(3^(j-1)).

**Logged details.**

- 2026-12-14T10:47:00Z · released · 8m

**Lean files.** [`2026-12-14-02-Salvage.lean`](lean/2026-12-14-02-Salvage.lean)

## Lemma index

### [`2026-12-14-02-Salvage.lean`](lean/2026-12-14-02-Salvage.lean)

**verified.**

- `Minicube.pair_expansion` · line 12 · verified · axioms `Quot.sound`, `propext`

```lean
Minicube.pair_expansion (t x y z : ℤ) :
  Minicube.shift t + (18 * t) ^ 3 * (x ^ 3 + y * (y + 1) + z * (3 * z + 2)) =
    (18 * t * x) ^ 3 + (3 * t ^ 3 + 9 * (2 * y + 1)) ^ 3 + (3 * t ^ 3 - 9 * (2 * y + 1)) ^ 3 +
        (4 * t ^ 3 + 9 * (3 * z + 1)) ^ 3 +
      (4 * t ^ 3 - 9 * (3 * z + 1)) ^ 3
```

- `Minicube.no_zero_cube_mod` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Minicube.no_zero_cube_mod (a b : ZMod 25) : a ^ 2 + 3 * b ^ 2 ≠ 5
```

- `Minicube.cube_pos` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Minicube.cube_pos (m : ℕ) (hm : ↑m = 4) (x y : ℕ) (z : ℤ) (h : ↑x ^ 3 + ↑y * (↑y + 1) + z * (3 * z + 2) = ↑m) : 0 < ↑x
```

- `Minicube.pair_pos` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Minicube.pair_pos {u v t : ℤ} (ht : 0 < t)
  (h : (3 * t ^ 3 + u) ^ 3 + (3 * t ^ 3 - u) ^ 3 + (4 * t ^ 3 + v) ^ 3 + (4 * t ^ 3 - v) ^ 3 ≤ 192 * t ^ 9) :
  0 < 3 * t ^ 3 + u ∧ 0 < 3 * t ^ 3 - u ∧ 0 < 4 * t ^ 3 + v ∧ 0 < 4 * t ^ 3 - v
```

- `Minicube.choose_index` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Minicube.choose_index {N t r s : ℤ} (ht : 0 < t) (hr : 0 < r) (hr' : r < 2 * t ^ 3) (hN : 191 * t ^ 9 ≤ N)
  (hs : 3402 * t ^ 3 + s ^ 3 < t ^ 9)
  (h : N - r ^ 3 - s ^ 3 ≡ Minicube.shift t + 4 * (18 * t) ^ 3 [ZMOD 25 * (18 * t) ^ 3]) :
  ∃ m, 1 ≤ m ∧ ↑m = 4 ∧ N - r ^ 3 - s ^ 3 = Minicube.shift t + (18 * t) ^ 3 * ↑m
```

- `Minicube.minicube_of_parameters` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Minicube.minicube_of_parameters (sun : ∀ (m : ℕ), 1 ≤ m → 0 < Minicube.a m) {N t r s : ℤ} (ht : 0 < t) (hr : 0 < r)
  (hr' : r < 2 * t ^ 3) (hN : 191 * t ^ 9 ≤ N) (hN' : N ≤ 192 * t ^ 9) (hs : 3402 * t ^ 3 + s ^ 3 < t ^ 9) (hs' : 0 < s)
  (h : N - r ^ 3 - s ^ 3 ≡ Minicube.shift t + 4 * (18 * t) ^ 3 [ZMOD 25 * (18 * t) ^ 3]) :
  Minicube.SixPositiveCubes (N - s ^ 3)
```

- `Minicube.mod_nine_cover` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Minicube.mod_nine_cover (n : ZMod 9) :
  ∃ c, (c = 1 ∨ c = 2) ∧ ∃ r w, r ^ 3 + w ^ 9 + 182 * (-c) ^ 9 + 3402 * (-c) ^ 3 = n ∧ r ^ 3 ≠ 0
```

- `Minicube.mod_twenty_five_cover` · line 105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Minicube.mod_twenty_five_cover (n : ZMod 25) : ∃ r w, r ^ 3 + w ^ 9 = n
```

- `Minicube.net_error` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Minicube.net_error : 1 / 2 ^ 21 + 20 / 10000 ^ 2 < 1 / (2 * 25 * 18 ^ 3)
```

- `Minicube.ninth_power_of_parameters` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Minicube.ninth_power_of_parameters (sun : ∀ (m : ℕ), 1 ≤ m → 0 < Minicube.a m) {N t r w : ℤ} (ht : 0 < t) (hr : 0 < r)
  (hr' : r < 2 * t ^ 3) (hN : 191 * t ^ 9 ≤ N) (hN' : N ≤ 192 * t ^ 9) (hw : 3402 * t ^ 3 + w ^ 9 < t ^ 9) (hw' : 0 < w)
  (h : N - r ^ 3 - w ^ 9 ≡ Minicube.shift t + 4 * (18 * t) ^ 3 [ZMOD 25 * (18 * t) ^ 3]) :
  Minicube.SixPositiveCubes (N - w ^ 9)
```

## Beaten and unfiled work

- [`oeis-a270469.lean`](unfiled/oeis-a270469.lean) · unfiled · Proof attempt for A270469: Number of ordered ways to write n = x^3 + y*(y+1) + z*(3*z+2), where x and y are nonnegative integers and z is a nonzero integer. · `type_of% @OMA.S_oeis_a270469.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
