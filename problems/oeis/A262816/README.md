# oeis-a262816

A262816: Number of ordered ways to write n as x^3 + y^2 + z*(3*z-1)/2, where x and y are nonnegative integers, and z is a nonzero integer.

[Left to Solve](https://lefttosolve.com/p/oeis-a262816) · [OEIS A262816](https://oeis.org/A262816)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-13T09:31:33Z
- Time spent · 11 min
- Outcome · released (known_barrier)

**Approach.** Reduce the mixed Waring problem for exponents (2,3,3,3,3,101) and the bounded-gap problem for six positive cubes to the positivity half of A262816.

**Where it broke.** The missing assertion is a positive representation of every 24n+1 as 24x³+24y²+(6z−1)² with x,y natural and z nonzero. Even just positivity for n with 24n+1 congruent to 17 modulo 289 implies every sufficiently large integer is a square plus four cubes plus one 101st power of positive integers. It also implies that the sums of six positive cubes have bounded gaps.

**Salvage.** `OMA.S_oeis_a262816.pentagonal_exact`, `OMA.S_oeis_a262816.norm_of_positive`, `OMA.S_oeis_a262816.norm_not_seventeen`, `OMA.S_oeis_a262816.bounded_norm`, `OMA.S_oeis_a262816.two_decompositions`

**Closeness (self-estimate).** 0/100

**Recorded Lean result.** None in the five checked lemmas. They use positivity as a hypothesis. The prime selection, congruence construction and approximation of a cube root are proved informally.

**Dead-end summary.**

DEAD END: Positivity in A262816 implies an open case of Waring’s problem for mixed powers and bounded gaps between sums of six positive cubes.

Only positivity in A262816 is needed. I obtain both of the following consequences.

* Every sufficiently large integer is a square plus four cubes plus a 101st power, all strictly positive. This is the (2,3,3,3,3,101) case of Waring's problem for mixed powers. The same proof works with every fixed prime exponent greater than 3 in place of 101.
* The sums of six positive cubes contain the tail of an infinite arithmetic progression. In particular they have bounded gaps, giving γ(3) ≤ 6 in Waring's problem with bounded gaps.

The first implication gives an unrestricted case of the mixed Waring conjecture as formulated by Friedlander and Wooley in §1, equation (1.1), https://arxiv.org/pdf/1211.1823. Here the reciprocal sum 1/2 + 4/3 + 1/101 lies strictly between 1 and 2. The argument works for every large N, with no local hypothesis on N.

For context see Brüdern and Wooley on mixed powers (https://doi.org/10.1112/jlms.12820), their theorem with a fourth power in place of the high power (https://doi.org/10.1017/S0305004199003679), Bacher's formulation (https://mathoverflow.net/questions/414557/warings-problem-with-bounded-gaps), and the short-interval six-cube problem (https://doi.org/10.1112/S0010437X04001058). The progression result does not give G(3) ≤ 6.

## A common construction

Take a prime p > 10^8 congruent to 2 modulo 3. Suppose

    M ≥ 3000000 p^18,   M odd,   M ≡ 1 or 3 (mod 9),   M ≡ 0 (mod 17),   M ≡ p³ (mod p⁴).

Take r = p·2^a with a maximal such that 3000000 r^18 ≤ M. Write R = r^6, L = 576R, and take B equal to either 2·64³ or 2·(64³+96³). Thus

    3000000 R³ ≤ M < 3000000·2^18 R³ < 10^12 R³.

We can choose c solving

    c³ ≡ M − BR³ − L   (mod 24L),
    c³ ≡ M − BR³ − 17L   (mod 17²)

in a progression with step 289·24L/p². In fact, put c = p d and solve for d³ modulo 24L/p³ after dividing the first right side by p³. This last modulus is 2^(9+6a)·27·p³. The quotient is odd and is 1 modulo p. Cubing permutes units modulo the indicated powers of 2 and p. Before division the right side is ±1 modulo 9, since R ≡ 1 modulo 9 and B ≡ 2 modulo 9. Thus after division it is ±1 modulo 9, hence a cube modulo 27 (cube 1+3j and its negative). The second right side is a unit modulo 17 since the two values of B are 8 and 1 modulo 17. Cubing permutes units modulo 17² as well. The Chinese remainder theorem for d now gives the asserted progression.

Write T = (M − BR³)^(1/3), so 80R < T < 10000R. The step is 3995136R/p² < R/10000. Choose c with R/10000 < T − c ≤ R/5000. Then c > 0 and

    L < (R/10000)T² < M − BR³ − c³ ≤ 3T² R/5000 < 60000 R³.

The difference equals L(24n+1) for some integer n ≥ 1, and 24n+1 ≡ 17 modulo 289. By positivity in A262816 there are naturals x,y and an integer z ≠ 0 with

    24n+1 = 24x³ + 24y² + u²,    u = 6z − 1.

Here x cannot vanish. Otherwise u² ≡ −24y² modulo 17, and −24 ≡ 10 is a nonsquare modulo 17. This forces both y and u divisible by 17, contradicting 24n+1 ≡ 17 modulo 289. Moreover |u| < 96R and 6y < 64R by L(u²+24y²) < 60000R³.

Expanding the cubes gives, for B = 2·64³,

    M = c³ + (24r²x)³ + (64R+6y)³ + (64R−6y)³ + (24r³u)².

For B = 2·(64³+96³), replace the final square by (96R+u)³ + (96R−u)³. All bases are positive after taking the absolute value of the square base.

## Consequences

For the second B fix p = 100001819 (prime by trial division up to 10000, congruent to 2 modulo 303) and impose M ≡ 1 modulo 9. The four congruences on M define one progression modulo 306p⁴ by the Chinese remainder theorem. This proves the claim on six cubes and thus the bounded-gap assertion.

For the first B let N be any sufficiently large integer. By the prime number theorem in the fixed progression 2 modulo 303, there is a prime p in ((log N)², 2(log N)²] congruent to 2 modulo 303 and not dividing N. Indeed the number of such primes before excluding divisors is asymptotic to (log N)²/(200 log((log N)²)), whereas N has ≤ log N/log 2 distinct prime factors. Choose 1 ≤ w ≤ 306p⁴ so that M = N − w^101 satisfies the four congruences. At 2 and 17 the power map is a permutation of the field. At p⁴ the required value N−p³ is a unit and gcd(101,p³(p−1)) = 1. At 9 prescribe M ≡ 3 if N ≡ 1 modulo 3 and M ≡ 1 otherwise. Then N−M is a unit and raising units to the 101st power permutes them since gcd(101,6) = 1. Apply the Chinese remainder theorem. Then w^101 is polylogarithmic, so M ≥ 3000000p^18 for all sufficiently large N. Adding back w^101 proves the mixed Waring assertion. For any fixed prime exponent ℓ > 3 use the progression 2 modulo 3ℓ instead. The same invertibility checks hold because ℓ is coprime to 6, 16 and p³(p−1), taking p > ℓ.

**Logged details.**

- 2026-12-13T09:31:33Z · released · 11m

**Lean files.** [`check.lean`](lean/unverified/check.lean), [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`check.lean`](lean/unverified/check.lean)

**unverified — fails.**

First error

> Unknown constant `Set.nonempty_of_ncard_pos`

No named theorems or lemmas found.

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `OMA.S_oeis_a262816.pentagonal_exact` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a262816.pentagonal_exact (z : ℤ) : 2 * (z * (3 * z - 1) / 2) = z * (3 * z - 1)
```

- `OMA.S_oeis_a262816.norm_of_positive` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a262816.norm_of_positive {n : ℕ} (h : 0 < OMA.S_oeis_a262816.a n) :
  ∃ x y u, u ≠ 0 ∧ 24 * ↑n + 1 = 24 * ↑x ^ 3 + 24 * ↑y ^ 2 + u ^ 2
```

- `OMA.S_oeis_a262816.norm_not_seventeen` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a262816.norm_not_seventeen (u y : ℤ) : (u ^ 2 + 24 * y ^ 2) % 289 ≠ 17
```

- `OMA.S_oeis_a262816.bounded_norm` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a262816.bounded_norm {n : ℕ} {r : ℤ} (hr : 0 < r) (h : 0 < OMA.S_oeis_a262816.a n)
  (h17 : (24 * ↑n + 1) % 289 = 17) (hb : 576 * r ^ 6 * (24 * ↑n + 1) < 60000 * (r ^ 6) ^ 3) :
  ∃ x y u,
    0 < x ∧
      u ≠ 0 ∧
        0 < 64 * r ^ 6 + 6 * y ∧
          0 < 64 * r ^ 6 - 6 * y ∧
            0 < 96 * r ^ 6 + u ∧ 0 < 96 * r ^ 6 - u ∧ 24 * ↑n + 1 = 24 * x ^ 3 + 24 * y ^ 2 + u ^ 2
```

- `OMA.S_oeis_a262816.two_decompositions` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a262816.two_decompositions {n : ℕ} {r c : ℤ} (hr : 0 < r) (hc : 0 < c) (h : 0 < OMA.S_oeis_a262816.a n)
  (h17 : (24 * ↑n + 1) % 289 = 17) (hb : 576 * r ^ 6 * (24 * ↑n + 1) < 60000 * (r ^ 6) ^ 3) :
  ∃ b d e f g j,
    0 < c ∧
      0 < b ∧
        0 < d ∧
          0 < e ∧
            0 < f ∧
              0 < g ∧
                0 < j ∧
                  c ^ 3 + 2 * 64 ^ 3 * (r ^ 6) ^ 3 + 576 * r ^ 6 * (24 * ↑n + 1) =
                      c ^ 3 + b ^ 3 + d ^ 3 + e ^ 3 + f ^ 2 ∧
                    c ^ 3 + 2 * (64 ^ 3 + 96 ^ 3) * (r ^ 6) ^ 3 + 576 * r ^ 6 * (24 * ↑n + 1) =
                      c ^ 3 + b ^ 3 + d ^ 3 + e ^ 3 + g ^ 3 + j ^ 3
```

## Beaten and unfiled work

- [`oeis-a262816.lean`](unfiled/oeis-a262816.lean) · unfiled · Proof attempt for A262816: Number of ordered ways to write n as x^3 + y^2 + z*(3*z-1)/2, where x and y are nonnegative integers, and z is a nonzero integer. · `type_of% @OMA.S_oeis_a262816.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
