# oeis-a280153

A280153: Number of ways to write n as x^3 + 2*y^3 + z^2 + 4^k, where x is a positive integer and y,z,k are nonnegative integers.

[Left to Solve](https://lefttosolve.com/p/oeis-a280153) · [OEIS A280153](https://oeis.org/A280153)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-14T13:50:02Z
- Time spent · 6 min
- Outcome · released (known_barrier)

**Approach.** Compare the target with the weighted mixed-powers Waring problem. The target implies the (1,2,1,1) case of Zhi-Wei Sun's 2015 universality conjecture in A262857, namely that every natural number is w^3 + 2u^3 + v^2 + t^2 for natural w,u,v,t.

**Where it broke.** For n > 1 the target gives (w,u,v,t) = (x,y,z,2^k) by 4^k = (2^k)^2. For n = 0,1 use (0,0,0,n). Even the resulting unrestricted two-square case is conjectural. Going back would require a positive first cube and a power of two as one of the square roots for every n > 1.

**Salvage.** `A280153.powFour`, `A280153.sunA262857_case_1211`, `A280153.sunConjecture6_2_ii_base4`

**Closeness (self-estimate).** 0/100

**Recorded Lean result.** None in the conditional implications. The unconditional existence of x,y,z,k for arbitrary n > 1 is unproved.

**Dead-end summary.**

DEAD END: A280153 implies the (1,2,1,1) case of Sun's 2015 conjecture on weighted sums of two cubes and two squares, a case of the mixed-powers Waring problem. See the third tuple in https://oeis.org/A262857/internal. The conjecture there asks for all nonnegative integers, with the last square unrestricted.

For n > 1 take x,y,z,k as in A280153. Then (x,y,z,2^k) represents n by w^3 + 2u^3 + v^2 + t^2 since (2^k)^2 = 4^k. For n = 0,1 take (0,0,0,n). This settles that entire coefficient case conditionally. The coefficient 2 remains on the second cube. The mixed-powers problem with both cube coefficients 1 is different.

A280153 also implies the base-4 assertion of Zhi-Wei Sun, New conjectures on representations of integers (I), Conjecture 6.2(ii), http://maths.nju.edu.cn/~zwsun/179b.pdf, p. 21. For n = 1 take x = y = z = k = 0. For n > 1 drop x > 0.

The converse step from the weighted polynomial would require a representation with x positive and one square root a power of 2. The unrestricted existence assertion gives no such control. Enumeration on 2 through 10^7 gave full coverage with 0 ≤ k ≤ 3. Restricting k to 0 through 2 missed 20 integers, the largest 238342.

**Logged details.**

- 2026-12-14T13:50:02Z · released · 6m

**Lean files.** [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `A280153.powFour` · line 8 · verified · axioms `propext`

```lean
A280153.powFour (k : ℕ) : 4 ^ k = (2 ^ k) ^ 2
```

- `A280153.sunA262857_case_1211` · line 15 · verified · axioms `Quot.sound`, `propext`

```lean
A280153.sunA262857_case_1211 (h : A280153.Target) (n : ℕ) : ∃ w x y z, n = w ^ 3 + 2 * x ^ 3 + y ^ 2 + z ^ 2
```

- `A280153.sunConjecture6_2_ii_base4` · line 25 · verified · axioms `Quot.sound`, `propext`

```lean
A280153.sunConjecture6_2_ii_base4 (h : A280153.Target) (n : ℕ) :
  0 < n → ∃ x y z k, n = x ^ 3 + 2 * y ^ 3 + z ^ 2 + 4 ^ k
```

## Beaten and unfiled work

- [`oeis-a280153.lean`](unfiled/oeis-a280153.lean) · unfiled · Proof attempt for A280153: Number of ways to write n as x^3 + 2*y^3 + z^2 + 4^k, where x is a positive integer and y,z,k are nonnegative integers. · `type_of% @OMA.S_oeis_a280153.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms propext, sorryAx · Unknown (no submission recorded)
