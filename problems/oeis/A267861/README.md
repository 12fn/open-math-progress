# oeis-a267861

A267861: Number of ways to write n as 2*t + u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4, where t is 0 or 1, and u, v, w, x, y, z are nonnegat

[Left to Solve](https://lefttosolve.com/p/oeis-a267861) · [OEIS A267861](https://oeis.org/A267861)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-13T18:51:41Z
- Time spent · 6 min
- Outcome · released (known_barrier)

**Approach.** Reduce Sun's upgraded Waring problem at k = 4 (Problem 4.1 and first assertion of Conjecture 4.1) to A267861. Prove the matching lower bound by exhaustive escalation of sorted coefficients.

**Where it broke.** The uniform existence of u,v,w,x,y,z and t in {0,1} for arbitrary positive n is missing. Such witnesses would imply s(4) = t(4) = 7 because t = t^4, the coefficients (1,1,2,2,3,4,6) sum to g(4) = 19, and every positive diagonal quartic in at most six variables misses some n ≤ 555.

**Salvage.** `QuarticRank.certificate`, `QuarticRank.shifted`, `QuarticRank.add_term`, `QuarticRank.small_zero`, `QuarticRank.move_head`, `QuarticRank.certify_sound`, `QuarticRank.perm_rep`, `QuarticRank.six_misses`, `QuarticRank.rank_lower`, `QuarticRank.seven_universal`, `QuarticRank.prepend_units`, `QuarticRank.expand_units`, `QuarticRank.small_units`, `QuarticRank.sun_four_of_target`

**Closeness (self-estimate).** 0/100

**Recorded Lean result.** None in salvage.lean. QuarticRank.sun_four_of_target has the original proposition as a hypothesis, which remains unproved.

**Dead-end summary.**

DEAD END: A267861 would settle the quartic case of Sun's refinement of Waring's problem.

In [Z.-W. Sun, New conjectures on representations of integers (I), §4](http://maths.nju.edu.cn/~zwsun/179b.pdf), Problem 4.1 asks for the least number s(k) of variables in a universal positive diagonal k-th power sum and the least number t(k) when the coefficients must sum to g(k). The first assertion of Conjecture 4.1 is s(4) = t(4) = 7. The minimum problem also appears in [A271169](https://oeis.org/A271169).

The implication is formalized by QuarticRank.sun_four_of_target in salvage.lean. Since t ≤ 1, replacing t with t⁴ gives a universal form with coefficients (1,1,2,2,3,4,6) of sum 19, with zero represented separately by the zero vector. Expanding the coefficients yields 19 unit coefficients. Representing 79 requires at least 19 since i + 16j = 79 implies i + j ≥ 19.

The lower bound QuarticRank.six_misses is unconditional. Every positive diagonal quartic with at most six variables misses an integer at most 555. For an ordered coefficient prefix, find a missing r ≤ 555 by testing bits for sums with bases 0 through 4. Larger bases already exceed 555. A next coefficient above r leaves r missing, so only coefficients from the previous one through r require recursion. The kernel checks the entire tree.

Thus the target implies both sharp minima. The missing direction is the existence of the restricted representation for every positive n. Neither the lower bound nor the existence of an arbitrary minimizing form would supply it.

**Logged details.**

- 2026-12-13T18:51:41Z · released · 6m

**Lean files.** [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `QuarticRank.certificate` · line 26 · verified · axioms `propext`

```lean
QuarticRank.certificate : QuarticRank.certify 6 1 1 = true
```

- `QuarticRank.shifted` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticRank.shifted {b p : ℕ} (hp : b.testBit p = true) (d : ℕ) : (b <<< d).testBit (p + d) = true
```

- `QuarticRank.add_term` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticRank.add_term {b p a x : ℕ} (hp : b.testBit p = true) (ha : 1 ≤ a) (h : p + a * x ^ 4 ≤ 555) :
  (QuarticRank.extend b a).testBit (p + a * x ^ 4) = true
```

- `QuarticRank.small_zero` · line 55 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticRank.small_zero {as : List ℕ} {lo q : ℕ} (hlo : ∀ a ∈ as, lo ≤ a) (hq : q < lo) (hr : QuarticRank.Rep as q) :
  q = 0
```

- `QuarticRank.move_head` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticRank.move_head {b a n : ℕ} {as : List ℕ} (ha : 1 ≤ a) (hn : n ≤ 555) (hr : QuarticRank.Reach b (a :: as) n) :
  QuarticRank.Reach (QuarticRank.extend b a) as n
```

- `QuarticRank.certify_sound` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticRank.certify_sound {k lo b : ℕ} {as : List ℕ} (hc : QuarticRank.certify k lo b = true) (hpos : 1 ≤ lo)
  (hlo : ∀ a ∈ as, lo ≤ a) (hs : List.Pairwise (fun x1 x2 => x1 ≤ x2) as) (hlen : as.length ≤ k) :
  ∃ n ≤ 555, ¬QuarticRank.Reach b as n
```

- `QuarticRank.perm_rep` · line 112 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticRank.perm_rep {as bs : List ℕ} (h : as.Perm bs) {n : ℕ} (hr : QuarticRank.Rep as n) : QuarticRank.Rep bs n
```

- `QuarticRank.six_misses` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticRank.six_misses (as : List ℕ) (ha : ∀ a ∈ as, 1 ≤ a) (hl : as.length ≤ 6) : ∃ n ≤ 555, ¬QuarticRank.Rep as n
```

- `QuarticRank.rank_lower` · line 144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticRank.rank_lower {as : List ℕ} (hu : QuarticRank.Universal as) : 7 ≤ as.length
```

- `QuarticRank.seven_universal` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticRank.seven_universal (h : QuarticRank.Target) : QuarticRank.Universal [1, 1, 2, 2, 3, 4, 6]
```

- `QuarticRank.prepend_units` · line 169 · verified · axioms `propext`

```lean
QuarticRank.prepend_units {k m : ℕ} (hr : QuarticRank.Rep (List.replicate k 1) m) (x a : ℕ) :
  QuarticRank.Rep (List.replicate (a + k) 1) (a * x ^ 4 + m)
```

- `QuarticRank.expand_units` · line 177 · verified · axioms `propext`

```lean
QuarticRank.expand_units {as : List ℕ} {n : ℕ} (hr : QuarticRank.Rep as n) : QuarticRank.Rep (List.replicate as.sum 1) n
```

- `QuarticRank.small_units` · line 185 · verified · axioms `Quot.sound`, `propext`

```lean
QuarticRank.small_units {k n : ℕ} (hr : QuarticRank.Rep (List.replicate k 1) n) (hn : n ≤ 79) :
  ∃ i j, n = i + 16 * j ∧ i + j ≤ k
```

- `QuarticRank.sun_four_of_target` · line 209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
QuarticRank.sun_four_of_target (h : QuarticRank.Target) :
  IsLeast QuarticRank.unitRanks 19 ∧ IsLeast QuarticRank.ranks 7 ∧ IsLeast (QuarticRank.ranksWithSum 19) 7
```

## Beaten and unfiled work

- [`oeis-a267861.lean`](unfiled/oeis-a267861.lean) · unfiled · Proof attempt for A267861: Number of ways to write n as 2*t + u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4, where t is 0 or 1, and u, v, w, x, y, z are nonnegat · `type_of% @OMA.S_oeis_a267861.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms propext, sorryAx · Unknown (no submission recorded)
