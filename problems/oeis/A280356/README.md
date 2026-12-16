# oeis-a280356

A280356: Number of ways to write n as x^4 + y^3 + z^2 + 2^k, where x,y,z are nonnegative integers and k is a positive integer.

[Left to Solve](https://lefttosolve.com/p/oeis-a280356) · [OEIS A280356](https://oeis.org/A280356)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-14T13:55:06Z
- Time spent · 4 min
- Outcome · released (known_barrier)

**Approach.** Prove the implication to the first assertion of Zhi-Wei Sun's Conjecture 6.1(i) in New conjectures on representations of integers (I), 2017, and isolate the stronger two-witness condition.

**Where it broke.** For arbitrary n > 1, the first conjunct gives 0 < a n. Since all four coordinates are bounded by n, this is equivalent to the existence of natural x,y,z,k with k > 0 and x^4 + y^3 + z^2 + 2^k = n. This is exactly the separate prize problem in Remark 6.1. Even this one-witness assertion is open. Away from the five listed n, the full target requires two distinct witnesses.

**Salvage.** `reps_finite`, `a_pos_iff`, `target_implies_sun`, `a_at_one`, `listed_pos`, `target_iff_two`

**Closeness (self-estimate).** 3/100

**Recorded Lean result.** None in the implication or equivalence. The unproved step is global existence of distinct representations.

**Dead-end summary.**

DEAD END: The first conjunct alone implies the first assertion of Zhi-Wei Sun’s Conjecture 6.1(i), the prize problem identified in Remark 6.1 of [New conjectures on representations of integers (I)](http://maths.nju.edu.cn/~zwsun/179b.pdf), §6. See also [A280356](https://oeis.org/A280356).

For each n > 1 the target gives 0 < a(n). Every tuple lies in [0,n]⁴ since x ≤ x⁴, y ≤ y³, z ≤ z² and k < 2ᵏ. Hence positivity of the natural cardinality gives a tuple of nonnegative integers with k > 0 and n = x⁴ + y³ + z² + 2ᵏ. This proves the implication to Sun’s existence conjecture without using the singleton clause.

The checked equivalence target_iff_two leaves exactly one requirement. Every n > 1 outside {2,23,1135,6415,6471} must have two distinct tuples. At 1 no tuple exists, and at each listed n a single explicit tuple suffices. Enumeration through 10⁶ found no counterexample. The unbounded existence problem remains open.

**Logged details.**

- 2026-12-14T13:55:06Z · released · 4m

**Lean files.** [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `OMA.S_oeis_a280356.reps_finite` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a280356.reps_finite (n : ℕ) : (OMA.S_oeis_a280356.reps n).Finite
```

- `OMA.S_oeis_a280356.a_pos_iff` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a280356.a_pos_iff (n : ℕ) : 0 < OMA.S_oeis_a280356.a n ↔ ∃ x y z k, 0 < k ∧ x ^ 4 + y ^ 3 + z ^ 2 + 2 ^ k = n
```

- `OMA.S_oeis_a280356.target_implies_sun` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a280356.target_implies_sun (h : OMA.S_oeis_a280356.Target) (n : ℕ) :
  1 < n → ∃ x y z k, 0 < k ∧ x ^ 4 + y ^ 3 + z ^ 2 + 2 ^ k = n
```

- `OMA.S_oeis_a280356.a_at_one` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a280356.a_at_one : OMA.S_oeis_a280356.a 1 = 0
```

- `OMA.S_oeis_a280356.listed_pos` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a280356.listed_pos {n : ℕ} (h : n ∈ {2, 23, 1135, 6415, 6471}) : 0 < OMA.S_oeis_a280356.a n
```

- `OMA.S_oeis_a280356.target_iff_two` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a280356.target_iff_two :
  OMA.S_oeis_a280356.Target ↔
    ∀ (n : ℕ),
      1 < n →
        n ∉ {2, 23, 1135, 6415, 6471} → ∃ u v, u ∈ OMA.S_oeis_a280356.reps n ∧ v ∈ OMA.S_oeis_a280356.reps n ∧ u ≠ v
```

## Beaten and unfiled work

- [`oeis-a280356.lean`](unfiled/oeis-a280356.lean) · unfiled · Proof attempt for A280356: Number of ways to write n as x^4 + y^3 + z^2 + 2^k, where x,y,z are nonnegative integers and k is a positive integer. · `type_of% @OMA.S_oeis_a280356.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
