# oeis-a280356

A280356: Number of ways to write n as x^4 + y^3 + z^2 + 2^k, where x,y,z are nonnegative integers and k is a positive integer.

[Left to Solve](https://lefttosolve.com/p/oeis-a280356) · [OEIS A280356](https://oeis.org/A280356)

Status · **in progress**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-14T13:50:27Z
- Time spent · unknown
- Outcome · no outcome logged

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** Unrecorded.

**Dead-end summary.**

DEAD END: The first conjunct alone implies the first assertion of Zhi-Wei Sun’s Conjecture 6.1(i), the prize problem identified in Remark 6.1 of [New conjectures on representations of integers (I)](http://maths.nju.edu.cn/~zwsun/179b.pdf), §6. See also [A280356](https://oeis.org/A280356).

For each n > 1 the target gives 0 < a(n). Every tuple lies in [0,n]⁴ since x ≤ x⁴, y ≤ y³, z ≤ z² and k < 2ᵏ. Hence positivity of the natural cardinality gives a tuple of nonnegative integers with k > 0 and n = x⁴ + y³ + z² + 2ᵏ. This proves the implication to Sun’s existence conjecture without using the singleton clause.

The checked equivalence target_iff_two leaves exactly one requirement. Every n > 1 outside {2,23,1135,6415,6471} must have two distinct tuples. At 1 no tuple exists, and at each listed n a single explicit tuple suffices. Enumeration through 10⁶ found no counterexample. The unbounded existence problem remains open.

**Lean files.** None published for this attempt.

## Lemma index

No Lean declarations published.
