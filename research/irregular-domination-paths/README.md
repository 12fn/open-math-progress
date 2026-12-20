# Irregular domination of paths: a lower bound for every n, and exactly where a conjecture of Mella and Pasotti holds

**The conjecture.** L. Mella, A. Pasotti, "The extended irregular domination problem", Commun. Comb. Optim. 11 (2026) 717–737, Conjecture 11 (arXiv:2410.04782, Conjecture 6.2). Put different labels 0, 1, 2, … on some vertices of the path P_n, with one vertex labelled 0, so that every vertex lies at distance exactly ℓ from a vertex labelled ℓ. For n ≥ 4, the least number of labels is conjectured to be γ_e(P_n) = ⌈(n+3)/2⌉, or one less for n = 6 and n = 10. The authors prove this is a lower bound and that it is attained up to n = 26.

**Already known: the conjecture is false.** On 22 September 2026 AlyciaBHZ reported in [trureturing issue #9490](https://github.com/the-omega-institute/trureturing/issues/9490) that γ_e(P_27) = 16 and not 15, with further computed failures at n = 29, 31, …, 39 and at 40 to 44, and predicted failure for every odd n ≥ 27 and every even n ≥ 40. The case n = 27 was then refuted in Lean in the same project ([PR #38870](https://github.com/the-omega-institute/trureturing/pull/38870), 3 December 2026).

**New here: a bound that proves the predicted failures for all large n.** If P_n can be covered with k = n − g labels and g ≥ 1, then

  g² + 6(n+1)g + 2 ≤ 3n².

So γ_e(P_n) > (4 − 2√3)·n ≈ 0.5359·n. This gives failure at **every n ≥ 45 and every odd n ≥ 31**, and shows that the gap to the conjectured value grows without bound.

**Exactly where the conjecture holds:** 4 ≤ n ≤ 26 and n = 28, 30, 32, 34, 36, 38. It fails at every other n ≥ 4.

**Proof idea.** A label ℓ on vertex c reaches at most the two vertices c − ℓ and c + ℓ. Assign each vertex to one label that reaches it. Then at least g labels serve two vertices each, and all these served vertices are different. Measured from the centre of the path, the squares of the two positions served by a label add up to 2c² + 2ℓ². The labels are distinct and so are the vertices carrying them, which makes the total large. But all n positions have a fixed sum of squares, and comparing the two gives the bound. The full proof is half a page ([REPORT.md](REPORT.md), section 2).

## What is checked, and how

| Statement | Evidence |
|---|---|
| The inequality, the constant 4 − 2√3, and failure at every n ≥ 45 and every odd n ≥ 31 | **Lean**, for all n (`lean/MomentBound.lean`; axioms `propext`, `Classical.choice`, `Quot.sound`) |
| Failure at n = 27, 29, 40, 42, 44, and the exact values for n ≤ 52 | Exhaustive search by two separately written programs: ours and the referee's |
| Exact values at n = 53 and 54 | The Lean bound, with explicit labellings that attain it, and the referee's exhaustive search |
| Exact values for every n ≤ 82, and for every n ≤ 120 except 83, 94, 96, 107, 109, 111, 118 and 120 | Referee's work: lower bounds plus explicit labellings ([audit-astra/](audit-astra/AUDIT.md), `values.csv`, `large.tsv`). At the eight exceptions the value is the bound or one more |

**A note on the label 0.** The paper requires one vertex labelled 0, and so do the statements above. The Lean bound does not need it. If the 0 is optional, the least number of labels drops by one at n = 4, 40 and 44 and is unchanged at every other n ≤ 52.

An AI referee from a second vendor found the inequality and both infinite ranges sound. It asked for a more careful statement of the conjecture and of the evidence for the finite cases, which this page now gives.

**Open.** An exact formula for every n. The data suggest that the value is always the bound or one more, but no general construction is known. The paper's other conjecture, on cycles of length 4n, is untouched here.

**Status.** Not peer reviewed and not yet checked by a human mathematician. The proof and programs were written by AI models.
