# Patterns beyond the proof

These are **unproved**. I do not infer a crossing bound from a failed move search. The evidence below is reproduced by `bash check.sh full` followed by `python3 summary.py`. It counts one chosen certificate per nonalternating prime up to mirror. Alternating knots give no additional test of these patterns.

## 1. Genus one and almost alternation

**Conjecture.** Every prime knot in the three-sphere of Turaev genus one is almost alternating. This is an established question, see [Armond–Lowrance, immediately before Corollary 1.3](https://arxiv.org/pdf/1507.02771).

**Evidence.** All 5,890 genus-one cases through 13 have actual one-switch diagrams. The other 346 nonalternating cases are excluded by lower bounds independent of the move search. In particular the evidence includes both sparse and densely populated sets of genus-one table entries, including the 517 adequate genus-one cases at 13 identified by the span criterion of [Qazaqzeh–Chbili–Lowrance](https://arxiv.org/pdf/2507.18855). The sweep was blind to adequacy. The agreement in that subfamily matters because a genus-one diagram need not itself show the one switch.

**Where the argument stops.** Passing to a mutant preserves the polynomial and mod-two tests. It can change the knot. The embedding argument proves equality of necessary invariants, without providing an isotopy to the original. The positive search supplies such isotopies individually, with a finite queue and restricted insertion sites. It provides no inductive way to lift a dealternator through an arbitrary sequence of mutations. The alternated-census search likewise finds candidates only up to the sizes inspected, and invariant agreement cannot supply the lift.

## 2. Size of an almost alternating representative

**Conjecture for the next census.** Every prime almost alternating knot of crossing number 14 has an almost alternating diagram of at most 17 crossings.

**Evidence.** In each row below the columns count the selected one-switch certificates by $N-c(K)$. These are upper bounds, not measurements of the smallest possible excess.

| $c(K)$ | 0 | 1 | 2 | 3 |
|---:|---:|---:|---:|---:|
| 8 | 0 | 3 | 0 | 0 |
| 9 | 0 | 8 | 0 | 0 |
| 10 | 0 | 35 | 4 | 3 |
| 11 | 0 | 144 | 24 | 15 |
| 12 | 0 | 594 | 182 | 79 |
| 13 | 34 | 3,242 | 1,055 | 468 |

No selected positive endpoint required excess four, even when search passes allowed intermediate diagrams up to five crossings larger. This stable upper bound through four successive crossing numbers with many examples at excess three suggests testing the next crossing number. Search order strongly favors smaller diagrams. The many already known crossing-preserving pairs at 13 and 14 are relevant prior work, see [PRIOR_WORK.md](PRIOR_WORK.md).

**Where the argument stops.** For common-neighbor count different from one, Section 5 gives $N=\operatorname{span}J+3\le c(K)+2$ for the reduced A-almost alternating representative of the knot up to mirror, taking the knot itself when already almost alternating. With exactly one common neighbor the opposite leading term vanishes. The ensuing cancellations are uncontrolled by that identity. The modular exhaustion can rule out entire families for specified targets but does not turn an arbitrarily large witness for a surviving family into a smaller one. A bound on the queue height would also miss paths that need larger intermediates. I have no evidence supporting a uniform excess bound in arbitrarily high crossing number.

## 3. Equality of the two numerical invariants

**Conjecture for the next census.** For every prime knot of crossing number 14, $g_T(K)=\operatorname{dalt}(K)$.

**Evidence.** Besides the genus-one evidence, the same construction and exclusions give equality at two on 2, 33 and 311 nonalternating primes of crossing numbers 11, 12 and 13, respectively. In that group, the concrete two-switch upper bounds meet independent genus lower bounds on every row. This suggests testing equality for one more crossing number. I make no prediction that two will remain the maximum.

**Where the argument stops.** The general inequality gives only the lower bound on dealternating number. The marked graph proof obstructs genus one. It gives no obstruction to genus two in case the best witness takes three switches, and no construction turning a genus-two diagram into a two-switch diagram. A successful search on every smaller input does not address this gap.

These are the extrapolations I would test. I see no reliable growth law for the counts or for shortest move lengths in the search transcripts.
