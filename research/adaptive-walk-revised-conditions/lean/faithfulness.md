# What the Lean theorem says

The target is the revised conjecture on p. 22 of [Rosenberg (2005)](https://rosenberglab.stanford.edu/papers/adaptive.pdf#page=6), using the definitions on p. 18. The theorem is $`\texttt{Walk.counterexample}`$ in Result.lean. Its field is the finite variant in §§1–3 of the proof. All finite averages are ordinary sums divided by cardinalities in $`\mathbb R`$. The construction uses real arithmetic on rational-valued expressions.

| Paper quantity | Lean definition and justification |
|---|---|
| Binary words of length $`N`$ | CoreWalk.lean uses Cube n, functions from Fin n to ZMod 2. Adding unitAt i toggles exactly site i. This enumerates all one-letter neighbors once. adj is existence of such an index. |
| Parity check | V n is the binary space of dimension k n. NZ n removes zero. col cycles through a fixed enumeration of NZ n. covers proves surjectivity onto these labels. syn is the sum of the selected labels and hit tests zero syndrome. uniform and density certify uniform fibers. |
| A class of landscapes | Seed n in Field.lean is the product of a cube, a coordinate and a Bool. av averages uniformly. The product average identity av_prod is in Moments.lean. Seeds are inhabited on the stated tail. A separate average over words for each seed implements independent uniform starting points. |
| Nonnegative fitness and ties | field uses base at the translated word plus bit at the original word with a fair orientation. The Boolean equality in bit is equivalent to xor for the bit encoded as 0 or 1 and true encoded as 1. offset uses an arbitrary bijective enumeration. nonneg and distinct give nonnegativity and global injectivity. |
| A local optimum and a gradient move | peak uses strict comparison with every neighbor. best includes adjacency and domination of all neighbors. greedy constructs a maximizer at every nonpeak and proves every maximizer is a peak. |
| Length | steps is the candidate 0 or 1. Result.lean proves short, certifying greedyLength for this candidate. The two clauses exhaust the walks here. Either the start is already a peak, or a move exists and every greedy first move terminates. The candidate by itself is not a length definition for arbitrary landscapes. |
| (i) | fraction averages the peak indicator. stats proves this equals p n for every seed and the mean length equals 1 minus p n. vanishing and length_limit are genuine limits along natural numbers. |
| (ii) | law and good give equality of averages of every real test function across vertices. Indicators of arbitrary sets are included. |
| (iii) | positive proves strict positivity of the covariance numerator for each fixed edge over seeds. Spatial.lean proves spatial for every seed. edgeProduct averages products over uniform directions and words, hence uniform oriented edges. The second endpoint is also uniform by shift. raw_edge proves the exact unperturbed product average. |
| Failure of the bound | good includes a strict violation with $`\epsilon=1/2`$ for every seed. gap uses the Mathlib bound on exp 1. counterexample packages existence at every $`n\ge7`$ with both limits. |

## Scope

The formal result uses the sign of covariance, without defining Pearson correlation. This is equivalent here. For a fixed landscape, the two endpoint variances agree and are positive by injectivity on a cube with at least two points. Across seeds, a variable of zero variance would be constant and have zero covariance, contradicting the strict inequality proved. Equal marginals make the fixed-edge inequality pass to a mixture over edges. These elementary implications and the translation from the packaged tail theorem to the negation of Rosenberg's prose are in ordinary mathematics.

The finite prefix of dimensions below seven is irrelevant to a sufficiently-large-dimension assertion. The formal statement supplies an explicit field on the tail. The lower bound for arbitrary algorithms, the original jitter variant, the independent-neighbor strengthening, the general alphabet argument and the exact numeric-rank correction are paper proofs. The Python certificates choose specific enumerations. Lean uses arbitrary fixed equivalences and does not read the certificates.

## Replay

With FC pointing to a prebuilt checkout of formal-conjectures, run bash check.sh from this subdirectory. The driver reads the prebuilt Mathlib and dependencies, compiles the local modules in order with one Lean worker, checks the source for prohibited constructs and requires the two printed dependency lists to be exactly propext, Classical.choice, Quot.sound. Only tiny elementary goals use decide, with no large numerical instance embedded in Lean.
