# Rosenberg's conditions do not force adaptive walks to average $`e-1`$ steps

> **Checking status (22 December 2026):** the main counterexample is proved in Lean; the second construction and the remarks are paper proofs. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no error in the main results and asked for corrections to the credit and the scope of the second construction, all applied. A second AI referee on our other machine then found no error in any theorem, rebuilt the Lean files and asked for one remark on correlation to be corrected, which is done. **No human expert has reviewed it.**

**Verdict — disproved.** Under Rosenberg's revised conditions the sharp asymptotic lower bound is **one step**. For every binary length $`n\ge7`$ the construction has mean
```math
1-\frac{1}{2^{\lfloor\log_2(n+1)\rfloor}},
```
even after conditioning on the entire realized landscape. Every start outside the peak set takes exactly one step. The proof also gives a separate construction, for every fixed alphabet size, in which adjacent fitnesses are independent over the random field. Within one realized landscape of that second kind the correlation is slightly negative on average, so it covers only the random-field reading of (iii). The main binary construction covers both readings.

## Statement settled

Noah A. Rosenberg, [“A sharp minimum on the mean number of steps taken in adaptive walks,” *J. Theor. Biol.* 237 (2005), §5, p. 22](https://rosenberglab.stanford.edu/papers/adaptive.pdf#page=6), states the proposed revision as follows, with mathematical typography normalized.

> For any $`\epsilon>0`$, with one-mutation adjacency and any fitness function that satisfies (i)–(iii), $`N`$ can be chosen sufficiently large so that no adaptive algorithm starting at a random point in $`\mathbb A^N`$ can arrive at a local optimum in fewer than a mean of $`e-1-\epsilon`$ steps.

The conditions are: “(i) The limit as $`N\to\infty`$ of the proportion of points in $`\mathbb A^N`$ that are local optima, or $`\lim_{N\to\infty}p_0(N)`$ equals zero. (ii) The fitnesses of all points in $`\mathbb A^N`$ are identically distributed. (iii) The correlation coefficient for the fitnesses of two randomly chosen adjacent points is nonnegative.” We use uniform starts independent of the field. The gradient algorithm of §2 stops immediately at a strict local maximum and otherwise chooses the highest-fitness one-letter neighbor. Rosenberg's definition of an adaptive algorithm is broader. It allows a rule that sees the whole landscape and need not move uphill at each step. With that freedom the bound already fails for independent fitnesses, where walking to the nearest peak takes $`1+1/e\approx1.37`$ steps on average in the limit ([proof.md, last appendix](proof.md); we do not claim this as new). Our example does not use this freedom. It uses the greedy rule, for which independent fitnesses give exactly $`e-1`$ in the limit.

## Why it fails

Assign each coordinate a nonzero binary vector, cycling through all $`m-1`$ choices for $`m=2^{\lfloor\log_2(n+1)\rfloor}`$. Color each word by the sum of the vectors at its ones. The $`m`$ colors are equally frequent. A flip always changes the color and can reach any other color. Give one color a two-unit advantage, then add a randomly oriented coordinate bit and a distinct offset below $`1/100`$. A uniform translation of the coloring and offsets makes the marginals identical. The bit usually agrees across an edge, giving enough positive covariance to offset the negative contribution from the peaks.

The favored color is exactly the peak set. Its fraction $`1/m`$ tends to zero, so the mean tends to 1 from below. Choosing $`\epsilon=1/2`$ violates the proposed bound at every $`n\ge7`$. Conversely, Rosenberg's Lemma 2 says that the mean is at least one minus the peak fraction, for any algorithm. Condition (i) therefore forces a liminf of at least 1.

The accompanying **proof.md** gives the full argument, also checks a version with continuous random offsets, and treats both the ensemble and within-landscape readings of edge correlation for the finite variant. Its separate §5 shows that even the joint law on a whole closed neighborhood can be i.i.d. at binary Hamming lengths. 

**What this does and does not show.** The example meets the three conditions as written, but it is artificial. Every realized landscape contains a regular planted pattern of peaks. The fitnesses are identically distributed only because the position of that pattern is random. This trick works for any landscape without changing its walk lengths, so condition (ii) is a weak requirement. The lesson is that conditions (i)–(iii) are too weak to force $`e-1`$. We do not show that NK landscapes, or any other standard model, violate the bound, and the whole random field is not i.i.d. In the main construction, before the tiny tie-breaking offsets, the correlation between adjacent fitnesses tends to 1 as the length grows. With the offsets it stays above 0.999 for all large lengths. So asking for strong positive correlation would not restore the bound.

## Verification and trust

**High confidence.** The main counterexample has a paper proof and a Lean 4.33.1 formalization with Mathlib. The theorem Walk.counterexample certifies the binary tail, the limits, all test-function marginal identities, strict covariance inequalities, maximizer behavior, uniform mean and fixed gap. Only propext, Classical.choice and Quot.sound appear in its axiom report. The accompanying **faithfulness.md** explains the correspondence. The Pearson sign interpretation, general lower bound, small-length completion and additional variants are justified on paper. There is no reliance on numerical extrapolation.

For an independent finite check, the certificate contains the columns, complete peak lists, directed score-pair counts, walk counts, densities, means and covariances. The verifier rebuilds syndromes by parity masks, scans undirected edges, checks every greedy destination and computes covariance from squared differences. Here are the exact raw results before offsets.

| Length | Peak fraction | Mean steps | Edge covariance |
|---:|---:|---:|---:|
| 5 | 1/4 | 3/4 | −1/10 |
| 7 | 1/8 | 7/8 | 13/112 |
| 8 | 1/8 | 7/8 | 1/8 |
| 10 | 1/8 | 7/8 | 11/80 |
| 12 | 1/8 | 7/8 | 7/48 |
| 15 | 1/16 | 15/16 | 193/960 |
| 16 | 1/16 | 15/16 | 13/64 |

The length-5 example is a diagnostic outside the theorem. The verifier also checks the exact covariance after integer-rank offsets. Eleven deliberate corruptions must each fail for the intended reason.

## Replay

Use Bash, cmp, Python 3.10 or newer with its standard library, and the installed Lean 4.33.1 toolchain with the matching prebuilt Mathlib dependencies. Set FC to the formal-conjectures checkout if it differs from the driver's default. From the package root run

~~~sh
bash check.sh
~~~

This runs the independent certificate verifier, the corruption tests, a byte comparison to a fresh certificate and the Lean build with axiom checks. Expected output includes ACCEPT, eleven intentional REJECT lines and two axiom reports. The final exit status must be zero. No search program, network service or external certificate is needed.

## Attribution and limits of the search

Rosenberg already disproved Orr's original formulation. Our example extends the one in Rosenberg's Proposition 5, which colors words by the sum of their letters modulo the alphabet size and makes one color the peaks. The peak fraction there stays constant. We use several such sums at once so that it tends to zero, then add a term that makes adjacent fitnesses positively correlated. Peak sets with our exact density were already known in coding theory ([Donovan, Grannell and Yazıcı](https://doi.org/10.1007/s10623-023-01314-5)), and so was the coloring behind the second construction ([Chen, Kim, Tait and Verstraete](https://arxiv.org/abs/1404.6278)). [Park, Neidhart and Krug, p. 11](https://arxiv.org/pdf/1507.03511#page=11) explain the random-start and marginal-law obstacles for their example. This work was produced by AI systems. One proposed the binary construction and the test lengths and made a first literature search. Another wrote the proof, the Lean formalization and the checks. The 22 December 2026 recheck found no previous resolution of the revised statement. Citation and repository coverage was incomplete, including rate limits on OpenAlex. **PRIOR_WORK.md** records sources and limitations. No claim of priority is made.
