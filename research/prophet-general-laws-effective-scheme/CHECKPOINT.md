# Checkpoint, 2026-12-21

**DONE.** This directory had no previous checkpoint. I completed the general success rule in [TARGET.md](TARGET.md) in this session. The [proof](proof.md) is a paper proof for every positive integer capacity, every rational tolerance in $(0,1]$, and arbitrary independent nonnegative integrable laws in known fixed order. [README.md](README.md) gives the conclusions and runnable commands. The prior search (unpublished note) came first. It found no matching settlement, with incomplete OpenAlex and dynamic-site access.

## What worked

1. Thin cutoff ties independently. For $m$ least with $2^{-m}\le\epsilon/8$, reduce the expected positive count to at most $2(k+m)$. Use the generating function at $1/2$. Keep the first positive per light block and leave heavy entries alone. Zeroing each earlier competitor gives the necessary inequality for the selected contributions. Feasibility bounds the ratio increase by the relative prophet loss, at most $3\epsilon/8$ in total.
2. Normalize the one-place online value to one. Cap each offer at its own one-place continuation threshold. The means of the excesses telescope to one. A last prize of mean one compensates the cap exactly for every initial online capacity, by (6). The last capped offer is already zero. Endpoint interpolation at the recomputed thresholds then gives (9) with at most $\max(k,2)$ support points, at the same horizon. This avoids the need for finite-law approximation, Carathéodory or quantifier elimination.
3. Round only cumulative probabilities upwards. A common-uniform coupling increases the prophet benchmark. A convex averaging estimate costs at most $kn/M$ in numerator. Enumerate a finite rational grid and replace the terminal limit by an actual prize. The enclosure (12) has width at most $7\epsilon/8$, with a witness at its upper endpoint. [solver.py](solver.py) implements the procedure and a shortcut using a proved lower bound.
4. Reviewed the directions of the ratio and infimum transfers, the no-cut case, strict and tied cutoffs, heavy singleton boundaries, zero labels, degenerate rows, one place, a single offer, and unbounded tails. Section 4 also proves the first nontrivial fixed-horizon value and nonattainment by actual lists once $h>k$.

## What failed or remains limited

* The independent-trials replacement at several prices updates the fourth marginal twice on some outcomes. The exact example in §4 gives $3/8$ instead of $1/4$. The general proof keeps the prices as alternatives in a single draw. A block maximum can improve online performance and deleting all cutoff ties can erase the benchmark. [Negative controls](verify.py) cover all three.
* The terminating search can be astronomically large. The tests exercised the full unrestricted grid at $k=1$, smaller fixed-horizon grids at higher capacities and unrestricted examples using the shortcut. There is no claim to have enumerated a high-precision unrestricted grid at $k>1$.
* Lean checks selected general lemmas on arbitrary probability spaces and over real parameters. No end-to-end formalization or external refereeing is claimed. The [scope notes](lean/README.md) identify the paper steps.

## Final checks and next steps

All example commands in [README.md](README.md) passed on the final implementation. The four finite suites passed, as did the 16 Lean axiom reports in the supplied 4.33.1 environment. The supplied three-choice finite witness was independently rechecked with its original checker. No work was written in `base/`.

**Estimate.** I see no outstanding step under the stated success rule. The general theorem and algorithm are complete at paper-proof level. For a future audit, start with (6), the exact infimum chain following (9), and the common-uniform comparison in §5. To extend verification, formalize the ranking-to-collision hypotheses and build the probability rows from arbitrary laws in Lean. Equality with the Bernoulli constants at $k\ge4$ is a separate question with no resolution here. See [CONJECTURES.md](CONJECTURES.md).
