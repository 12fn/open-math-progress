SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *`EXTENSION.md` is now [changing-orders-and-loads.md](../changing-orders-and-loads.md). The optional data are now in [CONJECTURES.md](../CONJECTURES.md), where Conjectures A and B are the two points of question 3. Passages in square brackets shorten the original.*

Both theorems, as stated in `proof.md`, are correct. I found no error in any proof step. The required fixes concern scope and quotation. The important one is Fix 1: under the other natural reading of the scheduling conjecture, it is false, and RESULT.md does not say so.

## Source check (read from the author's scan, pages 895–904, page image of p. 897)

* **Loads, p. 903.** The text is "We do, however, conjecture that the throughput is a concave function of the loads, in which case any local optimum is global; we also conjecture that the optimal loads are symmetric." Loads are p_i=P(S_n=i), so the domain is the simplex. Concavity on the simplex is the right reading, and the counterexample hits it.
* **Schedules, p. 897.** The quote is accurate. The section is about schedules that "maximize or minimize the throughput", so "worst" means minimum throughput. The parenthesis after the conjecture says M is followed by M−1, which contradicts the authors' next sentences (successor served at k+1, cycles start every ⌈M/2⌉, rate 2 or 2M/(M+1)). Ascending arrival order is what they computed, so RESULT.md resolves this correctly.
* **"Based on cycles of length M" is ambiguous.** It can mean one permutation repeated, or cycles whose order may change. The first is supported by the authors treating longer periods separately in the next sentences, and the theorem proves it. The second is false (Fix 1).
* **Longer-cycle example, p. 897.** The scan prints r ≥ M−1, not r > M−1 (Fix 3).
* Proposition 2, the matrix A₃, the last-stop rule and the particle rule match the uses made of them.

## Required fixes

**Fix 1 (RESULT.md §2, last paragraph).** Replace "Varying the permutation from batch to batch is outside this result." with:

> [Replacement text, now in README.md: the result needs the same permutation in every cycle, with the two-station example of throughput 4/3.]

[A narrower headline was also required. It is now the first line of README.md.]

If the full answer for changing permutations is wanted, it is Theorem A in `EXTENSION.md`.

**Fix 2 (RESULT.md §1, first lines).** "The claim tested" hides that this is the authors' conjecture. [Replacement text, now in README.md: the conjecture is named as the authors', quoted with its second half, and the domain is given as the probability simplex.]

**Fix 3 (range of r).** [Corrections to one sentence in `proof.md` and one in `PRIOR_WORK.md`: the range is r ≥ M−1, not r > M−1.]

**Fix 4 (ESCALATION.md).** The question "Is periodic repetition of a single block sufficient when the allowed set is all permutations of one prescribed multiset?" has the answer no, by the two-station example in Fix 1. [Replacement text for a file that is not published.]

## Optional improvement: more data for CONJECTURES.md

My enumeration reproduces all eight counts and extends them by five sizes. Both conjectures survive.

[Table for m = 10 to 14, now in CONJECTURES.md.]

Conjecture A now holds for starting values 2 through 12. Conjecture B holds for odd m from 3 through 13.

## Proof steps checked by hand

* **(1), (2), increments.** Correct, including k=1, the constant extension and the exit station. The stop at the service station is always exactly one unit.
* **Chain identity.** Correct. The index shift P_{i−1}(i+j+1)=D_{i−1}(j+1) and P_{i−1}(x_i)=D_{i−1}(k) both check, as does the "keys at most i are inert" count.
* **Stationary law.** All twelve transitions, the weights, uniqueness on the boundary, the forgetting argument after three requests and the algebra to (3) are correct.
* **Midpoint.** All values and the gap 8180000/32810740157 are correct.
* **Padding and continuity.** The reset by M equal requests, the renewal argument, the coupling and the mixing step are correct.
* **Curvature.** The formula for F_a, the derivative, the signs at both ends, and the uniqueness of a_* (about 0.660993) are correct. A finite-difference check at 200,000 points found no mismatch.
* **(4), (5), parity.** Correct. The deletion preserves phases and strict key order, and total deleted span is at most n. M=1 is covered.
* **(6).** Correct for zero counts and repeated labels. The partition into at most k intervals uses w+1 ≤ k(N−C), which follows from ℓ ≥ kC+1. The matching construction has key rise at least 1 across the seam.
* **Tie criterion.** Correct in both directions. The uniform gap argument is needed and is valid.

## Independent computation (own code, in [`programs/`](programs))

* A unit-clock simulation of customers moving through the physical line matched the chain identity on 4,000 random words.
* Equation (6): 1,874 count vectors including zero counts, and 99,420 words (all orders when there are at most 400, otherwise a sample of 400). No word exceeded C and the sorted word always attained it. Hill climbing on up to 12 stations found no violation.
* Tie criterion: 3,000 random words with repeated labels, 2,224 ties and 776 non-ties, all classified correctly by searching for the closed walk directly.
* Midpoint value checked with my own chain. The equal-load value at four stations matches the paper's Table II.

## Lean

On a scratch copy, `verify.sh lean` passes with only the three standard axioms. The numerical and mutation checks also pass. The statements match RESULT.md's description. `Schedule.worst` covers every repeated permutation from recurrence (1), along whole periods. `Loads.failure` refutes midpoint concavity of the rational formula on the open simplex, and `formula` with `existsUnique` ties that formula to the stationary mean. RESULT.md correctly lists what is only on paper: the physical derivation, the probability limit, the passage to continuous time, equation (6), the tie criterion and the curvature classification. Practical note: `verify.sh` stops if `lean` is not on PATH, as happened in my first run.

## Not checked

* The novelty search and the citation lists in PRIOR_WORK.md and the working folder. I made no literature search, including for the extensions.
* Sections 7 and 8 of the paper beyond a text search, and Propositions 4 and 5.
* The Lean proof scripts line by line. I read the statements and definitions and relied on the kernel for the proofs.
* The optional `verify.sh search` mode.
