# Final checkpoint, 21 December 2026

**DONE.** The exact formula in [TARGET.md](TARGET.md) holds for every qualifying pair. All infinite families and finite exceptions have proofs and checked witnesses. No unresolved case or conjectural reduction remains. In addition, for residues 9 and 15 and shifts prime to 3 there are optimal witnesses with exactly the prescribed subgroup of translations. See [README.md](README.md), [proof.md](proof.md), [CONJECTURES.md](CONJECTURES.md) and [ESCALATION.md](ESCALATION.md).

## What worked

* For full shift use the singleton at $q=v/3$ and the three affine middle repairs at $U-1$. Counting short orbits against the base weights rules out $U$ exactly in the predicted cases.
* Normalize the color of an arc start separately for each distance. A list of length $p$ differs from its rectangular target by $\tau_p B-B$ for a common signed boundary $B$. These differences telescope on concatenation. Use lengths 3 and 7 for residue 9, or 3 and 10 for residue 15, with a few single-list cases. No bound on the shift is imposed.
* The endpoint construction for residue 15 leaves 1, $t$ and four high distances free. At 123 the ordinary endpoints would require a pairing of $1,2,3,4,8,9,10,11$ with differences $2,3,4,5$ allowing folds, which has no solution. Releasing the starts at distances 1,2,6 repaired the construction. At 105 an analogous repair at 1,4,5 gives two short orbits for shift 35. A separate shift 5 construction at $U-1$ gives the exact subgroup corollary. The order 141 certificate came from lengths 3 and 16.
* Restricting to the base spare distances, aligning every cut, and trying to solve the larger color problems directly were unsuccessful. Direct search timeouts do not give exclusions. See [search notes](discovery/README.md) for details. The search environment was removed after verification. All proof checks are independent of those solvers.

## Verification and next steps

No further search is needed for the stated success rule. To audit the result, run the following from this directory with the installed Mathlib build.

~~~bash
bash scope.sh bash reproduce.sh
python3 -B design.py 123 41 --length
~~~

The [combined run](verified.txt) passed. It includes the inherited Python checks, exact affine and finite certificates, regeneration and checking of [Joined.lean](lean/Joined.lean), and independent generator checks at 6,559 pairs, with 466 full developments. The Lean check covers all eight normalized color files and unbounded concatenation. The complete prescribed-shift theorem uses the paper proof and exact Python verification. For a further formalization project the next step would be to generalize the base colored pack to an arbitrary divisor and add the missing-color coset pack. This is optional.

The [prior-work screen](PRIOR_WORK.md) found no earlier solution. OpenAlex rate limits and some HTTP 403 responses restricted its coverage. No priority claim. The base directory was left untouched. Keep bytecode disabled and use the local scope wrapper for resource-intensive checks.
