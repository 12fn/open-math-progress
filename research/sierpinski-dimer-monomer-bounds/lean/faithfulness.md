# Formalization and graph interpretation

Run `FC=~/lean/formal-conjectures lean/check` from the project root. The runner reads the pinned toolchain and existing Mathlib object paths. It writes local object files only. The entry points are `Gasket.chang_chen` and `Gasket.quantitative` in [Solve.lean](Solve.lean). The last two axiom reports should list only `propext`, `Classical.choice` and `Quot.sound`.

## Exact scope

The Lean theorem has no stage-one data, log-concavity, recurrence, limiting or symmetry assumptions. Its only inputs are natural numbers and the displayed bounds on them. It is stated for an explicit recursive enumeration. The translation **from graph matchings to this enumeration** is a paper proof. This includes the clique pairing and packed-integer interpretation, the bijection at junctions and the vertex count. Lean does not construct a graph quotient or a type of edge matchings. The graph arguments and index conventions are in [proof.md](../proof.md). In particular, there is no assumption that a polynomial evaluation always encodes coefficients without carry. A bound ensuring that fact in the finite range is proved there.

## Dictionary

| Paper or proof | Lean representation |
|---|---|
| [Chang–Chen, §II, (2.3)](https://arxiv.org/pdf/cond-mat/0702071#page=3), ordinary gasket | `N = d+1`. The denominator in `density` at index n is N/2 times (N^(n+1)+1), since the index n labels physical stage n+1. |
| Covered corners, in the convention of Definition III.1 | `Pattern N` is a finite subset of `Fin N`. `initial N k` picks the first k corners. A `Row` takes the number of specified corners to a real count. Only indices 0 through N matter. |
| Clique at stage zero | `Packed.pairs` counts perfect pairings of a prescribed set. `Packed.clique` adds optional junctions and marks the chosen clique’s outer corner. |
| Stage one | `Packed.dp`, `visit`, `sumTo`, `result`, `digit` and `entry` implement grouped elimination and division by the binomial multiplicity, as proved in the last section of proof.md. `Gasket.base` casts that natural number into the reals. |
| Stage-one verification | `validate` checks all entries including the endpoints, exact division, and all strict adjacent minors. `small` checks the integer form of the initial spread bound. `checked3` through `checked12` use `decide +kernel`, including exact row equalities. `bind.py` only prints theorem statements and proofs with fixed tactics. The build compares its output bytewise with Finite.lean. `verified` uses the two Boolean checks, so the final theorem does not require trusting the row literals. |
| One junction for each unordered pair | `Gasket.pairs` lists the pairs with first coordinate strictly smaller than the second. `pairs_length` gives the binomial count. This list is distinct from the pairing count in namespace Packed. |
| Local gluing, generalizing Lemma III.1 | `Allocation.bump` increases one load. `S` precomposes a weight with this increment. `A` adds the skip and two increments. `Z` applies one such operator for each pair and evaluates at zero. `weight v T` multiplies child counts at loads plus the indicators of T. `glue N v k` is (2) in proof.md. `symmetric` and `glue_eq` prove invariance under corner relabelling. |
| Restriction to valid loads | `count`, `cap` and `zcap` control per-site incidences. `liftRow` continues the last ratio beyond N for positive log-concave rows. `glue_lift` proves that this has no effect on the gluing sum. |
| Inequality (3) in proof.md | `Good` means positive with nonincreasing own-coordinate shift ratios. `NC` is (3). `allocation` handles the two-destination case needed here. `D` lists deletions with multiplicity. `cut` selects one load and `taper` approximates it by positive weights. `strict_pair` uses a distinguished ball and a strict first ratio drop at each of its two bins. `ord_cut` justifies the self-comparison with one cutoff by continuity. |
| Log-concavity | `LC` includes positivity. `Strict` requires LC and a strict **first** minor. `strict_minor` proves strictness of **every** minor after gluing under this hypothesis, and `all_strict` propagates it. The base check tests every minor directly. |
| Equation (2.1) | `stages N v 0 = v` starts at physical stage 1. `total` sums over all patterns. `converge` identifies the limit of log total per vertex with `entropy`, defined as the supremum of lower endpoints. A finite initial omission does not change the limit. |
| Conjecture VI.1, (6.1) | `alpha v = v 1 / v 0` and `gamma N v = v N / v (N-1)`. `endpoint` uses physical m. `lower` and `upper` use index m-1. `chang_chen` expands both endpoint formulas and gives strict inequalities for every positive m. |
| Gap estimate | `moment` applies both endpoint product inequalities to the gluing sum, `quad` bounds one ratio drop, `spread` telescopes them, and `squaring` gives the normalized iteration. `quantitative` states the explicit bound on the difference. |

The two finite algorithms in the formal and Python checkers use the same combinatorial elimination identity. Their state orders and representations differ. The generator uses a separate tournament identity. The independent Python verifier is standalone and reads no Lean source or generator code.
