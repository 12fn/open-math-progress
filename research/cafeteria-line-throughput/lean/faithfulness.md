# What the Lean statements mean

The reference is [Weber and Weiss, Operations Research 42 (1994), 895–912](https://doi.org/10.1287/opre.42.5.895). Run the included shell script with the prebuilt Formal Conjectures dependency tree and the toolchain pinned here. It typechecks the two independent files in sequence and prints the axiom dependencies of the main results. It loads Mathlib from that tree without modifying it.

## Independent requests

In the Loads namespace, Load is a positive real probability triple on the three stations. It suffices to refute midpoint concavity on this subset. Law lists the weights in the order 00, 10, 01, 11 of the two stops in §4, pp. 901–902. All real division in the file is exact.

* In step the input row of departure times is normalized to (0,u,u+v). The next customer enters at time zero. Leaving station 1 requires both completing its own work there and waiting until station 2 is available. The same rule applies at station 2. Station 3 has free exit. The output records the two new increments and the change in final departure time. The kernel checks all twelve cases in table.
* Stationary expands the four column equations of the displayed matrix on p. 902 with normalization and nonnegativity. The rows are read directly from table, weighting the outcomes by the three load coordinates. The last output of each outcome likewise gives the conditional means 1, q+r, r, r used in delay. This transcription is by inspection. The Python verifier reconstructs these outcomes from station releases as a separate numerical check.
* existsUnique proves existence and uniqueness. formula gives the reciprocal of stationary mean time for **any** stationary law, matching §3 Proposition 2. witnesses checks three particular laws. gap and failure refute the necessary midpoint inequality over the reals. curvature_id and derivative_id check polynomial identities only.
* The steady-state definition in §4 supplies the interpretation of reciprocal mean time as throughput. The almost sure justification, extension in the number of stations and calculus of signs are in the paper proof.

## Repeated permutations

In Schedule, both customers and stations are zero-based. The paper's station label is s i + 1 for customer i + 1. Order requires a positive period m, labels below m and equality of labels exactly for equal residues. Thus the first m labels are distinct and exhaust the m stations, and the same word repeats. No ordering or time bound is assumed.

* leave s H j is the departure from zero-based station j of the last of H customers, zero for the empty prefix. It is equation (1) of the accompanying proof in these indices. Station m is a passive copy of the last station, as terminal proves. The physical reduction to this recurrence is on paper.
* key is the sum of the two indices. Subtracting two from all the one-based keys changes no comparison. profile counts the longest chains strictly below a threshold. representation proves the departure recurrence equals this profile evaluated at H+j. elapsed uses j=m. Chain.gaps expresses strict increase of both integer coordinates by requiring a gap of at least the difference of the ranks. extract and realize give the two comparisons with chain lengths.
* price proves the bound for the first repeated phase. In the code the slack d is the index span minus the number of edges. Differences of labels on the closed segment are bounded by d by adding the gap inequalities on the two parts of the walk. Distinct labels therefore inject into residues modulo d+1. This is equivalent to the range bound in the proof. cut implements the deletion, chain_bound does strong induction and upper applies it to the clock. lower uses the first ceiling(m/2) phases of each ascending period.
* time counts time for q periods. split_period proves subadditivity directly by monotonicity and translation of the departure recurrence. convergence uses Mathlib's subadditive limit theorem. HasRate means convergence of customers divided by departure time along whole periods. The value at q=0 is irrelevant. worst states that the ascending order has rate m/cap m and every Order has a limiting rate at least this large. The interpolation to arbitrary prefixes and inversion to the departure counting process are proved on paper.

The theorem for general multiplicities is a paper extension. No enumeration or external calculation is a hypothesis of the Lean theorems.
