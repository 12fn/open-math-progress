# Open questions

Everything here is **unproven** beyond the stated ranges. "Legal" cycles are the ones not banned. Strong RI means that neither the best nor the worst strong-core allotment of an agent falls when its object improves. The referee did not check the numbers below beyond the ranges in the [report](audit-opus/AUDIT.md).

## Conjecture 1. Every arc usable

**Statement.** Let n ≥ 4, and let every ordered pair b→c lie in some legal cycle, of any length. Then strong RI holds if and only if nothing is banned or the legal cycles are exactly those through one fixed agent.

**Evidence.** It is true for n = 4, 5, 6, over all sets of banned cycles ($`2^{20}`$, $`2^{84}`$ and $`2^{409}`$ of them). The "only if" is a refutation by a SAT solver, replayed by a separate checker: `python3 check_usable.py 6 CADICAL` in `checks/`, and the same with 4 and 5. "If" is Theorem 2 of [proof.md](proof.md). If "of any length" is replaced by "of length 2 or 3", it is Theorem 4 there, for every n ≥ 4. At n = 6 long cycles already have room to behave differently, and they do not.

**Where the attempts broke.**

1. *Short rules.* Rule X (two cycles meeting in two agents), its extension to more common segments in opposite cyclic order, and rule M (even rings) are enough for n = 4 and 5. At n = 6 the family whose legal cycles are exactly {05241, 13524, 015342, 021453, 023154, 032514, 043125} obeys all of them. So another rule is needed.
2. *Smallest union.* To show that some swap is legal, one can take two cycles with the smallest union. This ends in a configuration like a hub, and not in a contradiction.
3. *Deleting an agent.* Induction needs an agent whose deletion leaves every arc usable. We could not prove that one exists.
4. *Local hubs.* Let the swap (bc) be banned, and let D contain b→c and E contain c→b, both legal. We hoped that the legal cycles inside D ∪ E share an agent. This is false: the ring D = 0123, E = 0321 with the legal swaps (03), (12), (23) is an exception. (Found with search code that is not published here.) So arcs outside D ∪ E must be used.
5. *n = 7* was not settled.

## Conjecture 2. One banned swap never gives a sharp failure

**Statement.** If only one swap is banned, there is no improvement for which both strong cores are single allocations and the owner is strictly worse off. So the failures of RI-best for n ≥ 5 always involve a core with two elements.

**Evidence.** It is true for n = 3 and 4, by exhaustive search (`exhaust.cpp`, last column). The author's random search, not published here, found no exception in about 1.1 million random profiles at n = 5 and 619,000 at n = 6. The referee's found none in 300,000 and 20,000. Random search is weak evidence.

The proof of Theorem 3 lists the core explicitly, so an argument by cases looks possible. It was not attempted seriously.

## Question 3. How many cycles must be banned before RI can survive?

At n = 4 every nonempty ban of at most 4 cycles breaks strong RI. This is a computation: the referee's `exh.cpp` covers all $`2^{20}`$ bans, and `checks/small_bans.py` finds an explicit failure for each of the 6,195 small ones. The bound 4 is best possible. The hub family and the ban of one arc each ban 5 cycles at n = 4, and both keep strong RI by Theorem 2.

For n ≥ 4 we can only prove that bans of at most n − 2 cycles fail (corollary to Theorem 4). We make no claim about the right number for n ≥ 5.

## Observations with no conjecture attached

* At n = 4 strong RI is equivalent to "no profile has two core allocations" (all 44,832 classes, `exhaust_all.cpp`). At n = 5 the second does not imply the first (last entry of `checks/certificates.json`; `check_certs.py` tests only that RI fails there. That no profile has two core allocations was counted separately by a second referee: only 3,125 profiles matter, 3,121 have one core allocation and 4 have none). At n = 6 the converse fails too, by a search and a hand argument that are not published here. So no general equivalence should be conjectured.
* No pattern is claimed for RI-best when several swaps are banned.
