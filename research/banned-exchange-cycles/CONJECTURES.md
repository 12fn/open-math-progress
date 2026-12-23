# Open questions

Everything here is **unproven** beyond the stated ranges. "Legal" cycles are the ones not banned. Strong RI means that neither the best nor the worst strong-core allotment of an agent falls when its object improves. The referees did not check the numbers below beyond the ranges in their reports ([first](audit-opus/AUDIT.md), [second](audit-opus-every-n/AUDIT.md)).

## Conjecture 1. Every arc usable

**Statement.** Let n ≥ 4, and let every ordered pair b→c lie in some legal cycle, of any length. Then strong RI holds if and only if nothing is banned or the legal cycles are exactly those through one fixed agent.

This is our conjecture, not one of Biró, Klijn, Klimentova and Viana. **It is open for n ≥ 8.**

**Evidence.** It is true for n = 4, 5, 6, over all sets of banned cycles ($`2^{20}`$, $`2^{84}`$ and $`2^{409}`$ of them). The "only if" is a refutation by a SAT solver, replayed by a separate checker: `python3 check_usable.py 6 CADICAL` in `checks/`, and the same with 4 and 5. "If" is Theorem 2 of [proof.md](proof.md). If "of any length" is replaced by "of length 2 or 3", it is Theorem 4 there, for every n ≥ 4. At n = 6 long cycles already have room to behave differently, and they do not.

It is also true for n = 7, by a longer computation of the same kind: `python3 check7.py CADICAL` in `checks-every-n/`. For every n ≥ 4 it is proved in these cases ([every-n.md](every-n.md)):

* every arc lies in a legal cycle of length 2, 3 or 4 (Theorem 5);
* some agent has all its swaps legal (Theorem 9);
* the graph of legal swaps is connected and contains a cycle of length 4 (Theorem 20).

**What is missing.** By Theorem 9 the conjecture is equivalent to: *if every arc is usable and strong RI holds, then some agent has all its swaps legal.* For this it would be enough to show that (1) the graph of legal swaps is connected, and (2) if it is, has no cycle of length 4 and no three agents have all five cycles among them legal, then one agent is adjacent to all others. For (2), Statement 13 or Statement 17 of [every-n.md](every-n.md) would be enough.

**Where the attempts broke.**

1. *Short rules.* Rule X (two cycles meeting in two agents), its extension to more common segments in opposite cyclic order, and rule M (even rings) are enough for n = 4 and 5. At n = 6 the family whose legal cycles are exactly {05241, 13524, 015342, 021453, 023154, 032514, 043125} obeys all of them. So another rule is needed. (Later rules, among them T′ and SC in [every-n.md](every-n.md), and rules found by computer settle n = 6 and 7. We still have no list of rules that is enough for every n.)
2. *Smallest union.* To show that some swap is legal, one can take two cycles with the smallest union. This ends in a configuration like a hub, and not in a contradiction.
3. *Deleting an agent.* Induction needs an agent whose deletion leaves every arc usable. We could not prove that one exists.
4. *Local hubs.* Let the swap (bc) be banned, and let D contain b→c and E contain c→b, both legal. We hoped that the legal cycles inside D ∪ E share an agent. This is false: the ring D = 0123, E = 0321 with the legal swaps (03), (12), (23) is an exception. (Found with search code that is not published here.) So arcs outside D ∪ E must be used.
5. *Smallest counterexample.* In a counterexample with the fewest agents, every agent v dominates an arc: some arc a→b with a, b ≠ v lies only in legal cycles that pass v (Theorem 8). We could not turn this into a contradiction.

### Smaller statements that would help

Everything in this subsection is **unproven** unless it says otherwise. In the table, "Solver" means: a SAT solver refuted the negation from rules that every family with RI-worst obeys. The rules were found by listing explicit cores, but these refutations were neither certified nor replayed by a second program. "Usable" means: lies in some legal cycle. x~y means that the swap (xy) is legal. The names C2 to C12 are only labels. C2 is not Conjecture 2 below.

| | Statement (RI-worst never fails) | Evidence |
|---|---|---|
| C1 | If every arc is usable, nothing is banned or we have a hub family. This is Conjecture 1 with RI-worst in place of strong RI. By Theorem 9 it is enough that some agent has all its swaps legal. | n = 4, 5, 6: certified (`checks/check_usable.py`). n = 7: certified (`checks-every-n/check7.py`). |
| C2 (cover) | If every agent v has a partner w with v→w and w→v both usable, some swap is legal. | Solver, n = 4, 5, 6: all matchings, stars, paths and rings tested. False as soon as one agent has no partner (n = 5, 6). |
| C3 (W) | If 0~1 and all arcs between {0,1} and the other agents are usable, then every z has 0~z or 1~z; if only one of them, both 3-cycles on 0, 1, z are legal. | Solver, n = 4 to 7. For n = 4, 5, 6 all 4(n−2) arcs are needed. |
| C4 (cut) | If the agents are split into A and B with at least two agents each and all arcs between A and B are usable, some swap between A and B is legal. | Solver, n = 4, 5, 6. False for a single agent in A (n = 5, 6). |
| C5 (chord) | If 0~1, 0~y, y~z and all arcs are usable, then z~0 or z~1. This is Statement 13 of [every-n.md](every-n.md). By Theorem 20 there only graphs of legal swaps without 4-cycles are open. | Solver, n = 4, 5, 6. Five usable arcs among the four agents are enough. For every n an analysis of single witnesses (exact search, not certified, program not published here) leaves two families on the four agents: only the swaps of the path 1–0–2–3 are legal, or only those and (12). |
| C6 (twins) | Let (01) be banned and every other arc at 0 and at 1 usable. Then some legal cycle contains exactly one of 0 and 1. | Solver, n = 4, 5, 6. Few arcs are enough: 2, 2, 4 for n = 4, 5, 6. |
| C7 | Let every legal cycle through 1 pass 0 and let all arcs at 0 and 1 except 01, 10 be usable. Then some swap at 0 is legal. | Solver, n = 4, 5, 6. If *all* legal cycles pass 0, this is part of Theorem 7 in [every-n.md](every-n.md). |
| C8 | If at most n − 4 arcs are not usable, the legal cycles are all cycles of the usable digraph, or all of those through one agent. | Solver, n = 5, 6 (for the largest exotic families found). With n − 3 missing arcs there are exceptions for n = 4, 5, 6. |
| C9 (cherries) | If x~p~y and all arcs are usable, (pxy) and (pyx) are legal. Statement 17 of [every-n.md](every-n.md). | Follows from C1, so true for n = 4 to 7. At n = 4 at least six usable arcs are needed besides the four of the two swaps, and arcs at the fourth agent are among them. |
| C10 (full sets) | If all cycles on a set M of at least three agents are legal, M is not everything, and all arcs are usable, RI-worst fails. | Follows from C1, so true for n = 4 to 7. Proved if some legal cycle contains x→r→y with x, y ∈ M, r ∉ M (Lemma 15). |
| C11 (star swap) | If all arcs *at one agent* are usable, some swap is legal. | Solver, n = 4, 5, 6. All 2(n − 1) arcs are needed for n = 5, 6. That agent itself need not have a swap (n = 5). |
| C12 (good agent) | If no swap is legal, some agent h has no partner w for which h→w and w→h are both usable. | Solver, n = 4, 5, 6. |

**C2 and C3 imply C1.** By C2 some swap is legal, and by C3 every agent then has a legal swap. Take an arc u→v and some w~u. If w = v, the arc lies in a swap. Otherwise C3 for {u,w} and z = v gives u~v, or only w~v and then both 3-cycles on u, v, w. So every arc lies in a legal cycle of length 2 or 3, and Theorem 4 of [proof.md](proof.md) applies.

**Which rules are needed.** For n = 4, 5, 6, C2 follows from rules that compare two single cycles. C3 needs rules for two allocations with several cycles when n = 5 or 6, and it needs rules with all n agents: rules on fewer agents do not give it at n = 6 or 7.

### Facts about four agents for every n (computed, not certified)

Suppose RI-worst never fails and every arc is usable. A legal cycle through an arc between k chosen agents passes the other agents in at most k excursions, and each excursion can be replaced by a single agent. So for fixed k a finite search covers every n. The search uses the exact test in `checks-every-n/ri.py`, with programs that are not published here. Its answers were neither certified nor replayed.

* Let 1~0~2~3 for four different agents. Then there are only four possibilities for the legal cycles on these four agents: all cycles; only the three swaps of the path; these and (03); these and (12).
* Let 1~0~2~3, 3≁0, 3≁1. Then no legal 3-cycle contains two non-adjacent agents of the four and any fifth agent. If a fifth agent is adjacent to 1 and 0, 1, 2, 3 have only the swaps of the path, the five agents have no legal cycles except swaps.
* So Statement 13 would follow if longer cycles through the arc 0→3 could be excluded in the same way. The witnesses can then share several separate pieces, and the search is no longer finite.

### False statements that looked plausible

Each was refuted by an example found by computer. The search programs are not published here, and the referee did not check these examples.

* "Without legal swaps, all legal cycles in C ∪ D share an agent." False at n = 5: 012, 034, 123, 0312, 01234.
* "Without legal swaps, every legal cycle has an agent with no partner." True for n = 4, 5, false at n = 6.
* "If 0~1 and 0→2, 1→2 are usable, some legal cycle uses 0→2 without 1 or 1→2 without 0." True for n = 4, 5, false at n = 6.
* "If no other legal cycle in C ∪ D passes p, all legal cycles in C ∪ D share an agent." False at n = 5: 01234, 04321, 12, 23, 34 with p = 0.
* "All arcs that a strongly connected maximal legal-free digraph misses share a tail or a head." False.
* "Without legal swaps, if 0→1 and 1→0 are usable, all legal cycles share an agent." False at n = 6.
* "Without legal swaps, if v has a partner w for which v→w and w→v lie in legal cycles C and D with C ∪ D minimal, all legal cycles in C ∪ D share an agent." False at n = 7.
* "Let x→v→y be in a legal A and z→v→x in a legal B. Then some legal cycle in A ∪ B has z→v→y." This is Proposition 10 if some p has swaps with everybody. Without p it is false: A = 01742, B = 0237651 with the loops 1765, 2374.
* "Every arc at v dominated by v: the relation is transitive." False at n = 4, 5.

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
