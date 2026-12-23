# Open questions

Everything here is **unproven** beyond the stated ranges. "Legal" cycles are the ones not banned. Strong RI means that neither the best nor the worst strong-core allotment of an agent falls when its object improves. The referees did not check the numbers below beyond the ranges in their reports ([first](audit-opus/AUDIT.md), [second](audit-opus-every-n/AUDIT.md), [third](audit-opus-every-n-2/AUDIT.md)).

## Conjecture 1. Every arc usable

**Statement.** Let n ≥ 4, and let every ordered pair b→c lie in some legal cycle, of any length. Then strong RI holds if and only if nothing is banned or the legal cycles are exactly those through one fixed agent.

This is our conjecture, not one of Biró, Klijn, Klimentova and Viana. **It is open for n ≥ 8.**

**Evidence.** It is true for n = 4, 5, 6, over all sets of banned cycles ($`2^{20}`$, $`2^{84}`$ and $`2^{409}`$ of them). The "only if" is a refutation by a SAT solver, replayed by a separate checker: `python3 check_usable.py 6 CADICAL` in `checks/`, and the same with 4 and 5. "If" is Theorem 2 of [proof.md](proof.md). If "of any length" is replaced by "of length 2 or 3", it is Theorem 4 there, for every n ≥ 4. At n = 6 long cycles already have room to behave differently, and they do not.

It is also true for n = 7, by a longer computation of the same kind: `python3 check7.py CADICAL` in `checks-every-n/`. For every n ≥ 4 it is proved in these cases ([every-n.md](every-n.md)):

* every arc lies in a legal cycle of length at most 6 (Theorem 33, computer-assisted; Theorem 5 is the part up to length 4);
* some agent has all its swaps legal (Theorem 9);
* the graph of legal swaps is connected and contains a cycle of length 4 (Theorem 20).

**What a counterexample needs.** At least 8 agents, and an arc that lies only in legal cycles of length 7 or more (Corollary 34).

**What is missing.** By Theorem 9 the conjecture is equivalent to: *if every arc is usable and strong RI holds, then some agent has all its swaps legal.* For this it would be enough to show that (1) the graph of legal swaps is connected, and (2) if it is, has no cycle of length 4 and no three agents have all five cycles among them legal, then one agent is adjacent to all others. Step (1) is proved if every arc lies in a legal cycle of length at most 6 (Corollary 35). For (2), Statement 13 or Statement 17 of [every-n.md](every-n.md) would be enough.

**Where the attempts broke.**

1. *Short rules.* Rule X (two cycles meeting in two agents), its extension to more common segments in opposite cyclic order, and rule M (even rings) are enough for n = 4 and 5. At n = 6 the family whose legal cycles are exactly {05241, 13524, 015342, 021453, 023154, 032514, 043125} obeys all of them. So another rule is needed. (Later rules, among them T′ and SC in [every-n.md](every-n.md), and rules found by computer settle n = 6 and 7. We still have no list of rules that is enough for every n.)
2. *Smallest union.* To show that some swap is legal, one can take two cycles with the smallest union. This ends in a configuration like a hub, and not in a contradiction.
3. *Deleting an agent.* Induction needs an agent whose deletion leaves every arc usable. We could not prove that one exists.
4. *Local hubs.* Let the swap (bc) be banned, and let D contain b→c and E contain c→b, both legal. We hoped that the legal cycles inside D ∪ E share an agent. This is false: the ring D = 0123, E = 0321 with the legal swaps (03), (12), (23) is an exception. (Found with search code that is not published here.) So arcs outside D ∪ E must be used.
5. *Smallest counterexample.* In a counterexample with the fewest agents, every agent v dominates an arc: some arc a→b with a, b ≠ v lies only in legal cycles that pass v (Theorem 8). We could not turn this into a contradiction.

### Smaller statements that would help

Everything in this subsection is **unproven** unless it says otherwise. In the table, "Solver" means: a SAT solver refuted the negation from rules that every family with RI-worst obeys. The rules were found by listing explicit cores, but these refutations were neither certified nor replayed by a second program. "Usable" means: lies in some legal cycle. x~y means that the swap (xy) is legal. The names C2 to C12 are only labels. C2 is not Conjecture 2 below. **C2, C11 and C12 are false for n = 7**; they are kept because they are true for smaller n and looked like the natural route to a proof.

| | Statement (RI-worst never fails) | Evidence |
|---|---|---|
| C1 | If every arc is usable, nothing is banned or we have a hub family. This is Conjecture 1 with RI-worst in place of strong RI. By Theorem 9 it is enough that some agent has all its swaps legal. | n = 4, 5, 6: certified (`checks/check_usable.py`). n = 7: certified (`checks-every-n/check7.py`). |
| C2 (cover), **false at n = 7** | If every agent v has a partner w with v→w and w→v both usable, some swap is legal. | False at n = 7: first family [below](#two-families-with-seven-agents). Solver, n = 4, 5, 6: true for all matchings, stars, paths and rings tested. Also false as soon as one agent has no partner (n = 5, 6). |
| C3 (W) | If 0~1 and all arcs between {0,1} and the other agents are usable, then every z has 0~z or 1~z; if only one of them, both 3-cycles on 0, 1, z are legal. | Solver, n = 4 to 7. For n = 4, 5, 6 all 4(n−2) arcs are needed. |
| C4 (cut) | If the agents are split into A and B with at least two agents each and all arcs between A and B are usable, some swap between A and B is legal. | Solver, n = 4, 5, 6. False for a single agent in A (n = 5, 6). |
| C5 (chord) | If 0~1, 0~y, y~z and all arcs are usable, then z~0 or z~1. This is Statement 13 of [every-n.md](every-n.md). By Theorem 20 there only graphs of legal swaps without 4-cycles are open. | Solver, n = 4, 5, 6. Five usable arcs among the four agents are enough. For every n an analysis of single witnesses (exact search, not certified, program not published here) leaves two families on the four agents: only the swaps of the path 1–0–2–3 are legal, or only those and (12). |
| C6 (twins) | Let (01) be banned and every other arc at 0 and at 1 usable. Then some legal cycle contains exactly one of 0 and 1. | Solver, n = 4, 5, 6. Few arcs are enough: 2, 2, 4 for n = 4, 5, 6. |
| C7 | Let every legal cycle through 1 pass 0 and let all arcs at 0 and 1 except 01, 10 be usable. Then some swap at 0 is legal. | Solver, n = 4, 5, 6. If *all* legal cycles pass 0, this is part of Theorem 7 in [every-n.md](every-n.md). |
| C8 | If at most n − 4 arcs are not usable, the legal cycles are all cycles of the usable digraph, or all of those through one agent. | Solver, n = 5, 6 (for the largest exotic families found), later confirmed again for n = 4, 5, 6. With n − 3 missing arcs there are exceptions for n = 4, 5, 6. |
| C9 (cherries) | If x~p~y and all arcs are usable, (pxy) and (pyx) are legal. Statement 17 of [every-n.md](every-n.md). | Follows from C1, so true for n = 4 to 7. At n = 4 at least six usable arcs are needed besides the four of the two swaps, and arcs at the fourth agent are among them. |
| C10 (full sets) | If all cycles on a set M of at least three agents are legal, M is not everything, and all arcs are usable, RI-worst fails. | Follows from C1, so true for n = 4 to 7. Proved if some legal cycle contains x→r→y with x, y ∈ M, r ∉ M (Lemma 15). |
| C11 (star swap), **false at n = 7** | If all arcs *at one agent* are usable, some swap is legal. | False at n = 7: second family [below](#two-families-with-seven-agents). Solver, n = 4, 5, 6: true. All 2(n − 1) arcs are needed for n = 5, 6. That agent itself need not have a swap (n = 5). |
| C12 (good agent), **false at n = 7** | If no swap is legal, some agent h has no partner w for which h→w and w→h are both usable. | False at n = 7: first family [below](#two-families-with-seven-agents). Solver, n = 4, 5, 6: true. |

**C2 and C3 together imply C1 for the same n, but C2 is false at n = 7.** So this no longer helps for n ≥ 7. It is kept to show why C2 mattered. By C2 some swap is legal, and by C3 every agent then has a legal swap. Take an arc u→v and some w~u. If w = v, the arc lies in a swap. Otherwise C3 for {u,w} and z = v gives u~v, or only w~v and then both 3-cycles on u, v, w. So every arc lies in a legal cycle of length 2 or 3, and Theorem 4 of [proof.md](proof.md) applies.

**Which rules are needed.** For n = 4, 5, 6, C2 follows from rules that compare two single cycles. C3 needs rules for two allocations with several cycles when n = 5 or 6, and it needs rules with all n agents: rules on fewer agents do not give it at n = 6 or 7.

### Two families with seven agents

In both families no swap is legal and RI-worst never fails. They are no counterexamples to Conjecture 1, because some arcs lie in no legal cycle.

* **First family, 23 legal cycles:** 012, 05312, 0123456, 0531642, 0164532 and all their rotations (add the same number to every agent, modulo 7). 21 of the 42 arcs are usable. Every agent has exactly two partners w for which both arcs are usable. This contradicts C2 and C12.
* **Second family, 49 legal cycles** (listed in `checks-every-n/families7.py`): 23 of the 42 arcs are usable, among them all twelve arcs at agent 0. This contradicts C11.

**Who checks this.** `python3 families7.py CADICAL` in `checks-every-n/` tests both families from the definition of the strong core. A solver refutes every possible failure, and the refutations are replayed by a separate small program. The same program shows that no core is empty, and that a failure appears when one cycle is left out. The referee tested both families with [`exact.py`](audit-opus-every-n-2/exact.py), and the first one also without a solver, over all 268,435,456 preference profiles, with [`z7full.cpp`](audit-opus-every-n-2/z7full.cpp).

### Families without a legal swap

Step (1) above has two halves: some swap is legal, and then the graph of legal swaps is connected. The statements here are about the first half. They are newer than the table above, and the referee did not check them, except where it is said. "Exact" means: a given family was tested completely from the definition of the core with a solver, and the answers were not replayed. A pair {x,y} is *two-way* if x→y and y→x are both usable. Symmetries are written as products of cyclic permutations. K⁺ is the last line of the table. The programs are not published here, except `families7.py`.

| | Statement (RI-worst never fails) | Evidence |
|---|---|---|
| D1 | If no swap is legal, some arc is unusable. | Proved if every arc lies in a legal cycle of length at most 6 (Corollary 35). Follows from C1 for n = 4 to 7. For n = 8 a solver refuted the negation for families that are symmetric under one of: (01234567), (0123456), (0123)(4567), (012)(345), (0123), (012345), (012345)(67), (01)(23)(45)(67), (01)(23)(45), and all groups of order 8 that act regularly; for n = 9 under (01234567). Those runs also used rule K⁺, which is not proved. The five symmetries for n = 8 in D2 were done without it. |
| D2 | D1 follows from rule N⁺ alone. | Solver, n = 4, 5, 6. With a symmetry also for n = 7: (0123456), (012345), (01234), (0123), (012)(345), (01)(23)(45); and for n = 8: (01234567), (0123456), (0123)(4567), (012345), (01234)(567). The run for n = 7 without symmetry was not finished. If D2 is true, D1 is a purely combinatorial statement about one exchange rule that is proved for every n. |
| D3 (transversal) | In the situation of Lemma 36 of [every-n.md](every-n.md) (S = N − {u,v} contains no legal cycle, no swap is legal, all arcs between u and S are usable) every legal cycle passes v. | Solver, n = 5, 6, 7. For n = 5, 6 all 2(n − 2) arcs are needed. |
| D4 (potential) | If no swap is legal, there is an antisymmetric function φ on the arcs whose sum is positive on every legal cycle. Equivalently, no closed oriented surface can be tiled by legal cycles. | Solver, n = 4, 5, 6. |
| D5 | If no swap is legal and the shortest legal cycle has length g ≥ 4, then the arcs between its agents are not all usable. | Solver, n = 5 (g = 4), n = 6 (g = 4, 5), n = 7 (g = 4, 5). For g = n it is a case of Theorem 7. For n = 5, 6 one suitable arc is contradictory by itself. At n = 7, g = 4 two arcs are needed (0→2 and 1→0). It would show that every family without legal swaps and with all arcs usable has a legal cycle of length 3. |
| D6 | The least possible number of unusable arcs in a family without legal swaps is positive, but it does not grow with n. | Least number for n = 4, 5, 6, 7: 5, 4, 5, 6 (solver). The insertion family below has 21 unusable arcs for n = 7, 8, 9, 10. |
| D7 (domination) | Let no swap be legal, and let every legal cycle through a→b pass v. Then not all arcs at a, b and v are usable. By Lemma 38 this would prove D1 for every n. | True for n ≤ 7 (solver), but only because without a legal swap two agents with all arcs usable are impossible there. With a symmetry that permutes other agents, all arcs at two of the three agents were refuted for n = 8 (four groups) and n = 9 (one group). This says little, see "False statements" below. A better test: among the subfamilies of the insertion family that use the same arcs, no agent v with all arcs usable lies on all legal cycles through an arc a→b, for n = 8 to 11 (rules N⁺ and K only). A search over all families for n = 10 with the symmetry (0123456) ended without an answer after 42 minutes. |
| K⁺ | Let L and D be legal, v a common agent at which both the in-arcs and the out-arcs differ, a ≠ v a common agent with L(a) ≠ D(a). Then some legal cycle in (L ∪ D) − {a→L(a)} does not contain the whole passage of D through v (the arc into v, then the arc out of v). | No counterexample for unions with at most 7 agents. Not proved. The searches with a symmetry for n ≥ 8 used it for larger unions, so what they refuted depends on it. |

**The insertion family** (exact for n = 7, 8, 9, 10; the referee repeated n = 8 and 9). Take the first family above on the agents 0,…,6 and put any simple path on the other agents into the arc 3→2 of 0164532 and into the same arc of its rotations. (With the arc 2→0 instead, RI-worst fails at n = 8.) The result has no legal swap, and exactly 14 pairs are not two-way, for all four n. So, as far as computed, a family without legal swaps can leave only a constant number of arcs unusable, and an argument that counts unusable arcs against n cannot work.

**Agents with all arcs usable, no legal swap.** One such agent is impossible for n ≤ 6 (this is C11). For n = 7 a family with such an agent has at most 8 two-way pairs. For n = 8 three such agents with the symmetry that permutes them are impossible (solver).

**Number of two-way pairs without a legal swap** (solver): at most 1 for n = 4 and 6 for n = 5; at least 15 are possible for n = 7, at least 16 for n = 8 and 22 for n = 9 (found with a symmetry, not tested again exactly).

**Why there may be no local proof.**

* No contradiction can be found on a fixed finite piece T of the graph of legal swaps if every arc between agents of T is only required to have *some* witness. For all trees tried with up to 6 agents (paths, stars, forks), "the swaps of T are the only legal cycles inside T" survives rules X, T′, R, N⁺, K, M and P\*, with a witness for each arc that is consistent by itself. The witnesses were not required to be consistent with each other.
* If witnesses may have any length (an excursion of arbitrary length counts as one place), many types survive at the root of the tree: 4 to 11 for L = 4 without swaps, 31 to 69 for L = 5, about 250 to 550 for L = 6. With witnesses of length at most L the numbers are 0, 1, 6, 72 for L = 4, 5, 6, 7 at the best arc. So the method of Theorem 33 gets much harder at length 7.

### Facts about four agents for every n (computed, not certified)

Suppose RI-worst never fails and every arc is usable. A legal cycle through an arc between k chosen agents passes the other agents in at most k excursions, and each excursion can be replaced by a single agent. So for fixed k a finite search covers every n. The search uses the exact test in `checks-every-n/ri.py`, with programs that are not published here. Its answers were neither certified nor replayed.

* Let 1~0~2~3 for four different agents. Then there are only four possibilities for the legal cycles on these four agents: all cycles; only the three swaps of the path; these and (03); these and (12).
* Let 1~0~2~3, 3≁0, 3≁1. Then no legal 3-cycle contains two non-adjacent agents of the four and any fifth agent. If a fifth agent is adjacent to 1 and 0, 1, 2, 3 have only the swaps of the path, the five agents have no legal cycles except swaps.
* So Statement 13 would follow if longer cycles through the arc 0→3 could be excluded in the same way. The witnesses can then share several separate pieces, and the search is no longer finite.

### False statements that looked plausible

Each was refuted by an example found by computer. The search programs are not published here, and the referees did not check these examples, except where it is said.

* "Without legal swaps, all legal cycles in C ∪ D share an agent." False at n = 5: 012, 034, 123, 0312, 01234.
* "Without legal swaps, every legal cycle has an agent with no partner." True for n = 4, 5, false at n = 6.
* "If 0~1 and 0→2, 1→2 are usable, some legal cycle uses 0→2 without 1 or 1→2 without 0." True for n = 4, 5, false at n = 6.
* "If no other legal cycle in C ∪ D passes p, all legal cycles in C ∪ D share an agent." False at n = 5: 01234, 04321, 12, 23, 34 with p = 0.
* "All arcs that a strongly connected maximal legal-free digraph misses share a tail or a head." False.
* "Without legal swaps, if 0→1 and 1→0 are usable, all legal cycles share an agent." False at n = 6.
* "Without legal swaps, if v has a partner w for which v→w and w→v lie in legal cycles C and D with C ∪ D minimal, all legal cycles in C ∪ D share an agent." False at n = 7.
* "Let x→v→y be in a legal A and z→v→x in a legal B. Then some legal cycle in A ∪ B has z→v→y." This is Proposition 10 if some p has swaps with everybody. Without p it is false: A = 01742, B = 0237651 with the loops 1765, 2374.
* "Every arc at v dominated by v: the relation is transitive." False at n = 4, 5.
* "D1 follows from rule K alone." True for n = 4, 5, 6 (solver), false for n = 7. All rotations modulo 7 of 041 0421 0521 0413 0431 04132 04213 02153 05213 05321 04215 04521 05241 05421 052143 form a family with 105 cycles, no swap, all 42 arcs usable, and all 9,464 instances of rule K hold. The family violates rule N⁺, so RI-worst fails for it.
* "D7 needs only that all arcs at a and b are usable." False at n = 9: in the insertion family agents 7 and 8 have all arcs usable, and agent 0 lies on every legal cycle through 7→8. "D7 needs only that all arcs at v are usable" is false at n = 7 (solver, proved rules only).
* "Families without failure are closed under contraction of an arc." False, see section 8.5 of [every-n.md](every-n.md). The referee confirmed this example.
* "If C is legal and contains a→b→c, no swap is legal, and c→a is usable, then (abc) is legal." True for n = 4, false for n = 5, 6. Also false at n = 7 when all legal cycles have length at least 4.
* "A family without legal swaps has at least n − 1 unusable arcs." This is true for n = 4 to 7 (solver), but it must fail for n ≥ 23 if the insertion family is harmless for every n.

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
