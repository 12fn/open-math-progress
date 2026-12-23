# Proofs for every number of agents

> **Sections 1 to 7.** *Written by an AI agent (Claude), read line by line by one other AI agent ([report](audit-opus-every-n/AUDIT.md)), whose corrections have been applied. Section 6.1 came from that referee and was read once more by the coordinating AI session and by the one that built this page. No human has read any of this, and it is not in Lean. A separate AI session on our other machine (also Claude) re-derived every proof by hand, tested the rules and lemmas with its own programs, and confirmed the case n = 7 with a different program that trusts the SAT solver.*
>
> **Sections 8 to 10** (Theorem 33, Rule K, Lemmas 26 to 38) are newer. *Written by an AI agent (Claude), read line by line by one fresh AI referee (Claude), who also checked the certificates again with its own program ([report](audit-opus-every-n-2/AUDIT.md)). Its corrections have been applied. A separate AI session on our other machine (also Claude) re-derived every proof by hand and checked the certificates with its own programs. No human has read it, and it is not in Lean.*
>
> *What programs check: the rule applications in Theorem 5 (`checks-every-n/check_tree4.py`), rule SC on small cases (`check_sc.py`), two small cases of section 6 by exact search without a certificate (`check_full3.py`, `check_squares.py`), and random configurations for Proposition 10 (`test_prop10.py`). Theorem 8 also uses the computations for n = 4, 5, 6. Section 7 is a computation with a checked certificate. Theorem 33 is a computer-assisted proof: a one-page argument by hand and three certificates (`check_tree6.py`), one use of the computation for n = 6, and Theorem 4. Everything else rests on the hand proofs below.*

Definitions are those of [proof.md](proof.md): agents 0,…,n−1, strict preferences, a set of banned trading cycles, the other cycles *legal*, the strong core, strong RI, the *hub family* (the legal cycles are exactly those through one fixed agent). That strong RI holds if nothing is banned is due to Biró, Klijn, Klimentova and Viana. That it holds for the hub family is known in substance, from Takamiya (2003) and Ehlers (2026); see [PRIOR_WORK.md](PRIOR_WORK.md). Theorems 1 to 4 and rule M are in that file; the numbers here start with 5. "Conjecture 1" is in [CONJECTURES.md](CONJECTURES.md). "RI-worst never fails" is the hypothesis that for every improvement with both cores nonempty the worst allotment of the owner does not fall. A cycle is written as a string of agents: 0123 is 0→1→2→3→0.

## 1. Rules for two legal cycles

Let C and D be different legal cycles with at least one common agent. A **common segment** is a maximal path that lies on both, possibly a single agent. At its last agent the two cycles leave by different arcs, and at its first agent they arrive by different arcs. If s and t are different common segments, the **hybrid** ⟨s,t⟩ follows C from s to t and then D from t to s. In the rules below it never visits an agent twice. Assume that RI-worst never fails.

**Rule X.** C and D have exactly two common segments s and t, and at least one of them is a single agent. Then ⟨s,t⟩ and ⟨t,s⟩ are legal.

**Rule T′.** C and D have exactly three common segments, in the order a, b, c on C and in the opposite order a, c, b on D. If a or c is a single agent, then ⟨a,b⟩ or ⟨b,c⟩ is legal. (The names may be rotated. So if at least two of the segments are single agents, at least two of ⟨a,b⟩, ⟨b,c⟩, ⟨c,a⟩ are legal.)

**Rule R.** C and D have exactly four common segments, in the order a, b, c, d on C and a, d, c, b on D, and at least one of them is a single agent. Then ⟨a,b⟩ or ⟨c,d⟩ is legal, and ⟨b,c⟩ or ⟨d,a⟩ is legal.

When the segments are single agents, X and the first form of T′ are in [proof.md](proof.md) (rules X and T).

*Proof.* In all three markets below, every agent accepts only its successors on C and on D. So the last agent of a common segment accepts two objects and every other agent one, an acceptable cycle that meets a common segment contains all of it, and an acceptable cycle is determined by the choices "along C" or "along D" at the segments it visits. An agent with one acceptable object is never worse off on an acceptable cycle K than in an allocation z. If nobody on K is strictly better off than in z, all arcs of K are used in z. Hence
*K blocks z if and only if K is not part of z and at every segment on K the last agent likes its arc on K at least as much as what it has in z.* Below, "a gets b" means that the last agent of the segment a leaves towards the segment b.

Each time we take a segment a that is a single agent, and we compare two markets. In the first one the agent before a on D does not accept a. Then D and all cycles that arrive at a along D disappear. In the second one it does. This is an improvement for a, and we show that the core goes from {C} to a set containing D, where a gets its second choice. So a's worst core allotment falls, a contradiction.

*X.* Let t be the other segment, and suppose first that the single agent is s and that ⟨s,t⟩ is banned. Let s prefer C and t prefer D. The acceptable legal cycles are C, D and possibly H′ = ⟨t,s⟩. In H′ both segments have their second choices, so it blocks neither C nor D. C does not block D (t would be worse off). So D is in the core of the second market. In the first market only C and possibly H′ remain, C blocks H′ and no trade, and the core is {C}.
If the single agent is t, exchange C and D: ⟨s,t⟩ follows D from t to s and C from s to t, so the same argument applies to it. As s and t play the same part, ⟨t,s⟩ is legal too.

*T′.* The acceptable cycles are C, D and the three hybrids. Suppose ⟨a,b⟩ and ⟨b,c⟩ are banned and a is a single agent. Let a prefer C (a gets b), and let b and c prefer D (b gets a, c gets b). The only other possible legal cycle is ⟨c,a⟩, where c gets a and a gets c, both second choices. It blocks neither C nor D. C does not block D. So D is in the core of the second market. In the first market C and possibly ⟨c,a⟩ remain, and C blocks ⟨c,a⟩ and no trade. The core is {C}.
If c is the single agent, exchange C and D. The order on D is c, b, a, and the hybrids that follow D from c to b and from b to a are ⟨b,c⟩ and ⟨a,b⟩.

*R.* The acceptable cycles are C, D and the four hybrids ⟨a,b⟩, ⟨b,c⟩, ⟨c,d⟩, ⟨d,a⟩: a cycle that is not C or D changes from C to D at some segment, and then goes back along D to the segment from which it came. Suppose ⟨a,b⟩ and ⟨c,d⟩ are banned. Let a and c prefer C, and b and d prefer D. If a is a single agent, then in the second market: C does not block D (b would be worse off). ⟨b,c⟩ does not block D (b gets c instead of a). ⟨d,a⟩ does not block D (d gets a instead of c). So D is in the core.
In the first market the cycles C and possibly ⟨b,c⟩ and ⟨d,a⟩ remain. ⟨b,c⟩ gives c its second choice and ⟨d,a⟩ gives a its second choice, so neither blocks C. C blocks no trade and every allocation made of ⟨b,c⟩ and ⟨d,a⟩: b and d have the same object, a and c have the better one, and at least one of them strictly. The core is {C}.
The roles of a and c are the same. If b or d is a single agent, exchange C and D: on D the order is b, a, d, c. The other statement follows by rotating the names. ∎

**Rule N⁺.** Let i be a common agent at which both the in-arcs and the out-arcs of C and D differ, and let p ≠ i be a common agent at which the out-arcs differ. Then some legal cycle K ⊂ C ∪ D, K ≠ D, does not use the arc from p along C.

*Proof.* Everybody accepts the successors on C and D. Agent p prefers D, all others prefer C. Suppose there is no such K. In the full market a cycle K that blocks D cannot make p worse off, so it does not use the arc from p along C, and K ≠ D. There is none, so D is in the core. Now let the agent before i on D not accept i. Then D is gone, so every remaining legal cycle K ⊂ C ∪ D uses the arc from p along C. Two such cycles are not disjoint, so an allocation has at most one cycle.
C blocks no trade and every K ≠ C: p has the same object, and all others the same or their first choice. So C is the only core allocation (K ≠ C does not block C: K leaves p along C, and every other agent of C has its first choice on C, so a blocking K would follow C all the way and be equal to C). When i becomes acceptable again, its worst core allotment falls from its successor on C to its successor on D or lower. ∎

Rule N⁺ is not used in Theorem 5. It is used in section 8 and in the certificates of Theorem 33. It has no condition on the number or the order of the common segments.

## 2. Theorem 5: every arc in a legal cycle of length at most 4

**Theorem 5.** Let n ≥ 4 and suppose that for every ordered pair (b,c) some legal cycle of length 2, 3 or 4 contains the arc b→c. Then strong RI holds if and only if nothing is banned or the legal cycles are exactly the cycles through one fixed agent. In all other cases RI-worst fails.

This is contained in Theorem 33 (section 9), which allows length 6. It is kept because its proof can be read by hand.

*Proof.* "If" is Theorem 2 of [proof.md](proof.md). For "only if" assume that RI-worst never fails. If every arc lies in a legal cycle of length 2 or 3, the conclusion is Theorem 4 of [proof.md](proof.md). Suppose some arc does not. Name it 0→1. It lies in a legal cycle of length 4, which we name 0123. So

  (∗) 0123 is legal, and 01 and 01x are banned for every agent x.

We derive a contradiction from rules X, T′ and R. The proof is a tree with 11 nodes. At each node some cycles are known to be legal, and we look at one arc e between agents that already have names. By hypothesis some legal cycle of length 2, 3 or 4 contains e. We go through these *witnesses* in a fixed order: shorter ones first, and among those of equal length the ones with fewer agents without a name first. The digits 4, 5, 6 (or 5, 6 when 4 has a name) stand for arbitrary different agents that have no name yet. If n is small and there are none, the case is empty.
When a witness is treated, all witnesses that come before it, with every choice of the unnamed agents, may be assumed banned. If a witness *survives*, it is added to the legal cycles, its new agent gets a name, and the proof goes on at the node indicated. Otherwise the line shows why it is impossible.

How to read a line: "0213: 0213, 0123 ⇒ 013 or 023" says that if 0213 were legal, then by one of the rules 013 or 023 would be legal, and both are known to be banned (013 by (∗), 023 as an earlier witness). In a longer line the steps follow each other: in every step but the last exactly one alternative is not known to be banned, so it is legal.
"Known to be banned" means: banned by (∗), or an earlier witness at the same node or at a node above it. The last step of a line gives only banned cycles. Witnesses that are missing from a list are known to be banned (for example 201 = 012 at node 2).

**Node 1.** Legal: 0123. Arc 0→2.

* 02: 0123, 02 ⇒ 012.
* 021 survives: node 2.
* 023 survives: node 4.
* 024: 0123, 024 ⇒ 023.
* 0213: 0213, 0123 ⇒ 013 or 023.
* 0231: 0231, 0123 ⇒ 01 or 023.
* 0214: 0214, 0123 ⇒ 014 or 023.
* 0234: 0234, 0123 ⇒ 023.
* 0241: 0241, 0123 ⇒ 01 or 023.
* 0243: 0243, 0123 ⇒ 023.
* 0245: 0245, 0123 ⇒ 023.

**Node 2.** Legal: 0123, 021. Arc 2→0.

* 203: 032, 021 ⇒ 02.
* 204: 042, 021 ⇒ 02.
* 2013: 0123, 021 ⇒ 01 or 12; 0132, 12 ⇒ 012.
* 2031 survives: node 3.
* 2014: 0123, 021 ⇒ 01 or 12; 0142, 12 ⇒ 012.
* 2034: 0342, 021 ⇒ 02.
* 2041: 0412, 0123 ⇒ 012.
* 2043: 0432, 021 ⇒ 02.
* 2045: 0123, 021 ⇒ 01 or 023; 0452, 023 ⇒ 02.

**Node 3.** Legal: 0123, 021, 2031. Arc 1→3.

* 13: 0123, 13 ⇒ 013.
* 132: 0123, 021 ⇒ 01 or 023; 0312, 023 ⇒ 02 or 123; 132, 123 ⇒ 13 or 23; 0312, 23 ⇒ 032.
* 134: 0123, 021 ⇒ 01 or 023; 0312, 023 ⇒ 02 or 123; 134, 123 ⇒ 13.
* 1302: 0312, 0213 ⇒ 02 or 13.
* 1304: 0413, 0123 ⇒ 013.
* 1324: 0123, 021 ⇒ 01 or 12; 1324, 12 ⇒ 132.
* 1340: 0312, 0123 ⇒ 03 or 012; 0134, 03 ⇒ 013.
* 1342: 0123, 021 ⇒ 01 or 023; 0312, 023 ⇒ 02 or 123; 1342, 123 ⇒ 13 or 234; 0312, 234 ⇒ 0342; 0342, 021 ⇒ 02.
* 1345: 0123, 021 ⇒ 01 or 023; 0312, 023 ⇒ 02 or 123; 1345, 123 ⇒ 13.

**Node 4.** Legal: 0123, 023. Arc 0→3.

* 03 survives: node 5.
* 031: 023, 031 ⇒ 03.
* 032: 0123, 032 ⇒ 03 or 012.
* 034: 034, 023 ⇒ 03.
* 0312: 0312, 0123 ⇒ 03 or 012.
* 0321: 0321, 023 ⇒ 03 or 021.
* 0314: 0314, 023 ⇒ 03.
* 0324 survives: node 10.
* 0341: 0341, 023 ⇒ 03.
* 0342: 0342, 023 ⇒ 02 or 03.
* 0345: 0345, 023 ⇒ 03.

**Node 5.** Legal: 0123, 023, 03. Arc 3→1.

* 31: 0123, 13 ⇒ 013.
* 310 survives: node 6.
* 312 survives: node 7.
* 314: 0123, 143 ⇒ 123.
* 3102: 0231, 0123 ⇒ 01 or 123.
* 3120: 0312, 023 ⇒ 02 or 123.
* 3104: 0431, 03 ⇒ 031.
* 3124: 1243, 0123 ⇒ 123.
* 3140: 0314, 023 ⇒ 02314; 02314, 0123 ⇒ 014 or 123.
* 3142: 1423, 0123 ⇒ 123.
* 3145: 1453, 0123 ⇒ 123.

**Node 6.** Legal: 0123, 023, 03, 310. Arc 1→3.

* 132: 132, 031 ⇒ 13.
* 134: 134, 031 ⇒ 13.
* 1302: 0213, 0123 ⇒ 12 or 013; 023, 031 ⇒ 0231; 0231, 12 ⇒ 021.
* 1320: 0132, 0123 ⇒ 012 or 013.
* 1304: 0413, 0123 ⇒ 013.
* 1324: 1324, 031 ⇒ 13.
* 1340: 0134, 03 ⇒ 013.
* 1342: 1342, 023 ⇒ 0213.
* 1345: 1345, 031 ⇒ 13.

**Node 7.** Legal: 0123, 023, 03, 312. Arc 1→0.

* 104: 0123, 041 ⇒ 01.
* 1023: 0231, 03 ⇒ 031.
* 1032 survives: node 8.
* 1024: 0241, 123 ⇒ 0231.
* 1034: 0341, 123 ⇒ 031.
* 1042: 0421, 123 ⇒ 04231; 04231, 023 ⇒ 0231.
* 1043: 0431, 03 ⇒ 031.
* 1045: 0451, 0123 ⇒ 01.

**Node 8.** Legal: 0123, 023, 03, 312, 1032. Arc 1→3.

* 132 survives: node 9.
* 134: 134, 123 ⇒ 13.
* 1302: 0321, 0123 ⇒ 01 or 23; 0213, 23 ⇒ 132.
* 1320: 0132, 0123 ⇒ 012 or 013.
* 1304: 0413, 0123 ⇒ 013.
* 1324: 0321, 123 ⇒ 12 or 031; 1324, 12 ⇒ 132.
* 1340: 0134, 03 ⇒ 013.
* 1342: 1342, 023 ⇒ 0213.
* 1345: 1345, 123 ⇒ 13.

**Node 9.** Legal: 0123, 023, 03, 312, 1032, 132. Arc 2→0.

* 203: 132, 023 ⇒ 0213; 123, 032 ⇒ 0312; 0312, 0213 ⇒ 02 or 13.
* 204: 042, 023 ⇒ 02.
* 2013: 0132, 0123 ⇒ 012 or 013.
* 2031: 0321, 0312 ⇒ 031 or 032.
* 2014: 132, 023 ⇒ 0213; 0213, 0123 ⇒ 12 or 013; 0142, 12 ⇒ 012.
* 2034: 132, 123 ⇒ 13 or 23; 0342, 23 ⇒ 032.
* 2041: 0412, 0123 ⇒ 012.
* 2043: 0432, 03 ⇒ 032.
* 2045: 0452, 023 ⇒ 02.

**Node 10.** Legal: 0123, 023, 0324. Arc 2→0.

* 204: 042, 023 ⇒ 02.
* 205: 052, 023 ⇒ 02.
* 2013: 0132, 0123 ⇒ 012 or 013.
* 2014: 0324, 023 ⇒ 03 or 024; 0123, 024 ⇒ 0124; 0142, 0124 ⇒ 012 or 014.
* 2034: 0342, 023 ⇒ 02 or 03.
* 2041: 0412, 0123 ⇒ 012.
* 2043 survives: node 11.
* 2015: 0324, 023 ⇒ 03 or 024; 0123, 024 ⇒ 0124; 0152, 0124 ⇒ 012.
* 2035: 0352, 023 ⇒ 02 or 03.
* 2045: 0452, 023 ⇒ 02.
* 2051: 0324, 023 ⇒ 03 or 024; 0123, 024 ⇒ 0124; 0512, 0124 ⇒ 012.
* 2053: 0532, 0324 ⇒ 032.
* 2054: 0542, 023 ⇒ 02.
* 2056: 0324, 023 ⇒ 03 or 024; 0562, 024 ⇒ 02.

**Node 11.** Legal: 0123, 023, 0324, 2043. Arc 3→4.

* 34: 0324, 34 ⇒ 034.
* 341: 0432, 023 ⇒ 02 or 043; 134, 043 ⇒ 34.
* 342: 0432, 234 ⇒ 34 or 042.
* 345: 0432, 023 ⇒ 02 or 043; 0324, 043 ⇒ 03 or 243; 345, 243 ⇒ 34.
* 3401: 0432, 023 ⇒ 02 or 043; 0134, 043 ⇒ 34 or 013.
* 3402: 0432, 0234 ⇒ 02 or 34.
* 3410: 0341, 023 ⇒ 03.
* 3412: 0324, 023 ⇒ 03 or 024; 0123, 024 ⇒ 0124; 1234, 0124 ⇒ 01234; 01234, 0432 ⇒ 34 or 012.
* 3421: 1342, 023 ⇒ 234.
* 3405: 0534, 0324 ⇒ 034.
* 3415: 0432, 023 ⇒ 02 or 043; 0324, 043 ⇒ 03 or 243; 1534, 243 ⇒ 34.
* 3425: 0432, 0123 ⇒ 23 or 012; 2534, 23 ⇒ 234.
* 3450: 0345, 023 ⇒ 03.
* 3451: 1345, 0123 ⇒ 013.
* 3452: 0432, 023 ⇒ 02 or 043; 2345, 043 ⇒ 34.
* 3456: 0432, 023 ⇒ 02 or 043; 0324, 043 ⇒ 03 or 243; 243, 023 ⇒ 0243; 3456, 0243 ⇒ 34.

Nodes 3, 6, 9 and 11 have no surviving witness, which contradicts the hypothesis for their arc. Every branch ends in one of them, so (∗) is impossible. ∎

*Check.* `python3 checks-every-n/check_tree4.py` reads the same table from `checks-every-n/tree4.json`. It checks that no witness is missing, that every implication is an instance of X, T′ or R with its condition on single agents, and that every line does end in a contradiction. For each of the 102 different implications it also lists the strong cores before and after the improvement, for every status of the other cycles in C ∪ D. It shares no code with the search that found the tree.

## 3. Tools and results without a bound on the cycle length

Throughout, RI-worst never fails. A digraph is **legal-free** if it contains no legal cycle. "Usable" means: lies in some legal cycle. A market is given by the acceptable arcs and each agent's order on its own arcs. In a market whose legal cycles all pass one agent, an allocation is one legal cycle or "no trade".

**Rule SC.** Let D and E be legal cycles, D through a→b and E through b→a, neither of them the swap (ab). Then (D − (a→b)) ∪ (E − (b→a)) contains a legal cycle.

*Proof.* Suppose it is legal-free and call it B. Every agent accepts its successors on D and on E. Agent a likes b least, agent b likes a least, and every other agent with two different successors prefers the one on E. The acceptable arcs are those of D ∪ E, so every acceptable legal cycle uses a→b or b→a. It passes both a and b, and an allocation is one legal cycle or no trade. As D and E are not swaps, a prefers its successor on E to b, and b prefers its successor on D to a.

*E is in the core of every market that has all arcs of E and these orders.* Let K block E. If K does not use b→a, it uses a→b, and a is worse off. If K uses b→a, follow K from a. Every agent of E except b has its first choice on E, so K follows E until it reaches b, and K = E.

*Some y ∋ a→b, y ≠ (ab), is in the core.* Start at b and compare legal cycles that use a→b and not b→a by the choice of b, then by the choice of the next agent, and so on. D is such a cycle. Let y be the best one. Let K block y. Agent b does not have its last choice on y, so K does not use b→a. So K uses a→b. At the first agent after b where K and y differ, K is worse for that agent, because y is best. So nothing blocks y.

Now let p be the agent before a on D, and let p not accept a. The only arc into a is then b→a. E is still in the core. When p accepts a again, a improves, and y is in the core, so the worst core allotment of a is b, its last choice. By RI-worst the market without p→a has a core allocation z in which a gets b or keeps its own object. It is not "no trade", which E blocks. So z is a cycle through a that uses a→b and also b→a, the swap (ab). But E blocks the swap: a gets something better, b gets the same, and all others have their first choice. ∎

**Theorem 6 (semicomplete).** Every inclusion-maximal legal-free digraph B contains a→b or b→a, for every pair a ≠ b. *Proof.* If both are missing, B + (a→b) and B + (b→a) contain legal cycles D and E through these arcs. Neither is the swap, since the other arc is missing. Rule SC gives a legal cycle in B. ∎

*Consequences.* The strong components V₁, …, V_m of B can be ordered so that all arcs from earlier to later ones are in B. A component with at least 3 agents has a Hamiltonian cycle, which is banned. If B is acyclic it is a linear order, and for consecutive agents x, y the swap (xy) is legal, because x→y is the only path from x to y in B; so the legal swaps contain a Hamiltonian path. Nothing is banned if and only if every B is acyclic. If there is no legal swap, two consecutive components are never both single agents.

**Transitivity lemma.** Let v be an agent and G a legal-free digraph on the other agents. Write R(y,x) if some legal cycle v→y…x→v has all its arcs not at v in G (y = x means the swap (vy)). Then R is transitive.
*Proof.* Let R(o,w) by D (last arc w→v) and R(w,a) by E (first arc v→w). If D or E is the swap (vw), then o = w or w = a and there is nothing to show. Otherwise rule SC with the pair {w,v} gives a legal cycle in (D − (w→v)) ∪ (E − (v→w)). It is not inside G, so it passes v. The only arc from v that is left is v→o, the only arc into v is a→v. So R(o,a). ∎

**Theorem 7 (one common agent).** Let n ≥ 4, let every arc be usable, and let one agent h lie on all legal cycles. If RI-worst never fails, the legal cycles are exactly the cycles through h.

*Proof.* Let W be the set of the other agents and G the complete digraph on W. It is legal-free, so R (for v = h) is transitive on W. As h→y is usable, for each y there is an x with R(y,x). As x→h is usable, for each x there is a y with R(y,x). Let S be the set of all s with (hs) legal, that is R(s,s).
(i) For every y there is s ∈ S with R(y,s): follow y, x₁, x₂, … with R(y,x₁), R(x₁,x₂), … until an agent s repeats; transitivity gives R(s,s) and R(y,s). In the same way for every x there is s ∈ S with R(s,x).
(ii) If s, p ∈ S, s ≠ p, then (hsp) is legal. The arc s→p lies in a legal cycle, and this cycle passes h: h…s p…h. If s is not its first agent after h, rule X with the swap (hs) makes h s p…h legal (the common segments are the single agents h and s). If p is not the last agent of this cycle, rule X with (hp) makes (hsp) legal.
(iii) So R(s,p) for all s, p ∈ S. For arbitrary y, x ∈ W take s, s′ ∈ S with R(y,s) and R(s′,x). Then R(y,s), R(s,s′), R(s′,x) give R(y,x). With y = x this says S = W.
(iv) By (ii) every arc between agents of W lies in a legal cycle of length 3, and every arc at h in a legal cycle of length 2. Theorem 4 says that nothing is banned or the legal cycles are those through a fixed agent. W has at least 3 agents and no legal cycle, so the second case holds, with h. ∎

So Conjecture 1 is equivalent to: *if every arc is usable, strong RI holds and something is banned, then all legal cycles have a common agent.*

**Theorem 8 (a smallest counterexample).** Let n be the smallest number for which Conjecture 1 fails, and let the family be a counterexample. Then every agent v **dominates** some arc: there is an arc a→b with a, b ≠ v such that all legal cycles through a→b pass v.

*Proof.* The computation for n = 4, 5, 6 ([README.md](README.md), result 5) gives n ≥ 7. Suppose v dominates no arc. Then in the family of legal cycles that avoid v (on n − 1 ≥ 6 agents) every arc is usable, and strong RI holds there (padding, [proof.md](proof.md), section 0). So this family is full, or it consists of all cycles through some agent h.
*Full.* Let S be the set of the other agents, |S| ≥ 6. We show that everything is legal. Let T be the set of pairs (x,y) of agents of S such that a legal cycle contains x→v→y; (x,x) stands for the swap (xv). As the arcs at v are usable, every x is the first and every y the second entry of some pair in T.
(1) If (x,y) ∈ T and x ≠ y, then x→v→y closed by any path from y to x in S is legal (excursion reduction below).
(2) If (x,c), (c,y) ∈ T and x ≠ y, then (x,y) ∈ T. This is clear if c = x or c = y. Otherwise apply rule SC to (c v y), which contains c→v, and (x v c), which contains v→c. What is left are the arcs x→v, v→y, y→c, c→x. They form only one cycle, and it contains x→v→y.
(3) Let x ≠ q. Then (x,q) ∈ T. Take (x,y), (p,q) ∈ T. If y = q or p = x we are done, and if p = y we use (2). So let p ∉ {x,y} and q ∉ {x,y}.
 If x ≠ y and p ≠ q, the legal cycles x→v→y→p→x and p→v→q→p have exactly p and v in common and no common arc. Rule X gives p→x→v→q→p.
 If x = y and p ≠ q, the swap (xv) and the legal cycle p→v→q→x→p have exactly x and v in common, and rule X gives x→v→q→x. If x ≠ y and p = q, the swap (pv) and x→v→y→p→x give x→v→p→x.
 If x = y and p = q, take t ∈ S different from x and p. The swaps (vx), (xt), (tp), (pv) form a ring of four, and rule M, applied in the direction x→v→p→t→x, gives (x,p) ∈ T.
(4) (a,a) ∈ T for every a: take different x, y ≠ a in S. The legal cycles x→v→a→x and a→v→y→a have exactly a and v in common, and rule X gives the swap (av).
By (1), (3) and (4) every cycle through v is legal. So nothing is banned, a contradiction.
*Hub h.* Let W be the set of the agents other than v and h; no cycle in W is legal. Every arc not at v lies in a legal cycle of length 2 or 3. We show that every arc at v lies in a legal cycle of length at most 4. Then Theorem 5 applies and the family is no counterexample. Let D be a legal cycle through v→u, u ≠ h. If it does not pass h, D = v u P with P in W. If P is not empty and x is its last agent, then the legal cycle h x u meets D in the two single agents x and u (its arc x→u is not on D, as D goes from x to v). Rule X makes the cycle that follows D from u to x and returns by x→u legal, but it lies in W. So D = (vu). If D passes h, D = v u P h Q. If P is not empty, rule X with the swap (uh) gives the legal cycle v u h Q. If Q has more than one agent and q is the last one, rule X with (hq) gives v u h q. The arc v→h: D = v h Q, and in the same way v h q is legal. The arcs into v: D = P h Q u v with u ∈ W; first rule X with (hu) removes Q, and then, if P = p…, rule X with (hp) leaves v p h u; for h→v it is D = v P h and v p h. ∎

**Excursion reduction.** Let all cycles inside a set S be legal, and let a legal cycle C leave S and contain an excursion x→Z→y (x ≠ y in S, Z a nonempty path outside S). Then every cycle formed by x→Z→y and a path from y to x inside S is legal.
*Proof.* If C is not x→Z→y→x itself, the swap (xy) and C have at least the agents x and y in common, no others, and no common arc: C leaves x towards Z, and it does not contain y→x. Rule X gives x→Z→y→x. Now let y→q₁→…→q_k→x be a path in S with k ≥ 1. The legal cycle y→q₁→…→q_k→x→y and x→Z→y→x have exactly x and y in common and no common arc. Rule X gives x→Z→y→q₁→…→q_k→x. ∎

## 4. Two consequences of rule SC

Only rule SC is used in this section, for every n. Let B be an inclusion-maximal legal-free digraph and V₁ < … < V_m its strong components in the order of Theorem 6.

**Cut lemma.** Let X = V_j and Y = V_{j+1}. Then some swap (s t) with s ∈ X, t ∈ Y is legal. More precisely, for all x ∈ X, y ∈ Y there are such s, t and a legal cycle y→x⇝s→t⇝y whose paths lie in B inside X and inside Y.

*Proof.* B does not contain y→x. So B + (y→x) contains a legal cycle y→x⇝x′→y′⇝y with paths inside X and inside Y. Write (x,y) → (x′,y′). This relation is transitive: let D belong to (x,y) → (x′,y′) and E to (x′,y′) → (x″,y″). If D or E is the swap (x′y′) there is nothing to show. Otherwise apply rule SC to the arcs x′→y′ of D and y′→x′ of E. In what is left the only arc outside B is y→x, and the only arc from X to Y is x″→y″. So (x,y) → (x″,y″). Every pair has a successor and there are finitely many pairs, so (x,y) → (s,t) → (s,t) for some (s,t). The last cycle passes s and t once and is the swap (st). ∎

*Consequence.* If there is no legal swap, every maximal legal-free digraph is strong.

**Resolution lemma.** Let M be the set of arcs that are missing in B, and suppose that no arc of M belongs to a legal swap. Then every e ∈ M lies on a legal cycle in B + e whose arcs other than e all have their reverse in B too.

*Proof.* For e ∈ M choose a legal D_e in B + e, and let r(D_e) be the set of all f ∈ M whose reverse is on D_e. Then e ∉ r(D_e), since D_e is not a swap. Treat the elements f of M one after the other. If f ∈ r(D_e), rule SC for the pair of f, applied to D_e (which contains the reverse of f) and D_f (which contains f), gives a legal cycle in B + e, so through e, and its r is contained in (r(D_e) ∪ r(D_f)) − {f}. After this step f is in no r(D_e), and it does not come back later. At the end all r(D_e) are empty. ∎

## 5. An agent with whom all swaps are legal

In this section RI-worst never fails, every arc is usable, n ≥ 4, and p is an agent such that all swaps (px) are legal. W is the set of the other agents. Write x~y if (xy) is legal.

**Theorem 9.** Let n ≥ 4, let every arc be usable, and let some agent p have all its swaps (px) legal. If RI-worst never fails, then nothing is banned or the legal cycles are exactly those through one fixed agent.

### 5.1 Rule P\*

**Rule P\*.** Let A, B be legal cycles that avoid p and have a common agent, x ∈ A − B, y ∈ B − A. Then some legal cycle in the digraph A ∪ B avoids both x and y, or some path T from x to y in A ∪ B gives a legal cycle p→x T y→p. (Only p~x and p~y are used.)

*Proof.* Suppose neither holds. The acceptable arcs are those of A ∪ B and p→x, x→p, p→y, y→p. Agent p prefers x to y. Agent y prefers p to its arc on B, and x prefers its arc on A to p. Common agents of A and B prefer B.
*Market 1: y does not accept p.* Every legal cycle in A ∪ B passes x or y. B blocks every allocation that does not contain B, since all agents of B have their first acceptable choice there. If an allocation contains B, then x is on no other cycle of A ∪ B, because a cycle without agents of B would follow A all the way, and A meets B. So x is idle or with p, and if it is idle, (px) blocks. So only {(px), B} can be in the core. It is: a blocking cycle would need p to keep x, hence avoid p or be (px), and a cycle in A ∪ B whose agents on B are not worse off follows B from its first agent on B. So the core is {(px) + B}.
*Market 2: y accepts p.* Let x\* be the lexicographically best legal cycle through x in A ∪ B that avoids y (compare the choice of x, then of the next agent, and so on). A is a candidate. We claim that (py) + x\* is in the core. A blocking cycle with y must contain y→p, and it is (py) or p→x T y→p, which is illegal. (px) makes x worse. Any other blocking cycle avoids p and y, so it passes x by assumption, and at the first agent where it differs from x\* this agent is worse off.
From market 1 to market 2 the object p improves (for y), and the worst core allotment of p falls from x to y. ∎

### 5.2 Blocks

For x ≠ y in W write xPy if p→x→y→p is legal, and xQy if it is not.

(i) *If a legal cycle C through p contains x→y (x, y ≠ p), then xPy.* If x is not the first agent after p, rule X with the swap (px) makes p→x→y…→p legal, with the rest of C. If y is not the last agent, rule X with (py) then gives p→x→y→p. So if xQy, the arc x→y lies in a legal cycle inside W.

(ii) *If C ⊂ W is legal and contains x→y with xQy, then xQz for all z ∈ C − x, and zQy for all z ∈ C − y.* Suppose xPz, z ≠ y. C and p→x→z→p have exactly x and z in common and no common arc. Rule X gives a legal cycle that follows C from x to z and returns by p. It contains x→y, against (i). The second part is symmetric.

(iii) *P is transitive, and p→a₁→…→a_m→p is legal if a₁Pa₂P…Pa_m* (different agents). For the second part, use rule X with p→a₁…a_{m−1}→p and p→a_{m−1}→a_m→p, which have exactly p and a_{m−1} in common and no common arc. Now let xPy, yPz, x ≠ z, and suppose xQz. Take a legal C ⊂ W through x→z. By (ii) xQc for all c ∈ C − x, so y ∉ C. C and p→x→y→z→p have exactly x and z in common and no common arc, and rule X makes p→x→z→p legal.

(iv) *If C ⊂ W is legal, a, b ∈ C and aPb, then all arcs on C from a to b are P.* If a→b is on C, clear. Otherwise rule X with p→a→b→p gives a legal cycle that follows C from a to b and returns by p. Use (i).

(v) *If a~c~b in W, a ≠ b, then aPc, cPa, bPc, cPb.* Rule M on the ring p, a, c, b, in both directions, and (i).

(vi) *If yPx and xQy, then x~y, and x and y are related by P (in either direction) to no third agent.* Take a legal C ⊂ W through x→y. By (iv) all arcs of C from y to x are P. If C is not the swap, C and p→y→x→p have exactly x and y in common, and either y→x is on C (then C is the swap) or they have no common arc. Rule X gives the cycle x→y (from C) and y→x, the swap (xy). If z ∉ {x,y} and x~z or y~z, then xPy by (v) and (iii), or directly by (v), a contradiction. Now suppose z is related to x or to y. If only one direction holds between z and one of them, the first part gives a swap, a contradiction. So xPz and zPx, and then (iii) with yPx gives yPz, hence also zPy, and xPzPy gives xPy. In the same way if z is related to y.

Call x, y ∈ W *comparable* if x = y, xPy or yPx. By (iii) and (vi) this is an equivalence relation. Its classes are the **blocks**. In a block with at least three agents P is complete. A block with two agents x, y has xPy and yPx, or it is a *strict pair*, in which only one of them holds, and then x~y.

(vii) *If W is one block, Theorem 9 holds.* |W| ≥ 3, so P is complete, and every arc lies in a legal cycle of length 2 or 3. Theorem 4 says that nothing is banned or we have a hub family.

From now on there are at least two blocks.

(viii) *Let s~t in W, and let B ⊂ W be legal with t ∈ B, s ∉ B. Then B ∪ {s} lies in one block.* Let y ∈ B − t. Apply rule P\* to the swap (st) and B with x = s. A cycle in (st) ∪ B that avoids s is B, which contains y. So p→s→t⇝y→p is legal, and all arcs of B from t to y are P by (i). So s and all agents of B are comparable with t.

(ix) *There are no strict pairs.* Let {a,b} be one, aPb, bQa, a~b. Take r in another block and a legal C ⊂ W through a→r. By (viii) b ∈ C. By (iv) all arcs of C from a to b are P. The first one is a→r, a contradiction.

So for x ≠ y we have xPy if and only if x and y are in the same block. Write x ≡ y.

(x) ***Every legal cycle in W has at most one agent in each block.*** Let C ⊂ W be legal. If a ≡ b, a ≠ b, both on C, then by (iv) all arcs on C from a to b and from b to a are P, so C lies in one block β. It remains to exclude this. If |β| ≥ 3, the family on β ∪ {p} has every arc in a legal cycle of length 2 or 3, so by Theorem 4 it is full, or a hub family, and then with hub p. As C exists it is full. If |β| = 2, C is the swap. So in both cases every pair s, t ∈ β satisfies s~t. Let a ≠ b in β, r ∉ β, and F ⊂ W legal through a→r. By (viii) b ∈ F, and by (iv) a→r is P. Contradiction.

So every arc of a legal cycle in W is Q, and with (i):

(xi) *A cycle through p that contains an arc of a legal cycle in W is banned.* In particular the second alternative of rule P\* never occurs for legal cycles A, B ⊂ W.

### 5.3 Legal cycles inside a digraph

Digraphs in this part are unions of legal cycles in W. "In G" means: with all arcs in G. The sets of agents of cycles are compared by inclusion.

**Lemma Λ.** Let H be a legal cycle in G such that no legal cycle in G has a smaller set of agents (proper subset). If F is a legal cycle in G that meets H, then F contains all agents of H.

*Proof.* Otherwise choose such an F with |F − H| minimal. There is x ∈ H − F, and there is y ∈ F − H, since F is not a proper subset of H. By P\* and (xi) there is a legal cycle L in H ∪ F that avoids x and y. Agents of F − H have only their arcs on F, so if L does not meet H, then L = F, but y ∉ L. So L meets H, does not contain x, and L − H is contained in (F − H) − {y}. This contradicts the choice of F. ∎

Call such an H *minimal in G*.

**Lemma E.** Let E and H be legal cycles in W, H minimal in the digraph H ∪ E, E ⊃ H, and let f ∈ E − H be an agent such that E is the only legal cycle in H ∪ E through f. Then E(z) = H(z) for all agents z of H except exactly one. (E(z) is the successor of z on E.)

*Proof.* Let x be the last agent of H before f on E. Then E(x) ≠ H(x), because E(x) ∉ H. Suppose E(y) ≠ H(y) for some other y ∈ H. The acceptable arcs are those of H ∪ E, x→p, f→p, p→x, and in the second market also p→f. Agent p prefers f to x. Agent y prefers H to E; x has the order E(x), p, H(x); f prefers E(f) to p; all other agents with two choices prefer E. By (xi) the legal cycles through p are (px) and, in the second market, (pf).
*First market.* Let z be a core allocation in which f is idle. If (px) is in z, the other cycles of z avoid x. They do not meet H by Lemma Λ, so they follow E and are E, which is impossible. So z = {(px)}, and E blocks it. If p is idle, x is idle or has H(x), because a cycle through x→E(x) passes f. Then (px) blocks. So f is never idle, and it always has E(f). The core is not empty, since E is in it: (px) makes x worse, and another blocking cycle meets H, so it contains x, must use x→E(x), passes f and is E.
*Second market.* Let T be the lexicographically best legal cycle through y→H(y) in H ∪ E, starting at y. H is a candidate. T ≠ E, so f ∉ T. We claim that (pf) + T is in the core. (px) makes p worse. E makes y worse. Any other blocking cycle meets H, contains y, must use y→H(y), and at the first agent where it differs from T this agent is worse off. So f has p in a core allocation. The object f has improved (for p), and its worst core allotment falls. ∎

### 5.4 Transitivity inside W

**Proposition 10.** Let v, x, y, z ∈ W, y ≠ x ≠ z. Let A be a legal cycle in W with the arcs v→y and x→v, and B one with the arcs v→x and z→v. Then some legal cycle in W contains v→y and z→v. (For y = z this is the swap (vy).)

*Proof.* Suppose there is none. Choose A and B, for these v, x, y, z, such that G = A ∪ B has as few arcs as possible. A(u) and B(u) are the successors of u.

*Step 0. The legal cycles in G through v are A, B and possibly the swap (vx).* The arcs at v in G are v→y, v→x, x→v, z→v. Let L be legal in G and contain v→y. By assumption it contains x→v. Then L and B are a possible choice, so L ∪ B = G, and L contains all arcs of A that are not on B. So an agent of A on L has its successor on A also on L, and L = A. In the same way, if L contains v→x and z→v, then L = B. The rest is v→x, x→v.
Call the legal cycles in G that avoid v **loops**. A loop meets A, since otherwise it would follow B all the way, and it meets B.

*Step 1. Every loop L is minimal in A ∪ L.* Suppose not. Among the loops for which this fails let L₀ be one for which G′ = A ∪ L₀ has as few arcs as possible. A is the only legal cycle through v in G′, because v→x is not in G′.
Let L ≠ L₀ be another loop in G′. If L were not minimal in A ∪ L, then A ∪ L = G′, L would contain all arcs of L₀ that are not on A, and L = L₀. So L is minimal in A ∪ L. By Lemma Λ A contains all agents of L. By Lemma E with E = A, H = L, f = v, the cycles L and A have the same arcs at all agents of L but one. So

 (1) L is an **interval** of A: L follows A from its first agent c to its last agent d and then returns by the arc d→c, which is not on A.

Here A is read as a linear order from y to v. This is possible since v ∉ L.
Let H₁, …, H_m be the legal cycles in G′ that are minimal in G′ (one for each set of agents). L₀ is not minimal in G′, so some legal cycle in G′ has a smaller set of agents. It avoids v, so it is a loop other than L₀, and it is contained in A. So A is not minimal, and neither is L₀, m ≥ 1, and every H_j is an interval [c_j,d_j] of A as in (1), with d_j→c_j on L₀. By Lemma Λ the H_j are pairwise disjoint, L₀ contains all agents of every H_j, and L₀ does not have the same set of agents as H_j. So there is u_j ∈ H_j with L₀(u_j) ≠ H_j(u_j). As L₀(d_j) = c_j = H_j(d_j), u_j comes before d_j on A, and H_j(u_j) = A(u_j).

 (2) If L = [c,d] is a loop in G′ other than L₀, then d is none of the u_j, and L contains some H_j, so it uses the arc u_j→A(u_j).

Indeed, if d = u_j, then L meets H_j, so it contains d_j, which comes after d. The second part follows from the first.
Write w = d₁. Consider the following markets. The acceptable arcs are those of G′, w→p, v→p, p→w, and in the second market also p→v. Agent p prefers v to w. Agent v prefers y to p. Agent w has the order A(w), p, L₀(w). The agents u_j prefer L₀, and all other common agents of A and L₀ prefer A. (w is none of the u_j.) By (xi) the legal cycles through p are swaps.
*First market.* A is in the core: L₀ and (pw) make w worse, and a loop L = [c,d] ≠ L₀ makes d worse, since d prefers A by (2). Let z be any allocation in which v is idle. If L₀ is in z, then p is idle and (pw) blocks z. Otherwise z consists of intervals as in (1) and possibly (pw). Then A blocks z: by (2) every agent on A has the same object as on A, or a worse one, or is idle, and v is idle. So in every core allocation v has y.
*Second market.* L₀ + (pv) is in the core: A makes u₁ worse, (pw) makes p worse, and a loop L ≠ L₀ makes some u_j worse by (2). There v has p. So the object v has improved (for p), and its worst core allotment falls. Contradiction.

*Step 2. Every loop L is minimal in B ∪ L.* The proof is the same, with v→x in the place of v→y: B is the only legal cycle through v in B ∪ L₀, because x→v is not in B ∪ L₀, and B is read as a linear order from x to v.

*Step 3.* So (1) holds for every loop L in G, for A and for B. L has exactly one agent d with L(d) ≠ A(d) and exactly one agent d\* with L(d\*) ≠ B(d\*). So L(d) = B(d) and L(d\*) = A(d\*), hence d ≠ d\*, and L(u) = A(u) = B(u) for all other u ∈ L.
*Two different loops are disjoint.* Let first F be a legal cycle in G whose agents are a proper subset of those of a loop L. F is a loop. The agent at which it differs from A is one at which A and B differ, so it is d or d\*. If it is d, then F(d) = B(d) = L(d), and F and L are intervals of A with the same first and the same last agent, F = L. So it is d\*. By the same argument for B the agent at which F differs from B is d. So F(d) = A(d). But A(d) ∉ L, because d is the last agent of the interval L of A and L is not all of A. Contradiction. So all loops are minimal in G. By Lemma Λ two loops that meet have the same agents, and then they are the same interval of A.
*If (vx) is legal, no loop contains x.* The swap is minimal, so a loop through x would contain v.

*Step 4.* Now consider the market with the arcs of G. For every loop, d prefers A and d\* prefers B. Agent v prefers y to x. If x is on a loop, then x = d for this loop, because A(x) = v is not on it, and so x prefers v to B(x); if x is on no loop, let x prefer B(x) to v. Other common agents have any order. In the first market z does not accept v, in the second it does.
*First market.* B is gone. The legal cycles are A, the loops and possibly (vx). A is in the core: a loop makes its d worse, (vx) makes v worse. Let z′ be an allocation without A. A blocks it: v has x or is idle, x has v, or is idle, or has B(x) and then prefers v; on a loop the agent d prefers A and all others have the same object as on A; all other agents are idle. So the core is {A}, and v has y.
*Second market.* B is in the core: a loop L makes its d\* worse, because L(d\*) = A(d\*). If there is a loop, A makes its d\* worse. If there is none, A makes x worse. If (vx) is legal, x is on no loop, and (vx) makes x worse. In B the agent v has x. So the object v has improved (for z), and its worst core allotment falls from y to x or lower. Contradiction. ∎

### 5.5 Proof of Theorem 9

If there is one block, use (vii). Let there be at least two blocks. As |W| ≥ 3, there is v ∈ W such that the set Y of the agents of W outside the block of v has at least two agents. For y, x ∈ Y write S(y,x) if a legal cycle in W contains v→y and x→v. By Proposition 10 S is transitive. If y ∈ Y, then v→y is a Q arc and lies on a legal cycle in W by (i). By (x) the agent before v on this cycle is in Y. So for every y ∈ Y there is x ∈ Y with S(y,x), and in the same way for every x ∈ Y there is y ∈ Y with S(y,x).
Take any a ∈ Y. Following a = x₀, x₁, x₂, … with S(x_i,x_{i+1}) until an agent s repeats, we get S(a,s) and S(s,s), so v~s. If some b ∈ Y, b ≠ s, also has v~b, then (v) gives sPv, a contradiction, since s and v are in different blocks. So s is the only agent of Y with v~s. So S(a,s) for every a ∈ Y, and in the same way S(s,a) for every a ∈ Y. Transitivity gives S(a,a), so v~a, for every a ∈ Y. But Y has at least two agents. ∎

**Consequence.** Conjecture 1 is equivalent to: *if every arc is usable and strong RI holds, then some agent has all its swaps legal.* It is enough to prove this under the weaker hypothesis that RI-worst never fails. We do not know whether that stronger statement also follows from Conjecture 1.

## 6. Legal swaps that form a connected graph

RI-worst never fails. Γ is the graph of the legal swaps, x~y as before, n ≥ 4. Theorem 9 needs an agent that is adjacent in Γ to all others. This section shows what is missing to get one when Γ is connected. **Lemmas 11, 12, 15 and 19, Proposition 16, Theorem 20 and Corollary 21 are proved. Statements 13 and 17 are open, and Propositions 14 and 18 depend on them.**

**Lemma 11 (centre).** Let x~p~y, x ≠ y.
(a) *If a legal cycle through p contains x→y, then (pxy) is legal.* This is (i) of 5.2; its proof uses only the two swaps.
(b) *If x≁y and both arcs x→y and y→x are usable, then (pxy) and (pyx) are both legal or both banned.* Let (pyx) be legal and (pxy) banned, and take a legal C with x→y. By (a) p ∉ C. C is not the swap, so it does not contain y→x. So C and p→y→x→p have exactly x and y in common and no common arc. Rule X gives the swap (xy), a contradiction. ∎

**Lemma 12 (squares).** Let 0~1~2~3~0, and let the arcs 0→2, 2→0, 1→3, 3→1 be usable. Then 0~2 or 1~3.

*Proof.* Suppose not. By rule M, 0123 and 0321 are legal.
*Agent 1 or agent 3 has both triangles with 0 and 2.* If agent 1 has not both, it has none by Lemma 11(b), and a legal A containing 0→2 does not pass 1 by (a). If 3 ∉ A, then A and the ring 1→0→3→2→1 have exactly 0 and 2 in common and no common arc, and rule X makes 0→2→1→0 legal, a contradiction. So 3 ∈ A, (3 0 2) is legal by (a), and (3 2 0) by (b).
In the same way agent 0 or agent 2 has both triangles with 1 and 3. By symmetry let 3 and 2 be these agents. The cycles 2→1→3→2 and 3→0→2→3 have exactly 2 and 3 in common and no common arc, so 2→1→3→0→2 is legal. The cycles 2→3→1→2 and 3→2→0→3 give in the same way 2→0→3→1→2. These two are opposite cycles on the same four agents, in the order 0,2,1,3 on the first. Rule R says that (02) or (13) is legal. ∎

**Statement 13 (paths) — OPEN.** Let 1~0~2~3, and let all arcs be usable. Then 3~0 or 3~1.

**Proposition 14 (conditional on Statement 13).** Let every arc be usable and Γ connected. If RI-worst never fails, then nothing is banned or the legal cycles are exactly those through one fixed agent.

*Proof.* By Theorem 9 it is enough to find an agent adjacent to all others. Let p have the largest degree in Γ, let N be the set of its neighbours, and suppose some agent is not adjacent to p. As Γ is connected, there are y ∈ N and z ≁ p, z ≠ p, with y~z. For x ∈ N − y Statement 13 for the path x,p,y,z gives z~p or z~x, so z~x. So z is adjacent to all of N. If N = {y}, the degree of y is at least 2, a contradiction. For x ∈ N − y the ring p,x,z,y and Lemma 12 give p~z or x~y, so x~y. So y is adjacent to p, to z and to all of N − y, and its degree is larger than that of p. Contradiction. ∎

*A case of Statement 13 that is proved.* If 1≁2, 3≁0, and agent 0 has the triangles (012), (021) and agent 2 has (203), (230), then rule X gives 0→1→2→3→0 and 0→3→2→1→0, and rule R makes (12) or (30) legal, a contradiction.

A set M of agents is **full** if every cycle inside M is legal.

**Lemma 15 (full sets grow).** Let M be full, |M| ≥ 3, r ∉ M, and let all arcs between r and M be usable. If some legal cycle contains x→r→y with x, y ∈ M (x = y stands for the swap (xr)), then M ∪ {r} is full.

*Proof.* Let T be the set of all pairs (x,y), x, y ∈ M, such that some legal cycle contains x→r→y. By the excursion reduction (section 3), if (x,y) ∈ T and x ≠ y, then x→r→y closed by any path from y to x in M is legal, and the same holds for every legal excursion x→Z→y.
For t ∈ M let F_t be a legal cycle that contains t→r. It follows t→r→…, and either it comes back to M for the first time at some y′ ≠ t, and then t→Z→y′ is an excursion, or F_t meets M only in t. Z begins with r.
*(a) T contains a pair of different agents.* Suppose (x,x) ∈ T, and let t ∈ M, t ≠ x. If F_t is an excursion to y′ ≠ t, and Z = r, then (t,y′) ∈ T. If Z is longer, take the legal cycle t→Z→y′→x→t (or t→Z→x→t if y′ = x). It has exactly x and r in common with the swap (xr) and no common arc. Rule X gives t→r→x→t.
If F_t meets M only in t, let s ∈ M be a third agent and apply rule P\* with p = x to A = F_t and B = (st), which avoid x and have t in common, r ∈ A − B, s ∈ B − A. (F_t is not the swap (tr), or we have (t,t) ∈ T; in that case the swaps (xr), (rt), (ts), (sx) form a ring, and rule M gives x→r→t.) The only legal cycles in A ∪ B are A and B, and none avoids both r and s. The roles of r and s in rule P\* can be exchanged, and so x→s→t→r→x is legal, (t,x) ∈ T.
*(b) If (x,y) ∈ T, x ≠ y, and t ≠ y, then (t,y) ∈ T.* Let t ≠ x.
 F_t meets M only in t and is not the swap (tr): it has exactly r and t in common with x→r→y→t→x and no common arc, so t→r→y→t is legal.
 F_t is an excursion to y′: take the closing t→Z→y′→y→t, or t→Z→y→t if y′ = y, and x→r→y→x if y′ ≠ x. They have exactly r and y in common. If y′ = x take t→Z→x→t and x→r→y→x, with exactly r and x in common. In each case there is no common arc, and rule X gives a legal cycle through t→r→y. (If Z = r this argument is valid too: for y′ = y there is nothing to show, and for y′ ≠ y the arcs after r differ.)
 F_t is the swap (tr): then x→r→y→t→x and (tr) have exactly r and t in common, and rule X gives t→r→y→t.
*(c) If (x,y) ∈ T, x ≠ y, then (y,y′′) ∈ T for some y′′.* Use F_y. If it meets M only in y, it has exactly r and y in common with x→r→y→x, and rule X gives the swap (yr) (or F_y is this swap). If it is an excursion to y′ ≠ y with Z = r, we are done. Otherwise let t′ ∈ M be different from y and y′. By (b) (t′,y) ∈ T. The legal cycles t′→r→y→t′ and y→Z→y′→y have exactly r and y in common and no common arc, and rule X gives the swap (yr).
By (b) and (c) every agent of M is the first entry of a pair in T. Rule X and the excursion reduction do not change when all cycles are reversed, so every agent of M is also the second entry of a pair in T. Steps (2), (3) and (4) in the proof of Theorem 8 now apply with v = r and S = M: they use only this, that M is full, and |M| ≥ 3. So T contains all pairs, and by the excursion reduction all cycles in M ∪ {r} are legal. ∎

(`checks-every-n/check_full3.py` confirms the case |M| = 3 independently: of the 54 families on four agents that have a full triple, a legal cycle through the fourth agent, a banned one and no failure of RI-worst, none is left when the six arcs at the fourth agent are usable. A program that is not published here finds the same for |M| = 4.)

**Proposition 16.** Let every arc be usable, and let RI-worst never fail. (a) A maximal full set with at least three agents is a connected component of Γ. (b) *If Γ is connected and some three agents form a full set, then nothing is banned.*
*Proof.* (a) A full set is a clique of Γ. If M is a maximal full set, |M| ≥ 3, and x~r with x ∈ M, r ∉ M, then M ∪ {r} is full by Lemma 15. (b) follows. ∎

**Statement 17 (cherries) — OPEN.** If all arcs are usable and x~p~y, x ≠ y, then (pxy) and (pyx) are legal.

**Proposition 18 (conditional on Statement 17).** Let every arc be usable and Γ connected. If RI-worst never fails, then nothing is banned or the legal cycles are exactly those through one fixed agent.
*Proof.* If Γ contains a triangle x, p, y, then this triple is full by Statement 17, and Proposition 16 applies. Otherwise suppose 1~0~2~3 for four different agents. Then 1≁2 and 0≁3, and agent 0 has both triangles with 1 and 2, agent 2 both with 0 and 3. This is the case of Statement 13 that is excluded above. So Γ is connected and has no triangle and no path with four agents. It is a star, and Theorem 9 applies. ∎

**Lemma 19 (squares are full).** Let a~c~b~d~a for four different agents, and let the arcs between a and b and between c and d (in both directions) be usable. If RI-worst never fails, then {a,b,c,d} is full.

*Proof.* By Lemma 12 one of the two diagonals is legal, say c~d.
*First let a~b too.* By rule M all 4-cycles on the four agents are legal. A 4-cycle x→y→z→w→x and the swap (xz) have exactly x and z in common, and rule X makes (xyz) legal. Every 3-cycle arises in this way.
*Now suppose a≁b.* By rule M a→c→b→d→a and its reverse are legal. Rule X with the swap (cd) makes all four 3-cycles legal that consist of c, d and one of a, b.
Let C be a legal cycle through a→b. If c or d is on C, Lemma 11(a) makes (cab) or (dab) legal. If neither is on C, then C and b→c→a→d→b have exactly a and b in common and no common arc, and rule X makes (cab) legal. By symmetry let (cab) be legal. The cycles a→b→c→a and c→d→a→c have exactly a and c in common and no common arc. Rule X makes a→b→c→d→a legal. It passes d, so (dab) is legal by Lemma 11(a), and (dba) by (b), and so is (cba). Now a→b→c→a and b→a→d→b have exactly a and b in common and no common arc, and rule X gives the swap (ab). Contradiction. ∎

(`checks-every-n/check_squares.py` confirms the lemma independently: of the 35 families on four agents with these four swaps, a banned cycle and no failure of RI-worst, none is left when the four arcs are usable.)

**Theorem 20.** Let n ≥ 4, let every arc be usable, and let the graph Γ of the legal swaps be connected and contain a cycle of length 4. If RI-worst never fails, then nothing is banned. So for such families strong RI holds if and only if nothing is banned ("if" is Theorem 2 of [proof.md](proof.md)).
*Proof.* By Lemma 19 there is a full set with four agents. Apply Proposition 16(b). ∎

**Corollary 21.** Let n ≥ 4, let every arc be usable, and let every agent have at least n/2 legal swaps. Then strong RI holds if and only if nothing is banned.
*Proof.* "If" is Theorem 2 of [proof.md](proof.md). For "only if" let x and y be two agents that are not adjacent in Γ. Together they have at least n neighbours among the other n − 2 agents, so they have two common neighbours c, d. So Γ is connected, and x, c, y, d is a 4-cycle. If there are no such x, y, then Γ is complete and has a 4-cycle too. Theorem 20 applies. ∎

So in a counterexample to Conjecture 1 with connected Γ, two agents have at most one common neighbour, no three agents form a full set, and Γ is not a star.

### 6.1 Two weaker conditions

Both statements were found by the AI referee and use only Theorem 20. Let n ≥ 4 and let every arc be usable.

**Corollary 21a.** If any two agents whose swap is banned have together at least n legal swaps, then strong RI holds if and only if nothing is banned.
*Proof.* Let the swap (xy) be banned. The neighbours of x and of y in Γ lie among the other n − 2 agents, and their numbers add up to at least n. So x and y have at least two common neighbours a, b. Hence Γ is connected, and x, a, y, b is a 4-cycle in it. If no swap is banned, Γ is complete and has a 4-cycle because n ≥ 4. Theorem 20 applies. ∎

**Corollary 21b.** Let Γ be connected, and let every agent have at least d legal swaps, where d ≥ 2 and d² − d + 1 > n. Then strong RI holds if and only if nothing is banned.
*Proof.* Suppose Γ has no 4-cycle. Take an agent v and d of its neighbours. Such a neighbour u is adjacent to at most one other neighbour w of v, because a second one, w′, would give the 4-cycle v, w, u, w′. So u has at least d − 2 neighbours that are neither v nor adjacent to v. None of these is counted for two different u, because it would form a 4-cycle with them and v. So n ≥ 1 + d + d(d − 2) = d² − d + 1, a contradiction. Theorem 20 applies. ∎

So about √n legal swaps per agent are enough when Γ is connected. Corollary 21 gets connectedness from the degrees; Corollary 21b has to assume it.

## 7. Seven agents

**Proposition 22 (computer proof).** Conjecture 1 is true for n = 7.

*Proof.* "If" is Theorem 2 of [proof.md](proof.md). For "only if" take a family in which every arc is usable, and an arc whose shortest legal cycle is as long as possible, of length L. If L ≤ 3, Theorem 4 of [proof.md](proof.md) applies. Otherwise name the arc 0→1 and the cycle 0→1→…→L−1→0. No shorter legal cycle contains 0→1. For each L = 4, 5, 6, 7 these conditions, the condition that the family is none of the eight exceptions, and 2,034 necessary conditions for RI-worst in all their relabellings contradict each other. `python3 checks-every-n/check7.py CADICAL` checks this in three steps:
1. `make7.py` proves the 2,034 conditions from the definitions of the core and of an improvement. 1,310 of its inputs are single pairs of markets in the format of `checks/check_usable.py`. The other 725 conditions are each derived from a few pairs of markets, 2,687 in all. (One of the conditions occurs twice. Up to renaming the agents there are 1,713 different ones.)
2. `n7.cpp` writes the four formulas with 2,365 variables (one for each cycle) and about 8.3 million clauses.
3. CaDiCaL refutes them, and `n7.cpp` replays the LRAT proofs step by step. The solver is not trusted. ∎

This is a finite extension of the result for n = 4, 5, 6 in [README.md](README.md), result 5. It does not help with general n, except that Corollary 34 uses it.

## 8. Rule K

> *Sections 8 to 10 were checked by two AI referees, one of them on our other machine, and not by a human.*

RI-worst never fails. L(c) is the successor of c on the cycle L. A cycle that contains p→q and q→p is the swap (pq).

**Rule K.** Let L and D be legal cycles, L through p→q and D through q→p, and let the swap (pq) be banned. Then for every arc e of L that is not on D there is a legal cycle in (L ∪ D) − {e, q→p}.

For e = p→q this is rule SC. (Rule SC allows (pq) to be legal, as long as neither L nor D is this swap.) The new part is that a second arc e, anywhere on L, can be avoided.

*Proof.* For e = p→q use rule SC. Let e = a→b ≠ p→q, and suppose that there is no such cycle:

 (0) every legal cycle in L ∪ D that does not contain q→p contains e.

Among all pairs of legal cycles (L′, D′) with arcs in L ∪ D, p→q on L′, q→p on D′ and e not on D′, take one for which L′ ∪ D′ has as few arcs as possible, and call it (L, D) again. Statement (0) still holds. L does not contain q→p, because (pq) is banned, so L contains e. Let G = L ∪ D.

(1) *The only legal cycle in G through p→q is L.* Let C be one. (C, D) is a possible pair, so C ∪ D = G, and C contains all arcs of L that are not on D. Follow C from p→q. If C arrives at an agent c of L, then either L(c) = D(c) or c is not on D, and c has only one arc in G; or c→L(c) is an arc of L that is not on D, and so it is on C. In all cases C(c) = L(c). So C = L.

(2) *The only legal cycle in G that contains q→p and not e is D.* The same argument with the pairs (L, C).

(3) So every legal cycle in G except D contains e.

Let c\* be the first agent of D that is met when L is followed backwards from a, where a itself counts. It exists, because p is on L and D.
*D(c\*) ≠ L(c\*).* If c\* = a, then L(a) = b and e is not on D. If c\* ≠ a, then L(c\*) is not on D.
*c\* ≠ p.* Otherwise a = p, which means e = p→q, or q is an agent of D on L between p and a (or a itself).
*Every cycle in G through e contains the arc c\*→L(c\*).* An agent on L after c\* and up to a is not on D, so the only arc of G that enters it comes from L. Hence the cycle, followed backwards from a, follows L up to c\*.

Consider these markets. Every agent accepts its successors on L and on D. Agent c\* prefers D(c\*) to L(c\*). All other agents with two different successors prefer the one on L. In the first market q does not accept p, in the second market it does.

*First market.* No acceptable cycle contains q→p, so all acceptable legal cycles contain e by (0). Two of them are never disjoint, and an allocation is one legal cycle or no trade. L blocks no trade. L blocks every other legal cycle K: an agent of L that is on K has the same object as on L or a worse one, because c\* has L(c\*) on K and all others prefer L; an agent of L that is not on K has nothing. Nothing blocks L: let K do so. Agent c\* has L(c\*) on K, and all other agents have their first choice on L. So all agents of L that are on K keep their object. As a is one of them, K follows L all the way and K = L. So the core is {L}, and p has q.

*Second market.* D is in the core: let K ≠ D be an acceptable legal cycle. By (3) it contains e, so it contains c\*→L(c\*), and c\* would be worse off than on D. On D agent p has D(p), and D(p) ≠ q because (pq) is banned.

From the first to the second market the object p improves (for q), and the worst core allotment of p falls from q to D(p) or lower. This contradicts RI-worst. ∎

**Tests.** The author's program, not published here, ran through all pairs L, D on up to 6 agents and all e (up to names, 995 cases). It let the exact search of `checks-every-n/ri.py` look for a family on L ∪ D that violates rule K and in which RI-worst never fails. There is none. The referee tested rule K again with [`rules2.py`](audit-opus-every-n-2/rules2.py) and [`clause.cpp`](audit-opus-every-n-2/clause.cpp), from the definition of the core.

### 8.1 Consequences

**Corollary 23 (local form of Theorem 7).** Let L and D be legal, L through h→s and D through s→h, and let every legal cycle in L ∪ D pass h. Then the swap (hs) is legal.
*Proof.* Let (hs) be banned. Then s is not the last agent x of L, so the arc x→h is on L. It is not on D, because D arrives at h from s. By rule K some legal cycle in L ∪ D avoids x→h and s→h. But these are the only arcs into h in L ∪ D. ∎

So in *any* family in which RI-worst never fails and all legal cycles pass one agent h: if h→s and s→h are both usable, then h~s. Theorem 7 needed that all arcs are usable.

**Corollary 24 (trees).** Let T be an undirected tree on some of the agents. For an arc e = a→b between agents of T that are not neighbours in T, let C(e) be the cycle formed by e and the path from b to a in T. If C(e) and C(f) are legal and run through some edges of T in opposite directions, then the swap of at least one of these edges is legal.
*Proof.* Clearly e ≠ f. Suppose all these swaps are banned, and let p→q be on C(e) and q→p on C(f), {p,q} an edge of T. By rule K some legal cycle N uses arcs of C(e) ∪ C(f), but neither e nor q→p. If N does not contain f, it runs inside T, so it is a swap, and both its arcs belong to C(e) ∪ C(f), so C(e) and C(f) run through this edge in opposite directions, a contradiction. If N contains f, it is C(f), because T has only one path between two agents. But C(f) contains q→p. ∎

**Corollary 25.** Suppose no swap is legal. Let L be a legal cycle, e an arc of L, and X a legal-free digraph that contains all arcs of L except e. Then X together with the reverses of all arcs of L − e is legal-free. In particular, if B is an inclusion-maximal legal-free digraph and a legal cycle has exactly one arc that is missing in B, then the reverses of all its other arcs are in B.
*Proof.* First let B be maximal legal-free, let e be the only arc of L that is missing in B, and let p→q be another arc of L with q→p missing in B. By maximality there is a legal cycle D in B + (q→p), and it contains q→p, but not e. Rule K gives a legal cycle in (L ∪ D) − {e, q→p}, which is a part of B. Contradiction. For the general statement extend X to a maximal legal-free B. It does not contain e. ∎

### 8.2 A shorter proof of rule K

After steps (1) to (3) and the choice of c\*, the two markets can be replaced by rule N⁺ (section 1) with C = L, i = p and with c\* in the place of its "p". At p both the in-arcs and the out-arcs of L and D differ, because (pq) is banned: L leaves p towards q and D arrives from q. At c\* ≠ p the out-arcs differ. So some legal cycle K ⊂ L ∪ D, K ≠ D, does not use c\*→L(c\*). Then K avoids e, which contradicts (3).

### 8.3 Families without a legal swap

In this section RI-worst never fails and no swap is legal.

**Lemma 26 (theta).** Let P₁, P₂, P₃ be three paths between two agents s and t that have no other common agents. Let C₁₂ be the cycle that goes from s to t along P₁ and back along P₂, and define C₂₃ and C₃₁ in the same way. At most one of C₁₂, C₂₃, C₃₁ is legal.
*Proof.* Let C₁₂ and C₂₃ be legal (the other cases are the same up to names). Take an edge {p,q} of P₂, so that C₁₂ runs through it as p→q and C₂₃ as q→p, and an arc e of C₁₂ on P₁. By rule K a legal cycle N in C₁₂ ∪ C₂₃ avoids e and q→p. Without swaps N consists of two of the three paths. The available arcs are P₁ from s to t without e, P₂ from t to s, P₂ from s to t without q→p, and P₃ from t to s. No path from s to t is left. ∎

The same kind of argument shows that a cycle and its reverse are never both legal (take p→q and any other arc e in rule K).

**Lemma 27 (triangles).** Let (v a z) be legal and let D be a legal cycle through v→z. Then D = v z P a Q v with non-empty paths P and Q, and the cycles (z P a) and (a Q v) are legal.
*Proof.* Apply rule K with L = (v a z), p→q = z→v. For e = v→a the new cycle has no arc out of v, so it avoids v. It is not part of D, so it uses a→z, and it is a→z followed by the path of D from z to a. For e = a→z the new cycle has no arc into z, and it consists of v→a and the path of D from a to v. As swaps are banned, both paths have inner agents. ∎

**Lemma 28 (minimal opposite pairs).** Among all pairs (L, D) of legal cycles such that L contains p→q and D contains q→p for some p, q, take one for which L ∪ D has as few arcs as possible. Then L is the only legal cycle in L ∪ D that contains an arc p→q of L with q→p on D, D is the only one that contains the reverse of such an arc, and every other legal cycle in L ∪ D contains no arc whose reverse is in L ∪ D.
*Proof.* Let C ⊂ L ∪ D be legal and contain p→q. Then (C, D) is another such pair, so C ∪ D = L ∪ D, and C = L as in step (1) of the proof of rule K. The second statement is the same. For the third let K contain u→v with v→u in L ∪ D. No legal cycle contains both, so one of the two arcs is on L and the other one on D, and K is L or D. ∎

**Lemma 29.** Let B be an inclusion-maximal legal-free digraph, M the set of its missing arcs, and call a pair {x,y} *two-way* if both arcs are in B.
(a) B contains at least one arc of every pair.
(b) The graph H of the two-way pairs is connected.
(c) One can choose for every m ∈ M a legal cycle D_m such that m is its only arc in M, all its other arcs belong to two-way pairs, and no two-way pair is used in both directions by the cycles D_m together.
*Proof.* (a) If both arcs of {x,y} were missing, there would be legal cycles L in B + (x→y) and D in B + (y→x), and rule SC would give a legal cycle in B.
(b) Let U be a set of agents with 0 < |U| < n and no two-way pair between U and its complement. By (a) some arc m between U and its complement is missing. By Corollary 25 the legal cycle that m closes with B has only two-way arcs besides m. It crosses the border of U a second time, a contradiction.
(c) Treat the two-way pairs one after the other. At each step let B′ be B without the arcs that were removed before, and suppose that every m ∈ M closes a legal cycle with B′. For the next pair {p,q} either every m still closes a legal cycle with B′ − (p→q), or every m does so with B′ − (q→p): otherwise there are m, m′ ∈ M such that every legal cycle in B′ + m contains p→q and every legal cycle in B′ + m′ contains q→p. Let L and D be such cycles. By rule K some legal cycle lies in (L ∪ D) − {m, q→p} (note m ≠ m′, or no legal cycle in B′ + m could exist, as it would contain both arcs). It is contained in B′ + m′ and does not contain q→p, a contradiction. Remove the arc that can be removed. ∎

So the arcs of M together with the chosen direction of every two-way pair form a tournament T such that the reverse of T is legal-free, T − M is legal-free, and every arc of M lies in a legal cycle of T that contains no other arc of M.

**Lemma 30.** Let S be a set of agents that contains no legal cycle, u ≠ v two agents outside S, and x ≠ y agents in S. Let U = u→y P x→u and V = v→x Q y→v be cycles with P and Q inside S. Then U and V are not both legal.
*Proof.* Suppose both are legal. All agents accept only their successors on U and V. Agent y prefers its successor on U to v, x prefers its successor on V to u, and all others have any fixed order. An acceptable legal cycle contains u or v. The only arc into u comes from x, the only arc into v comes from y. So an acceptable legal cycle either contains u→y and x→u but not v (type U), or v→x and y→v but not u (type V), or it is u y v x (it contains y→v and x→u, hence u→y→v→x→u). All of them contain x and y, so an allocation has at most one cycle.
Let q be the agent before y on V. *First market:* q does not accept y. Then the only arc into y is u→y, so type V disappears. Among the legal cycles of type U let U\* be the one that is found by following the cycle from y and keeping at each agent only the cycles with the best object of this agent. No cycle K of type U blocks U\*: at the first agent (from y on) where K leaves U\* this agent is worse off on K. The cycle u y v x does not block U\*, because y gets v. So U\* is in the core. U\* blocks no trade, and it blocks u y v x (u and x have the same objects on both, y a better one, v and the other agents have nothing better). So in every core allocation y gets its successor on U.
*Second market:* q accepts y. Let V\* be the legal cycle of type V that is found in the same way starting at x. A cycle of type U and the cycle u y v x give x the object u, which is worse, and a cycle of type V does not block V\* for the same reason as above. So V\* is in the core, and y gets v there. The object y has improved and the worst core allotment of y has fallen, a contradiction. ∎

### 8.4 The splitting rule

**Lemma 31 (splitting).** Let D be a legal cycle that contains k→i→a, and let i→b be an arc with b on D, b ≠ i, a. So D = k i a ⇝ b ⇝ k, and we assume b ≠ k. Let x′→x be an arc of D on the segment b ⇝ k with x ≠ k (x′ = b is allowed). Suppose that

  P = (i→b ⇝ x′→i) and Q = (x ⇝ k→x)

are legal, where ⇝ are segments of D. Then the shortened cycle H = (i→b ⇝ k→i) is legal. (If x = k, the same holds with P alone: in market 1 agent k accepts nothing, only P and possibly D′ remain, P blocks every allocation without P, and the core is {{P}}. Market 2 is unchanged.)

*Proof.* Suppose H is banned. Agent i accepts b and a and prefers b. Agent x′ accepts x and i and prefers x. Agent k accepts i and x and prefers i. Every other agent of D accepts only its successor on D, and nobody else accepts anything. The acceptable cycles are determined by the choices of i, x′ and k. A cycle through i goes to a or to b. From b it reaches x′ and goes back to i or on to x and k, and from k to i or to x. So the acceptable cycles are D, H, P, Q, and the cycle D′ = (i→a ⇝ x′→i), legal or not.
*Market 2, as described.* D is in the core: the agents other than i have their first choice in D, so a blocking cycle keeps x′→x and k→i for its agents, and it needs i→b. That is H, which is banned. So i has a in some core allotment.
*Market 1, k does not accept i.* Then D and H are gone, and P, Q and possibly D′ remain. P and Q are disjoint. In Q every agent has its first acceptable choice. So Q blocks every allocation without Q. In {P, Q} agent i has its first choice, x′ has i, and x′ could only improve with x; a cycle through x′→x contains k→x, so it is Q, which does not contain x′. So {P, Q} is in the core. {Q} alone is blocked by P, and {Q, D′} by P (i improves, everybody else on P has the same object). So the core is {{P, Q}} and i gets b.
From market 1 to market 2 the object i improves for k, and the worst core allotment of i falls from b to a. ∎

*Use.* Let B be a digraph in which every cycle is legal, and D a legal cycle with exactly one arc k→i outside B, i→k ∈ B. By Lemma 31, if i has an arc of B into D at b and some later arc x′→x of D has x′→i ∈ B and k→x ∈ B, the shortened cycle is legal too, and so on until no such place is left. In the computations this is the reason why "all cycles of a strongly connected tournament T are legal" is compatible with only a few reversed arcs.

### 8.5 Contraction of an arc

For an arc x→y let F/(x→y) be this family on the agents N − {x,y} + z: take the legal cycles that use x→y or avoid both x and y, and replace x→y by z.

**Lemma 32 (contraction, one half).** If RI-worst never fails for F, then for F/(x→y) it can fail only for the object z.
*Proof.* Take a market for F/(x→y), and an agent i ≠ z whose worst core allotment falls when the object i improves for an agent k. Make a market for F: x accepts only y, y has the list of z, and x stands in the lists of all other agents where z stood. Nobody but x accepts y. An acceptable legal cycle that contains x or y contains x→y, so the acceptable legal cycles of the two markets correspond to each other, and so do the allocations. Agent x never has a choice, so the same cycles block. The change for k (k = z becomes k = y) is an improvement of the object i in F. So the worst core allotment of i falls in F. ∎

So let G be a family for which RI-worst fails at the object i. If all legal cycles of F inside some digraph arise from G by replacing agents *other than i* by paths, then RI-worst fails for F. This is why each of the rules X, T′, R asks for one segment that is a single agent.

**The other half is false.** F = {(0 1 3 4 5 2), (0 1 4 5)} never violates RI-worst, but F/(4→5) = {(0 1 3 4 2), (0 1 4)} does, at the object 4. *Why F is harmless:* both cycles contain 0, 1, 4 and 5, so an allocation is one cycle or no trade, and any acceptable cycle blocks no trade. The objects 1 and 5 are wanted by one agent each (0 and 4). If 1 or 5 becomes acceptable there, no cycle was acceptable before, so nobody can fall. Agents 0 and 4 have one possible object each, and they get it in every core allotment as soon as a cycle is acceptable; an improvement keeps acceptable cycles acceptable. Agents 3 and 2 trade only in the long cycle. Suppose 3 moves up for 1, or 2 moves up for 5, and before that the core was only the long cycle. Then the short cycle was unacceptable or blocked by the long one, and this stays so, because 1 or 5 now likes the long cycle at least as much as before. In F/(4→5) the agent 4 can improve for 1 and has itself a choice between 2 and 0. A program that is not published here ran through all preference profiles from the definitions and confirmed both statements. The referee confirmed them with [`exact.py`](audit-opus-every-n-2/exact.py) (option `contr`). This disproves the guess (supported by 29,493 contractions with n ≤ 6 in F, without an exception) that the families without failure are closed under contraction.

## 9. Every arc in a legal cycle of length at most 6 (computer-assisted, every n)

**Theorem 33.** Let n ≥ 4 and suppose that every ordered pair (b,c) lies on a legal cycle of length at most 6 that contains the arc b→c. Then strong RI holds if and only if nothing is banned or the legal cycles are exactly the cycles through one fixed agent. In all other cases RI-worst fails.

This is Theorem 5 with 6 in the place of 4. There is no bound on n, but the bound 6 on the length is needed for this proof: Conjecture 1, without it, stays open for every n ≥ 8. Two consequences:

* **Corollary 34.** A counterexample to Conjecture 1 has n ≥ 8 agents and an arc whose shortest legal cycle has length at least 7. (For n = 7 this uses Proposition 22.)
* **Corollary 35.** *Step C* is the statement that the graph Γ of the legal swaps is connected if every arc is usable and RI-worst never fails. Its first half says that some swap is legal. Under a bound on the length it is true: if every arc lies on a legal cycle of length at most 6 and RI-worst never fails, then Γ is connected. In particular some swap is legal. (In both families of the theorem Γ is connected.)

*Proof.* "If" is Theorem 2 of [proof.md](proof.md). For "only if" let RI-worst never fail. Write d(e) for the length of the shortest legal cycle through the arc e, and let L ≤ 6 be the largest value of d. If L ≤ 3, use Theorem 4 of [proof.md](proof.md). Otherwise name an arc with d = L by 0→1 and a shortest legal cycle through it 01…(L−1). So

 (∗) 01…(L−1) is legal, and every cycle through 0→1 with fewer than L agents is banned,

and every arc lies on a legal cycle with at most L agents. We derive a contradiction for L = 4, 5, 6 with a finite tree of cases for each L.

**What a node is.** A node has a finite set K of *named* agents, a set of cycles on K that are known to be legal, and a set of banned *patterns*. A pattern is a cycle in which some places hold named agents and the other places hold wildcards. "The pattern is banned" means: every cycle that arises when the wildcards are replaced by different agents that do not occur by name in the pattern is banned. At the root K = {0,…,L−1}, and the knowledge is (∗).

**What happens at a node.** The certificate names an arc e between two named agents. Some legal cycle with at most L agents contains e. Up to the names of the agents outside K it is one of finitely many *witness types*: e, followed by a list of at most L−2 places, each one a named agent or "new". The types are treated one after the other, and a type with r new agents comes after all types with fewer new agents that arise from it when a new place gets the name of an agent in K. For each type there are three possibilities.

1. It is an instance of a banned pattern.
2. It is *refuted*: if it were legal, instances of rules X, T′, R, N⁺ or K, together with the banned patterns, would give a contradiction.
3. It becomes a child of the node. There the witness is legal, its new agents have names, and all types treated earlier at this node are banned patterns. A child may forget a named agent. Then all facts that mention this agent are dropped.

*Why a treated type may be used as a banned pattern.* Let a type with new places be refuted, or be excluded because its child is contradictory. The argument holds for every choice of agents outside K. If one of the places is held by an agent of K, we have a type with fewer new places, and that one is banned already. So the type is banned for all agents that do not occur in it by name. That is what the pattern says. This also covers agents that were forgotten, because a refutation uses only facts that are still listed.

*Why there is no bound on n.* The new agents are arbitrary different agents outside K. If n is small and they do not exist, the case is empty.

If every type at every node is excluded, no legal cycle with at most L agents contains the arc e of the root, a contradiction.

**One leaf ends differently.** In the tree for L = 6 there is a node with K = {0,…,5} at which every one of the 30 arcs between named agents lies on a known legal cycle inside K. (The cycles 012345, 051243, 034125, 053421, 021435, 043215, 054312, 052134 cover all 30.) Restrict the family to the legal cycles inside K. RI-worst still never fails (let the agents of K accept only agents of K), and every arc inside K is usable. By Conjecture 1 for six agents, which is a certified computation (`checks/check_usable.py 6`, result 5 in [README.md](README.md)), the restricted family is full or a hub family. Then 0→1 lies on a legal cycle with at most 3 agents, against (∗). So for L = 6 the theorem rests on that computation for n = 6 too. The trees for L = 4 and L = 5 do not need it.

**The certificates.** They were found by a search program that is not published here. It is not trusted and not needed for the check.

| L | file | nodes | refuted types | different rule instances | families tried for them |
|---|---|---|---|---|---|
| 4 | `c4.json` | 11 | 102 | 111 | 226 |
| 5 | `c5.json` | 41 | 2,652 | 1,445 | 4,420 |
| 6 | `c6-1.jsonl.xz`, `c6-2.jsonl.xz` | 349 | 227,184 | 24,180 | 162,570 |

The files are in `checks-every-n/`. There, `python3 check_tree6.py FILE` checks a tree. The tree for length 6 is in two parts, and both must be given in order: `python3 check_tree6.py c6-1.jsonl.xz c6-2.jsonl.xz` (about 14 minutes with 4 processes on a quiet machine). The program refuses missing, repeated or exchanged parts, and it compares the numbers in the table with the numbers it finds. It uses only the standard library and takes nothing from the prover but the certificate. It does the following.

* It lists all witness types of length 2 to L for the arc of each node by itself and compares.
* It checks the order condition above by looking up every replacement of a wildcard by a named agent among the bans.
* It checks every rule instance *from the definition of the strong core*, not from the proofs in sections 1 and 8. An instance is a clause "these cycles legal ⇒ one of those is legal". For every family of legal cycles on the union digraph that contradicts the clause, the program looks through the preference profiles on the union digraph until it finds two markets that differ by one improvement and lower the worst core allotment. So for Theorem 33 rules X, T′, R, N⁺ and K do not have to be trusted for every n: only the instances matter.
* It derives each contradiction again by unit propagation and case splits.

*The smallest tree, for a reader.* For L = 5, *if no swap is legal*, a tree with five nodes is enough, and no new agents get a name. It is shown only as an illustration, and its certificate is not published here. The proof of Theorem 33 uses the tree with 41 nodes. Each line gives the witness types that survive; all others are refuted.

| Node | known legal | arc | surviving types |
|---|---|---|---|
| 1 | 01234 | 4→2 | 423 → node 2 |
| 2 | 01234, 423 | 0→2 | 0231 → node 3, 0234 → node 4 |
| 3 | 01234, 423, 0231 | 3→2 | none |
| 4 | 01234, 423, 0234 | 0→3 | 034 → node 5 |
| 5 | 01234, 423, 0234, 034 | 4→3 | none |

*Test of the checker.* `python3 mutate6.py c4.json` damages the certificate for L = 4. All 128 removals of a witness type, 112 false claims that a type is already banned, 102 removals of all rule instances of a type, 594 removals of a conclusion of a rule instance and 10 removals of a child are rejected. 107 of 362 removals of a *single* rule instance are rejected. The others are harmless, because the certificates contain redundant instances: in the same run every verdict of the routine that derives contradictions was compared with a plain enumeration of all truth values (110,225 times, always equal).

A rejection counts only if the checker itself gives a reason. A crash does not count.

## 10. A transversal of two agents

**Lemma 36.** Let RI-worst never fail, let no swap be legal, and let u ≠ v be two agents such that S = N − {u,v} contains no legal cycle and all arcs between u and S are usable. Suppose that some legal cycle avoids v. Let A be the set of all s ∈ S such that u→s lies on a legal cycle that avoids v, and Z the set of all s ∈ S such that s→u lies on such a cycle.
(a) A ∩ Z = ∅.
(b) Let x→u→b lie on a legal cycle L. If x ∈ A, then b ∈ A. If b ∈ Z, then x ∈ Z.
(c) |A| ≥ 2 and |Z| ≥ 2. In particular n ≥ 6.

*Proof.* A and Z are not empty, because a legal cycle that avoids v passes u (S contains none).
(a) Let s ∈ A ∩ Z. Take a legal cycle through u→s and one through s→u, both without v. Every legal cycle in their union passes u. By Corollary 23 the swap (us) is legal, a contradiction.
(b) Let x ∈ A, and let D be a legal cycle through u→x that avoids v. If L avoids v, then b ∈ A by definition. Otherwise let e be the arc of L that leaves v. It is not on D. Rule K for L (through x→u) and D (through u→x) gives a legal cycle in (L ∪ D) − {e, u→x}. No arc of this digraph leaves v, so the cycle avoids v. It is not inside S, so it passes u, and the only arc that is left from u is u→b. So b ≠ v and b ∈ A. For the second statement let b ∈ Z, and let D be a legal cycle through b→u that avoids v. If L avoids v, then x ∈ Z. Otherwise rule K for L (through u→b), D (through b→u) and the same e gives a legal cycle that avoids v and b→u. It passes u, and the only arc into u that is left is x→u. So x ≠ v and x ∈ Z.
(c) Let s ∈ A. As s→u is usable, some legal cycle contains s→u→b, and b ∈ A by (b). As no swap is legal, b ≠ s. The same argument with (b), second part, gives |Z| ≥ 2. ∎

It would be useful to know that this situation is impossible, that is: *under the hypotheses on S and u, every legal cycle passes v* (then Theorem 7 or Corollary 23 applies at v). A solver refutes the negation for n = 5, 6, 7. For every n this is open, see D3 in [CONJECTURES.md](CONJECTURES.md).

**Lemma 37 (swaps on a shortest cycle).** Let RI-worst never fail, let C be a shortest legal cycle through an arc e, and let a, b be two agents of C that are not neighbours on C. Then the swap (ab) is banned.

*Proof.* Suppose (ab) is legal. It meets C in the two single agents a and b. Write C = a P b Q a with non-empty paths P and Q. Rule X makes (a P b) and (b Q a) legal. One of them contains e, because e is an arc of C, and it is shorter than C. ∎

*Use.* By Corollary 34 a counterexample to Conjecture 1 has a legal cycle with at least 7 agents on which only neighbours can have a legal swap.

**Lemma 38 (domination; Theorem 8 for families without legal swaps).** This is the argument of Theorem 8, applied to the first half of Step C alone. Let n ≥ 4 be the smallest number for which there is a family of legal cycles on n agents with all arcs usable, no legal swap, and RI-worst never failing. Then for every agent v there is an arc a→b with a, b ≠ v such that every legal cycle through a→b passes v.

*Proof.* n ≥ 8, because Conjecture 1 holds for n = 4 to 7 (result 5 in [README.md](README.md) and Proposition 22). So n − 1 ≥ 4. Restrict the family to the legal cycles that avoid v. RI-worst still never fails (let v accept only itself, and let nobody accept v), and no swap is legal. By the choice of n some arc a→b between two agents of N − {v} is not usable in the restricted family. It is usable in the whole family. ∎

*Use.* If two agents whose arcs are all usable can never dominate in this way, no such family exists, and the first half of Step C follows for every n. See D7 in [CONJECTURES.md](CONJECTURES.md).
