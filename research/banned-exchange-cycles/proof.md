# Proofs

> *Written by an AI agent, read step by step by one AI referee, whose correction in Section 4 has been applied, read once more by the coordinating AI session, and checked step by step by a second AI referee, who found a small hole in the proof of part 1 of Theorem 3 (now closed). No human has read it. Results have the same numbers as in [README.md](README.md), where the parts are called "results". Theorem 2 is known in substance, see the note there.*

## 0. Setting

Agents N = {0,…,n−1}; agent a owns object a. Each agent has a strict list of the objects it prefers to its own, best first
("acceptable" objects), then its own object. Everything after its own object is irrelevant here. a→b means that a receives
object b. A trading cycle has length at least 2. A set F of cycles is **banned** and the others are **legal**.

An **allocation** is a permutation z of N in which every nontrivial cycle is legal and every agent gets an acceptable object or its own.
A legal cycle c **blocks** z if every agent on c likes its object on c at least as much as its object in z, and at least one likes it more.
The **strong core** core(R) is the set of unblocked allocations. (A coalition that redistributes its own objects by legal cycles, nobody
worse and someone better, contains a blocking cycle, namely the cycle of a strictly better member. So coalition blocking is the same thing.)
Banned cycles are not available to blocking groups. What changes if they are is in [other-readings.md](other-readings.md).

R′ is an **improvement for i** if object i moves up, or becomes acceptable, in some other agents' lists and nothing else changes.
When both cores are nonempty, write best and worst for agent i's best and worst core allotment.

* **RI-best**: best never falls. **RI-worst**: worst never falls. **Strong RI**: both.
* A **sharp failure**: both cores have exactly one allocation, and i is strictly worse off after the improvement.
  This breaks RI-best and RI-worst together.

Notation: 0321 is the cycle 0→3→2→1→0, and (03)(12) is the allocation made of two swaps.
An arc a→b is acceptable if b is on the list of a, and a cycle is acceptable if all its arcs are.

**Padding.** Adding agents who accept nothing, and whose objects nobody accepts, changes no core and no comparison. So a failure on a
subset of the agents gives a failure on N with the same F.

## 1. Theorem 1: all swaps stay legal

**Theorem 1.** Let n ≥ 4 and let F contain only cycles of length at least 3.
1. If F = ∅, strong RI holds. (Biró, Klijn, Klimentova and Viana.)
2. If F is the set of all cycles of length at least 3, RI-best holds (known, pairwise exchange) and RI-worst fails (known).
3. For every other F there is a sharp failure.

So banning any single cycle of length k ≥ 3 gives a sharp failure for every n ≥ max(4,k).

### 1.1 Two pairs of profiles

**P1** (improved agent 0). Before: 0: 3 1; 1: 2; 2: 1 3; 3: 2 1 0. After: the same except 1: 0 2.

**Lemma 1.** If 0321 is banned, 031 is legal and the swaps are legal, then P1 is a sharp failure, whatever the status of other cycles. Agent 0 falls from object 3 to object 1.

*Before.* Agents 1 and 2 are each other's first choice, so the swap (12) blocks every allocation not containing it. Once (12) is fixed, 0 and 3
accept each other and nothing else is left, so (03) blocks unless it is used. Hence the only candidate is x = (03)(12). In x only agent 3 lacks its first choice.
A blocking cycle would contain 3→2 or 3→1 and then only the arcs 1→2, 2→1, so it could not return to 3. So core = {x}.

*After.* Let y = (01)(23). In y agents 1 and 3 have their first choices. A blocking cycle contains 0→3 or 2→1. After 0→3 it must continue 3→2 and then 2→1 (3 is taken), 1→0. After 2→1 it must
continue 1→0 and then 0→3 (0→1 would repeat 1), 3→2. Both are 0321, which is banned. So y is in the core. Let z be any core allocation.
 - If z₃ ≠ 2, the swap (23) makes 3 strictly better, so 2 must be strictly worse in it: z₂ = 1. If z₁ = 0, then 0 must get 3 (object 1 is taken), and 3 must get 2,
   a contradiction. So z₁ = 2, z = (12) or (12)(03). Then 031 blocks: 0 gets its first choice, 1 gets its first choice instead of 2, and 3 gets 1 instead of 0 or its own object.
 - If z₃ = 2 and z₁ ≠ 0, the swap (01) makes 1 strictly better, so z₀ = 3. Then 2 must get 1 (3 is taken), so 1 cannot get 2, and 1 must
   get 0, a contradiction.
 - If z₃ = 2 and z₁ = 0: if z₀ = 3 then z₂ = 1 and z is the banned 0321. So z₀ = 1, z₂ = 3, z = y.

So core = {y}, and agent 0 prefers 3 to 1. ∎

**P2** (improved agent 2). Before: 0: 3; 1: 3 0; 2: 1 0 3; 3: 2 1. After: the same except 0: 2 3 and 1: 3 2 0.

**Lemma 2.** If 0321 is legal, 132 is banned and the swaps (02), (12), (13), (23) are legal, then P2 is a sharp failure, whatever the status of other cycles. Agent 2 falls from object 1 to object 0.

*Before.* Let x = 0321. Agents 0, 2, 3 have their first choices, and 1 has its second. A blocking cycle contains 1→3, 3→2, 2→1, which is 132, banned. So x is in the core.
If z ≠ x is in the core, x does not block it, so z₁ = 3. If z₃ = 1, then 0 (who accepts only 3) keeps its object, so does 2, and (23) blocks. If z₃ = 2, then z₂ = 1 gives the
banned 132, z₂ = 0 is impossible because 0 accepts only 3, which is taken, and z₂ = 3 is taken. So core = {x}.

*After.* Let y = (02)(13). Agents 0 and 1 have their first choices. A blocking cycle contains 2→1 or 3→2. After 2→1 come 1→3 and 3→2. After 3→2 comes 2→1 (2→0→2 never returns to 3), 1→3. Both are 132, banned. So y is in the core. Let z be any core allocation.
 - z₁ = 3, z₃ = 1: only 0 and 2 remain, and (02) blocks unless used. So z = y.
 - z₁ = 3, z₃ = 2: z₂ = 1 is the banned 132. z₂ = 0 is impossible, because both objects 0 accepts are taken.
 - z₁ ≠ 3: (13) makes 1 strictly better, so 3 must be strictly worse in it: z₃ = 2. If z₂ = 3, then z₀ = 0 and (02) blocks. If z₂ = 1, agent 1 gets 0 and z = 0321,
   and if z₂ = 0, agent 0 gets 3 and 1 is alone. In both cases (12) blocks: 1 gets 2 instead of 0 or its own object, and 2 gets its first choice.

So core = {y}, and agent 2 prefers 1 to 0. ∎

### 1.2 Subdividing an arc

Let R be a market containing agents a ≠ b, and add new agents m₁,…,m_r. In a's list replace object b by object m₁. Agent m_t accepts only m_{t+1}, and m_r accepts only b.
Write sub(c) for the cycle obtained from c by replacing the arc a→b, if c uses it, by a→m₁→…→m_r→b. Given a set of legal cycles in the new market, call c legal in the old one exactly when sub(c) is legal.

**Lemma 3.** c ↦ sub(c) is a bijection between acceptable cycles of the two markets. It induces a bijection between allocations, which preserves cores and the comparisons of all old agents (object m₁ standing for b in a's list).
If R′ is an improvement of R for i and i ≠ b, the subdivided profiles are also an improvement for i.

*Proof.* A new agent has one acceptable object, and only one agent accepts its object, so a cycle through one m_t contains the whole path. This gives the bijections. Suppose sub(c) uses the path. The new agents are never worse off on it.
If one is strictly better off, it was unmatched, so a did not receive m₁ before, and since a is not worse off it is strictly better off too. So sub(c) blocks sub(z) exactly when c blocks z. The last claim holds because the only replaced object is b ≠ i, and the lists of the new agents do not contain i. ∎

### 1.3 Proof of part 3

Let F ≠ ∅ contain only cycles of length ≥ 3, not all of them. By omitting one agent from a 4-cycle we get four 3-cycles, its **shortcuts**.

*Step 1: some 4-cycle has a different status from one of its shortcuts.* The rotations of 0321 make all four omissions equivalent. If the 4-cycle is banned and the shortcut legal, relabel them as 0321 and 031 and use Lemma 1. If the 4-cycle is
legal and the shortcut banned, relabel them as 0321 and 132 and use Lemma 2. Pad.

*Step 2: otherwise.* All 3- and 4-cycles have the same status. Indeed, on four agents the 4-cycles 0123, 0132, 0213, 0231, 0312, 0321 have shortcuts {012,013,023,123}, {012,013,032,132}, {013,021,023,132}, {021,023,031,123}, {012,031,032,123}, {021,031,032,132}.
Each of the last five sets meets an earlier one and together they contain all eight 3-cycles. Two 4-sets of agents with three common agents share 3-cycles, and any two 4-sets are joined by a chain of such pairs.

Since F is neither empty nor everything, there is a cycle C of length at least 5 whose status differs from that common status. Take C as short as possible, of length k ≥ 5. All cycles of length 3,…,k−1 have the common status.

*Case I: the 3- and 4-cycles are legal and C is banned.* Subdivide the arc 0→3 in P1 with r = k−4 new agents, named so that sub(0321) = C. The improved agent is 0 ≠ 3, so Lemma 3 applies. In the old market 0321 is banned. The cycle 031 is legal because sub(031) has length k−1. The swap (03) is legal because sub((03)) has
length k−2 ≥ 3. The other swaps are not changed. Lemma 1 gives a sharp failure on k agents. Pad.

*Case II: the 3- and 4-cycles are banned and C is legal.* Subdivide the arc 0→3 in P2 in the same way, with sub(0321) = C. The improved agent is 2 ≠ 3. In the old market 0321 is legal, 132 does not use the arc 0→3 and is banned, and the swaps (02), (12), (13), (23) do not use it and are legal. Lemma 2 gives a sharp failure. Pad. ∎

(In both cases other cycles that use the arc 0→3 may have any status, which the lemmas allow.)

For part 2, RI-worst fails for n ≥ 4 through: 0: 1 3; 1: 2 0; 2: 3 1; 3: 2, changed to 3: 0 2. The core goes from {(01)(23)} to {(01)(23), (03)(12)}, so the worst allotment of agent 0 falls from 1 to 3 (rule M below, with ring 0,1,2,3).

## 2. Theorem 2: a condition that guarantees RI

*This theorem is known in substance. Take the allocations made of legal cycles as the feasible set. By [Takamiya (2003)](https://doi.org/10.1007/s003550200169), a selection from an essentially single-valued core is coalition strategy-proof for strict preferences. By [Ehlers (2023,](https://doi.org/10.2139/ssrn.4581876) [2026)](https://doi.org/10.1287/mnsc.2025.00052), individual rationality, strategy-proofness and nonbossiness imply respecting improvement on the strict domain. We read both only as abstracts. The proof below is direct and needs neither.*

**Theorem 2.** If, for a given F, the strong core has exactly one element for every profile, then strong RI holds.

*Proof.* Let φ(R) be the core allocation. Suppose R′ improves i, x = φ(R), x′ = φ(R′), and i prefers xᵢ to x′ᵢ. In particular xᵢ ≠ i. Shorten i's list, in both profiles, to the objects it likes at least as much as xᵢ, and call the results Q and Q′.
Shortening i's list removes only cycles that i likes less than x, so x is still in the core: φ(Q) = x. Let z = φ(Q′).

If zᵢ ≠ i, then i likes zᵢ at least as much as xᵢ. A cycle blocking z under R′ gives i, if it contains i, something at least as good as zᵢ, hence an object still on the short list. So it would block z under Q′. Hence z is in the core of R′, z = x′, and x′ᵢ = zᵢ is at least as good as xᵢ, a contradiction.

If zᵢ = i, nobody else holds object i in z, so z is an allocation under Q. If a cycle blocks z under Q, it also does so under Q′: only object i has moved, and it is higher under Q′. So z is in the core of Q, z = x, and xᵢ = i, a contradiction. ∎

**Two families that satisfy the condition.** (Arc bans are known. For the hub family we make no claim of newness: [Pápai (2007)](https://doi.org/10.1016/j.jet.2005.05.012) restricts trades so that the core is unique, and we could not get its full text.)
* *Arc bans.* The legal cycles are all cycles of a fixed digraph. This is an unrestricted market with shorter lists, where the core is the single top-trading-cycles allocation.
* *The hub family.* The legal cycles are exactly the cycles through one fixed agent 0.

*Proof for the hub family.* An allocation is one cycle through 0 or no trade. If no acceptable cycle contains 0, no trade is the only allocation. Otherwise build C₀ = 0→u₁→u₂→… greedily: having reached u_t by a path from 0, let u_{t+1} be u_t's best object such that the path can still be completed to an acceptable simple cycle through 0.
A cycle D through 0 that blocks C₀ must agree with it step by step, since no agent has a better completable choice; so D = C₀, and C₀ is in the core. No trade is blocked by C₀. Let D ≠ C₀ be another acceptable cycle through 0, and let u_t be the first agent where they differ. It prefers its object on C₀. Follow C₀ from u_t to the first agent w that lies on D after u_t, or w = 0, and then follow D from w to 0.
With the common part from 0 to u_t this is a simple cycle through 0. Agents on the common part and on the last part have the same object as in D, u_t is strictly better off, and the agents between u_t and w do not trade in D. So it blocks D. ∎

## 3. Theorem 4: every arc in a short legal cycle

(Theorem 3, on a single banned swap, is in Section 4.)

**Theorem 4.** Let n ≥ 4 and suppose that for every ordered pair (b,c) some legal cycle of length 2 or 3 contains the arc b→c. Then strong RI holds if and only if F = ∅ or the legal cycles are exactly the cycles through one fixed agent. In all other cases RI-worst fails for strict preferences and nonempty cores.

**Corollary.** Let n ≥ 4. If F is nonempty and has at most n−2 cycles, RI-worst fails.
*Proof.* The arc b→c lies in one swap and n−2 three-cycles, n−1 cycles in all, so one of them is legal. The hub family bans at least the C(n−1,2) > n−2 swaps among the other agents, so F is not that family. ∎

"If" is Theorem 2. For "only if" assume RI-worst never fails. We use three rules.

### 3.1 Three rules

**Rule X.** Let C and D be legal cycles that have exactly two agents b, c in common and no common arc. Then both "hybrids" are legal: C from b to c followed by D from c to b, and D from b to c followed by C from c to b.

*Proof.* By exchanging the names C and D it is enough to treat the first hybrid H. Suppose H is banned. All agents on only one of the cycles accept just their successor. Agent b prefers its successor on C to that on D, and c prefers its successor on D to that on C. The acceptable cycles are C, D, H and the other hybrid H′.
Neither C blocks D (c would be worse) nor D blocks C (b would be worse). H′ gives b and c their second choices and so blocks neither, while C blocks H′ and no trade: b is strictly better, c the same, the others at least as well off. No two of these cycles are disjoint. So the core is {C, D}.
Now let the agent before b on D not accept b. This destroys D and H, and leaves C and possibly H′. The core is {C}. Going from this profile to the previous one improves b, whose worst core allotment falls from its first to its second choice. ∎

**Rule T.** If both cyclic orders of three agents a, b, c are legal, at least two of the three swaps among them are legal.

*Proof.* Suppose (ab) and (bc) are banned (the other cases are relabellings). Lists: a: b c; b: a c; c: b a. The acceptable legal cycles are C = a→b→c→a, D = a→c→b→a and possibly (ac). C gives a, D gives b and c their first choices, so neither blocks the other. (ac) gives a and c their second choices, so it blocks neither, and C blocks it and no trade.
So the core is {C, D}. If b does not accept a, only C and possibly (ac) remain and the core is {C}. Making a acceptable to b improves a, whose worst core allotment falls from b to c. ∎

**Rule M.** If k ≥ 4 is even and the swaps (v₁v₂), (v₂v₃), …, (v_k v₁) are legal, then the cycle v₁→v₂→…→v_k→v₁ is legal.

*Proof.* Suppose it is banned. Every agent accepts its successor on the ring first and its predecessor second. The acceptable legal cycles are the swaps and possibly the reverse ring, which gives everyone the second choice and is blocked by any swap. So a core allocation is a set of disjoint swaps. If v_{j+1} is unmatched, the swap (v_j v_{j+1}) blocks: v_j gets its first choice. So nobody is unmatched,
and only the two perfect matchings M₁ ∋ (v₁v₂) and M₂ ∋ (v_k v₁) remain. A swap (v_j v_{j+1}) outside such a matching makes v_{j+1} worse off, and the reverse ring makes some agents worse off, so both are in the core.
Now let v_k not accept v₁. The swap (v_k v₁) disappears. As before v₂,…,v_k are all matched in a core allocation, their number is odd, so v₁ is matched, with v₂. The core is {M₁}. Making v₁ acceptable to v_k improves v₁, whose worst core allotment falls from v₂ to v_k. ∎

### 3.2 Combinatorial part

Write b ~ c if the swap (bc) is legal. A *triangle* is a legal 3-cycle, and "apex h for b→c" means that b→c→h→b is legal.

**(A) If b ≁ c, there is one agent h, the apex of {b,c}, with: b→c→h→b and c→b→h→c are legal, no other 3-cycle containing b and c is legal, and h ~ b, h ~ c.**
By hypothesis b→c has some apex h and c→b some apex k. If h ≠ k, the two triangles share exactly b and c, and rule X makes the swap (bc) legal. So h = k for every choice. Rule T gives two of the three swaps, which must be (bh) and (ch).

**(B) If all swaps are legal, F = ∅.** Even cycles of length ≥ 4 are legal by rule M. Let v₁→…→v_k→v₁ be an odd cycle. If k < n, take another agent m. The even cycle v₁→m→v₂→…→v_k→v₁ and the swap (v₁v₂) share exactly v₁ and v₂, and rule X gives the odd cycle. If k = n, then k ≥ 5. The even cycle v₁→…→v_{k−1}→v₁
and the 3-cycle v₁→v_{k−1}→v_k→v₁, legal by the case k = 3 < n, share exactly v₁ and v_{k−1} and no arc. Rule X gives the odd cycle.

From now on some swap is banned. A *common neighbour* of b and c is an agent w with w ~ b and w ~ c. By (A) the apex of {b,c} is one.

**(C) If b ≁ c, the apex h is their only common neighbour.** Suppose w ≠ h is another one. By rule M on the ring b,w,c,h, the cycles b→w→c→h→b and b→h→c→w→b are legal.

 * *w ~ h.* The cycle b→h→c→w→b and the swap (hw) share exactly h and w, so rule X makes h→w→b→h legal.
 * *w ≁ h.* Let z be the apex of {h,w}. If z is neither b nor c, the cycle h→b→w→c→h and the triangle h→w→z→h share exactly h and w and no arc, so h→w→c→h is legal and {h,w} has the second apex c, contradicting (A). So z is b or c. By symmetry let z = b. Then h→w→b→h is legal.

In both cases h→w→b→h is legal (in the case z = c, exchange b and c everywhere). It shares exactly h and b, and no arc, with the legal b→c→h→b. So b→c→h→w→b is legal. This shares exactly c and w, and no arc, with the swap (cw), so w→b→c→w is legal. Then w is a second apex of {b,c}, contradicting (A).

**(D) If b ≁ c with apex h, every agent w other than b, c, h satisfies w ≁ b and w ≁ c.** By symmetry suppose w ~ b. By (C), w ≁ c.

 * *w ~ h.* Then h is a common neighbour of w and c, so it is the apex of {w,c}. The triangles h→b→c→h and h→c→w→h share exactly h and c and no arc, so h→b→c→w→h is legal. It shares exactly b and w, and no arc, with the swap (bw), so b→c→w→b is legal, contradicting (A).
 * *w ≁ h.* Let k be the apex of {w,c}. Then k ≠ h, and k ≠ b because k ~ c. By (C) k ≁ b. Also k ≁ h: otherwise h is an agent with h ~ c, h ≁ w, h ~ k, and the previous bullet, applied to the pair {c,w} with apex k and the agent h, gives a contradiction. So the legal swaps among these five agents form the ring b–w–k–c–h–b. Rename the agents 0,1,2,3,4 around the ring.
   By (C) the apex of two agents at distance two on the ring is the agent between them. So 0→1→2→0 and 2→1→3→2 are legal. They share exactly 1 and 2 and no arc, and rule X makes 0→1→3→2→0 legal. This and the triangle 0→3→4→0 share exactly 0 and 3 and no arc, so 0→3→2→0 is legal. Then 3 is a second apex of {0,2}, contradicting (A).

**(E) The legal swaps form a star with centre h.** Take b ≁ c with apex h. By (D), every other agent w is not a neighbour of b, so h is the only neighbour of b. The apex of {b,w} is a neighbour of b, so it is h, and w ~ h. If w′ is a further agent, (D) applied to {b,w} gives w′ ≁ w.
So every agent is a neighbour of h and there are no other legal swaps. By (A) and (C), for any two agents x, y other than h, both 3-cycles on {h,x,y} are legal and no other 3-cycle contains x and y.

**(F) No cycle avoiding h is legal.** For lengths 2 and 3 this is (E). If z₁→z₂→…→z_k→z₁ avoids h, is legal and k ≥ 4, it shares exactly z₁ and z₂, and no arc, with the triangle h→z₂→z₁→h. Rule X makes the swap (z₁z₂) legal, contradicting (E).

**(G) Every cycle through h is legal.** Lengths 2 and 3 are in (E). For k ≥ 3, assume length k is done. The cycle h→z₁→…→z_{k−1}→h and the triangle h→z_{k−1}→z_k→h share exactly h and z_{k−1} and no arc. Rule X makes h→z₁→…→z_k→h legal.

By (F) and (G) the legal cycles are exactly those through h. ∎

## 4. Theorem 3: one banned swap

**Theorem 3.** Let F = {(ab)}, a single swap.
1. For every strict profile the core has one or two elements.
2. If n = 3, strong RI holds.
3. If n ≥ 4, RI-worst fails.
4. If n ≥ 5, RI-best fails too.
5. If n = 4, RI-best holds, and there is no sharp failure. *(Exhaustive computation only.)*

*Proof of 1.* Run top trading cycles. In the current set S of agents, each agent points to its best object in S (possibly its own). A legal cycle of such pointers, or an agent pointing to itself, belongs to every core allocation, because otherwise it blocks. No blocking cycle can touch it except itself. So remove it. Cores correspond under this step.
If this never gets stuck, the core has one element. It gets stuck only when a and b point to each other and every other pointer path in S leads to a or b. Let S_a be the set of agents whose path reaches a before b (including a), and S_b the rest. Let α be a's best object in S other than b, and β b's best object in S other than a (own objects allowed).

Let C_a be the cycle a→α→…→a along pointers if α ∈ S_a (or a alone if α = a), and C_b similarly if β ∈ S_b. If α ∈ S_b, let C₁ be a→α→…→b→a. If β ∈ S_a, let C₂ be b→β→…→a→b. All are legal: C₁ and C₂ have length at least 3. In C_a everyone but a has its first choice in S and a has its second. In C₁ everyone but a has its first choice, and in C₂ everyone but b. So C_a or C₁, if defined, blocks z unless z contains it or gives a object b.
The same holds for C_b, C₂ and b. Finally, z cannot give a object b and b object a, because (ab) is banned.

 * *α ∈ S_a, β ∈ S_b.* If z gives a object b, it does not give b object a, so it contains C_b. In C_b object b goes to an agent of S_b, not to a, a contradiction. So z does not give a object b, and symmetrically does not give b object a. Hence z contains C_a and C_b.
 * *α, β ∈ S_b.* If z gives a object b, then as before it contains C_b, a contradiction. So z contains C₁. The case α, β ∈ S_a is symmetric, and z contains C₂.
 * *α ∈ S_b, β ∈ S_a.* If z does not give a object b, it contains C₁. If it does, it does not give b object a, so it contains C₂.

Conversely, let z contain the listed cycles, and let E be a legal cycle that touches one of them and weakly blocks z. Every agent of the listed cycles other than a and b already has its first choice in S. So does b in C₁ and a in C₂. Hence E follows the listed cycle, and is equal to it and blocks nothing, unless it contains a→b or b→a.
Suppose it contains a→b; the other case is the same with a and b exchanged. If z contains C₂, then a already has object b, and b must get β or a. Object a would give the banned swap, and after b→β the cycle E follows C₂, so it is equal to C₂ and blocks nothing. Otherwise a→b is an improvement for a, so z contains C_a or C₁. If z contains C₁, then b keeps its first choice a and E is the banned swap. If z contains C_a and C_b, then b must get β or a. Object a would again give the banned swap, and after b→β the cycle runs along C_b back to b without visiting a. Both are impossible.
So the listed cycles are never touched by a blocking cycle. Remove them. Both a and b are then gone, so the rest is an unrestricted market with exactly one core allocation. The core has one element in the first two cases and exactly two in the third. ∎

*Proof of 2.* With n = 3 the legal cycles are exactly those through the third agent. This is the hub family, and Theorem 2 applies.

*Proof of 3.* The Corollary to Theorem 4, or directly, with a,b = 0,1: 0: 1 2; 1: 3; 2: 1; 3: 0, changed to 1: 0 3. The acceptable legal cycles are C = 0→1→3→0, E = 0→2→1→3→0 and, after the change, D = 0→2→1→0. Every two of them share agent 0, so an allocation contains at most one of them, and each of them blocks no trade. C blocks E: agent 0 gets 1 instead of 2, and agents 1 and 3 keep their objects. E blocks neither C (agent 0 would be worse off) nor D (agent 1 would be worse off). C does not block D (agent 1 would be worse off), and D does not block C (agent 0 would be worse off). So the core goes from {C} to {C, D}, and agent 0's worst allotment falls from 1 to 2.

*Proof of 4.* Let a,b = 0,1 and take 0: 1 2; 1: 0 4; 2: 1; 3: 4; 4: 0 3, changed to 2: 3 1. The improved agent is 3. The acceptable cycles before are the banned (01), C₁ = 0→2→1→0, C₂ = 0→1→4→0, 0→2→1→4→0 and (34).
C₁ together with (34) is in the core: only agents 0 and 4 lack their first choices, so a blocking cycle contains 0→1 or 4→0. After 0→1 comes 1→0 (banned) or 1→4, which is worse for 1. After 4→0 comes 0→1, excluded in the same way, or 0→2→1→0, which does not return to 4. So 3 gets object 4, its first choice.
After the change 2→3 is also available. It is followed by 3→4, so the only new cycle is 0→2→3→4→0. A core allocation giving 4 to agent 3 contains (34) or 0→2→3→4→0. The latter is blocked by C₂: 0 gets 1 instead of 2, 1 was alone, 4 keeps 0. If z contains (34), then 0, 1, 2 can trade only through C₁. If they do not, they are alone and C₂ blocks (4 gets 0, its first choice). If they do, 0→2→3→4→0 blocks: 0 keeps 2, 2 gets 3 instead of 1, 3 keeps 4, and 4 gets 0 instead of 3.
So agent 3 gets nothing in every core allocation after the change, and the core is not empty by part 1. Its best allotment falls from 4 to its own object. Pad for larger n. ∎

## 5. What rests on computation

Theorems 1, 2, 4, the Corollary, and parts 1 to 4 of Theorem 3 are proved above by hand. (The programs in `checks/` repeat finite instances.) Known results used without proof: RI-best for pairwise exchange (Theorem 1, part 2), and that the unrestricted strict market has exactly one strong-core allocation.
These statements rest on programs only:
* Theorem 3, part 5.
* For n = 3, strong RI holds for every set of banned 3-cycles (all 125 profiles; this one is also proved in Lean).
* For n = 4, among all 2²⁰ sets of banned cycles, strong RI holds exactly when no profile has two core allocations (245 of the 44,832 relabelling classes).
* For n = 4, 5, 6, the conclusion of Theorem 4 holds under the weaker assumption that every arc lies in some legal cycle of any length.

The theorems and lemmas with numbers 5 to 38, which extend Theorem 4, and the computation for n = 7 are in [every-n.md](every-n.md).
