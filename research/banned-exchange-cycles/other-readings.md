# Two other readings

> **Status: written by an AI referee and checked by one more AI session. No human review, not in Lean, and no separate search for prior work.** The second session checked each step by hand and wrote its own program, [checks/other_readings.py](checks/other_readings.py), which shares no code with the referee's.

The [main page](README.md) assumes that a banned cycle is also unavailable to a blocking group, and that such a group needs only one member who gains. Here is what happens if either assumption is changed. The terms are those of the main page.

## 1. If blocking groups may use banned cycles, RI always holds

**Statement.** Take strict rankings, any n and any set F of banned cycles. Suppose that allocations must avoid F but a blocking group may use any cycle. Whenever the strong cores before and after an improvement are both nonempty, the owner's allotment does not fall.

**Proof.** An allocation is in this core exactly when it is legal and in the strong core of the market without bans. For strict rankings the latter is a single allocation. So this core is that allocation if it is legal, and empty otherwise. If both cores are nonempty, they are the cores without bans before and after the change. There RI holds, by Theorem 1 of [Biró, Klijn, Klimentova and Viana](https://doi.org/10.1287/moor.2022.0092). ∎

So under this reading bans give no failure of RI. They can only make the core empty.

*Check by program:* n = 3, all 32 bans and all improvements; n = 4, 4,000 random comparisons.

## 2. The ordinary core with one banned cycle

Now a group blocks only if *all* its members gain strictly. As on the main page, it may use legal cycles only. The allocations that no group blocks form the *ordinary core*. It contains the strong core.

Without bans, RI-best holds for the ordinary core and RI-worst already fails. Both are due to [Schlotter, Biró and Fleiner](https://doi.org/10.1287/moor.2023.0092). So we ask only about RI-best.

**Statement.** Let exactly one cycle, of length k, be banned among n agents, where n ≥ max(2, k). Then RI-best for the ordinary core holds if n ≤ 3 and fails if n ≥ 4.

**n ≤ 3.** This part is an exhaustive computation over all profiles and all sets of banned cycles, not a hand proof. The two programs agree.

**k = 2 and k = 3, n ≥ 4.** Here are explicit examples with four agents, checked by both programs. Lists show only the objects an agent prefers to its own, best first. In an allocation, the entry for agent a is the object that a gets.

| | Ban the swap of 0 and 1 | Ban 0→1→2→0 |
|---|---|---|
| Lists before | 0: 3 1; 1: 2 0; 2: 3 0 1; 3: 2 | 0: 1; 1: 0 3; 2: 1 0; 3: 2 |
| Change | 0: 1 3 | 1: 0 2 3 |
| Core before | (0,1,3,2), (3,0,1,2), (3,1,0,2) | (1,0,2,3), (1,3,0,2) |
| Core after | (0,1,3,2), (3,1,0,2) | (1,0,2,3) |
| Owner of the improved object | 1 | 2 |
| Its best allotment | falls from 0 to its own object | falls from 0 to its own object |

For larger n add agents who accept only their own object and whose objects nobody accepts.

**k ≥ 4, proof.** Name the banned cycle 0→1→v₁→…→vₘ→2→3→0, with m = k − 4 ≥ 0 agents between 1 and 2. The lists are

* 0: nothing before the change, and object 1 after it;
* 1: object 3, then v₁ (or 2 if m = 0);
* each v: only the next object on the path, and the last one only object 2;
* 2: object 3;
* 3: objects 2, 0, 1 in this order.

The change improves object 1, which belongs to agent 1.

*All cycles contain agent 3.* Agent 2 accepts only 3, and the path of the v's leads only to 2. So a trade consists of a single cycle.

*Before.* The possible cycles are the swaps (13) and (23), and L = 1→v₁→…→vₘ→2→3→1. L has length k − 1, so it is legal. L is in the core. The swap (23) does not block it, because 2 already has object 3, and (13) does not, because 3 already has object 1. So agent 1's best allotment is at least v₁ (or 2). It is not better, because (23) blocks (13).

*After.* The new cycles are 0→1→3→0 and the banned one. The cycle 0→1→3→0 blocks L: agent 0 gains, 1 gets 3 instead of v₁, and 3 gets 0 instead of 1. The swap (23) blocks 0→1→3→0, (13) and the allocation without trade. The swap (23) itself is in the core, because agent 3 has its first choice and is on every cycle. So the core contains only (23), and agent 1 gets nothing.

For n > k add idle agents as above. ∎

In all these examples agent 1's (or agent 2's) best allotment does not fall if nothing is banned. The programs confirm this, for the last family up to length 7 (referee) and 9 (second session).
