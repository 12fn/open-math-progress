# If some exchanges are banned, can a better object hurt its owner?

> **Checking status (23 December 2026): AI-generated, no human review. The three parts of this page have been checked to different degrees.**
>
> **Results 0 to 5** were read by two AI referees. One AI agent wrote the proofs. One AI referee (Claude) read every step and reran everything with its own programs. The coordinating AI session read the whole proof and confirmed parts of it with its own program, listed [below](#who-checked-what). **Re-checked on our other machine by a separate AI session** (also Claude): it confirmed every result with programs of its own and compiled the Lean file with narrower imports. Its corrections have been applied.
>
> **[Every number of agents](#every-number-of-agents), older part** (Theorems 5, 7, 8, 9 and 20 and Proposition 22). An AI agent (Claude) wrote the proofs and one fresh AI referee (Claude) [read them](audit-opus-every-n/AUDIT.md). A separate AI audit looked for prior work. A separate AI session on our other machine (also Claude) re-derived every proof, tested them with its own programs, and confirmed the case n = 7 with a different program.
>
> **Every number of agents, newest part** (Theorem 33, Rule K and the two families with seven agents). An AI agent (Claude) wrote it. One fresh AI referee (Claude) [read it](audit-opus-every-n-2/AUDIT.md) and checked the certificates again with its own program. **Re-checked on our other machine by a separate AI session** (also Claude): it re-derived every proof of this part and checked the certificates and both families with programs of its own. It found one sentence on this page that was false for three agents, now corrected. No separate audit of prior work was made for it; the one for the older part covers the same question.
>
> **Lean checks only the four-agent examples and one statement about three agents.** Nothing about every number of agents is in Lean.

**Yes, and one banned exchange can be enough.** In a market where everyone owns one object and trades along cycles, ban a single cycle of three or more agents. Then, with four or more agents, there are rankings for which an owner ends up with something worse *because* their object became more popular. Some other bans are harmless.

This concerns a remark of Biró, Klijn, Klimentova and Viana. **Their remark is a loose conjecture. We settle one precise reading of it, for the classes of bans listed below, and not the conjecture as a whole.** In our reading a banned exchange is also unavailable to a group that wants to break away. If such groups could still use it, an owner could never be hurt in this way ([proof](other-readings.md)).

**Links:** [proofs](proof.md) · [proofs for every number of agents](every-n.md) · [other readings](other-readings.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [scope of the Lean proof](lean/faithfulness.md) · [referee report](audit-opus/AUDIT.md) · referee reports on every number of agents: [older part](audit-opus-every-n/AUDIT.md), [newest part](audit-opus-every-n-2/AUDIT.md)

## In plain words

Some patients who need a kidney have a relative or friend who would give one, but the two do not match. In a kidney exchange, several such pairs trade donors along a cycle: the first patient receives from the second pair's donor, the second from the third pair's, and so on, back to the first.

Economists study this with the *housing market* of Shapley and Scarf. Every agent owns one object and ranks all objects. Agents trade along cycles. A good outcome is one that no group wants to leave: no group can trade its own objects among its members so that nobody in it loses and somebody gains. These outcomes form the *strong core*. If every cycle is allowed and there are no ties, there is exactly one.

A natural wish is called *respecting improvement*, RI for short. If your object moves up in other people's rankings, you should not end up with something worse. Otherwise you would have a reason not to bring the best object you can. With all cycles allowed, RI holds. This is a theorem of the four authors.

In practice some exchanges may be impossible, for technical or logistical reasons. What happens to RI then?

**A small example.** Four agents 0, 1, 2, 3. Agent $`a`$ owns object $`a`$. Ban one cycle only: 0 gets object 1, 1 gets object 2, 2 gets object 0. Everything else stays allowed, also the same cycle in the other direction.

| Agent | Ranking before, best first | Ranking after |
|---|---|---|
| 0 | 1 2 3 0 | the same |
| 1 | 2 3 0 1 | the same |
| 2 | 0 3 1 2 | the same |
| 3 | 0 1 2 3 | **1 0** 2 3 |

* **Before:** the only stable outcome is one big cycle. Agents 0, 1, 2, 3 get objects 1, 2, 3, 0. Agent 1 has its first choice.
* **The change:** object 1 becomes more popular. Agent 3 now likes it best.
* **After:** agents 1, 2 and 3 can now trade without agent 0, so the big cycle falls apart. The only stable outcome is two swaps, 0 with 2 and 1 with 3. Agent 1 gets object 3, its second choice.

Agent 1's object became more popular, and agent 1 is worse off. The only trade that could upset the two swaps is the banned one. Without the ban, agent 1 would get object 2 both before and after.

## Exact statements

**The question.** The source is Péter Biró, Flip Klijn, Xenia Klimentova and Ana Viana, *Shapley–Scarf Housing Markets: Respecting Improvement, Integer Programming, and Kidney Exchange*, [Mathematics of Operations Research 49 (2024), 1938–1972](https://doi.org/10.1287/moor.2022.0092) ([open copy](https://real.mtak.hu/202656/)). Remark 6, at the end of §3.3, says:

> "However, there can exist different types of restrictions (instead of bounded length), for instance, because of technological or logistical reasons that may exclude specific cyclical exchanges. We conjecture that such restrictions lead to additional negative results but leave an in-depth study for future research."

**Our reading.** Fix a set F of *banned* trading cycles. The others are *legal*. Banned cycles may be used neither in an allocation nor by a blocking group. For which F does RI fail?

Remark 6 does not say whether a blocking group may use a banned cycle. We follow the paper's own treatment of length limits (§3.3.1), where blocking coalitions "are subject to the same length of allowed exchange cycles". The choice matters: if bans restricted only the allocations, the strong core would be the unrestricted one when that allocation is legal and empty otherwise, and strong RI, compared when both cores are nonempty, would hold for every F.

Remark 6 is in the published version. The only arXiv version, [2102.00167v1](https://arxiv.org/abs/2102.00167), does not contain it, and its examples are numbered differently.

**Terms.** All rankings are strict, and n is the number of agents. With bans, the strong core can have several elements, or none.

* *RI-best* and *RI-worst*: the owner's best, or worst, strong-core allotment never falls when its object improves. We compare only when both cores are nonempty, as the paper does. *Strong RI* means both.
* *Sharp failure*: each strong core is a single allocation, and the owner is strictly worse off after the improvement. It breaks both versions.
* A *swap* is a cycle of length 2.

**0. Smallest example.** The example above is a sharp failure. With three agents, strong RI holds whichever of the two 3-cycles are banned. So four agents are the minimum when all swaps are legal. (If two swaps are banned, RI-worst can already fail with three agents: see rule T in `proof.md`.)

**1. All swaps legal: complete answer for every n ≥ 4.** Let F contain only cycles of length 3 or more.

* If F is empty, strong RI holds (known).
* If F contains all cycles of length 3 or more, RI-best holds and RI-worst fails (both known).
* Every other F gives a sharp failure. (If F contains exactly the cycles longer than some limit of 3 or more, the source already shows that RI-best can fail: Example 7 and Remark 4 there.)

So banning any one cycle of length k ≥ 3 gives a sharp failure for every n ≥ max(4, k).

**2. A sufficient condition, known in substance.** If a ban leaves exactly one strong-core allocation for every profile of rankings, strong RI holds. This follows from theorems of Takamiya (2003) and Ehlers (2023, 2026). We give a direct proof. Two examples are bans of single arcs ("a never receives b's object") and the *hub family*, where the legal cycles are exactly those through one fixed agent.

**3. One banned swap.** The strong core always has one or two elements.

| n | RI-best | RI-worst |
|---|---|---|
| 2, 3 | holds | holds |
| 4 | holds (computer only) | fails |
| 5 or more | fails | fails |

The entry for n = 4 comes from a search over all 65,536 profiles, not from a hand proof. Results 0, 1 and 3 together answer the question for every F with exactly one cycle.

**4. Every arc in a short legal cycle: complete answer for every n ≥ 4.** Suppose that for all agents b and c some legal cycle of length 2 or 3 gives c's object to b. Then strong RI holds if and only if nothing is banned or F leaves the hub family. In all other cases RI-worst fails.
*Corollary.* For n ≥ 4, every nonempty ban of at most n − 2 cycles breaks RI-worst.
Theorem 33 [below](#every-number-of-agents) allows every length up to 6.

**5. Computer only.**

* For n = 4, 5, 6, result 4 stays true if "length 2 or 3" is replaced by "any length". A solver found the refutations, and a separate small program replayed them. The same is now known for n = 7 (see below).
* For n = 4 there are $`2^{20}`$ sets F, or 44,832 up to renaming the agents. Of these classes, 245 keep strong RI. They are exactly those for which no profile has two strong-core allocations. That equivalence is false for n = 5.

## Every number of agents

Result 5 suggests a rule for every n. We call it **[Conjecture 1](CONJECTURES.md)**: let n ≥ 4, and let every ordered pair b→c lie in some legal cycle, of any length. Then strong RI holds if and only if nothing is banned or F leaves the hub family.

**Conjecture 1 is still open for every n ≥ 8.** It is our conjecture. It is not in the paper of Biró, Klijn, Klimentova and Viana. The theorems below prove parts of it. Their numbers are those of [every-n.md](every-n.md), so they do not continue the numbers of the results above.

It helps to draw a picture. Every agent is a point, and two agents are joined by a line if their swap is legal. We call this the *graph of legal swaps*. It is *connected* if one can walk along the lines from any agent to any other.

In all of the following n ≥ 4, and every ordered pair lies in some legal cycle.

* **Theorem 33 (cycles of length at most 6, computer-assisted).** If every ordered pair lies in a legal cycle of length at most 6, then strong RI holds if and only if nothing is banned or F leaves the hub family. In all other cases RI-worst fails. This extends result 4. The number of agents is not bounded, but the bound 6 on the length is needed for the proof.
  * The proof is one page of argument and three trees of cases, with 11, 41 and 349 nodes for the lengths 4, 5 and 6. It also uses result 5 for n = 6 (in one leaf) and result 4. A program checks the trees, and it tests every rule they use from the definition of the strong core.
  * For length 4 alone (Theorem 5) the tree with 11 nodes can be read by hand.
* **Theorem 9 (one agent who can swap with everybody).** The cycles may now have any length. If some agent has all its swaps legal, the conclusion is the same.
* **Theorem 20 (many swaps).** If the graph of legal swaps is connected and contains a cycle of length 4, then strong RI holds if and only if nothing is banned.
  * *Corollary 21.* This applies if every agent has at least n/2 legal swaps.
  * *Corollary 21a.* It also applies if any two agents whose swap is banned have together at least n legal swaps.
  * *Corollary 21b.* If the graph is known to be connected, it is enough that every agent has at least d legal swaps, where d ≥ 2 and d² − d + 1 > n. So about √n swaps per agent are enough. With 100 agents, 11 each will do if the graph is connected. Without that knowledge, Corollary 21 asks for 50.
* **Seven agents, by computer (Proposition 22).** Conjecture 1 is true for n = 7. The rules used are checked from the definitions of the core, and the solver's refutation is replayed step by step.

In one sentence:

> For every number of agents from four on: if every ordered pair of agents lies on an allowed trading cycle of length at most 6, then the strong core respects improvements (in the strong sense defined here) only when nothing is banned or the allowed cycles are exactly those through one fixed agent. (Computer-assisted proof by an AI; two other AI sessions checked the argument and re-checked the certificates with their own programs; no human has checked it.)

As everywhere on this page, blocking groups may not use banned cycles either.

**What a counterexample must look like.** A counterexample to Conjecture 1 needs at least 8 agents, and an arc that lies only in legal cycles of length 7 or more (Corollary 34, together with Proposition 22). We do not know whether there is one.

**Rule K.** Suppose RI-worst never fails. Let one legal cycle L give q's object to p, let another legal cycle D give p's object to q, and let the swap of p and q be banned. Take any arc of L that is not on D. Then the arcs of L and D together contain a legal cycle that avoids this arc and also the arc of D from q to p. So a banned swap forces other cycles to be legal. Rule K is proved by hand for every n ([section 8](every-n.md#8-rule-k)). The trees use it, and so do several lemmas about bans that leave no swap legal.

**Two families with seven agents.** For up to six agents, a computer had supported three simpler statements, C2, C11 and C12 in [CONJECTURES.md](CONJECTURES.md). They say, roughly, that some swap must be legal as soon as certain arcs are usable, which means that they lie in some legal cycle. C2, together with one other statement, would have given Conjecture 1. All three are false for seven agents. One family of 23 legal cycles contradicts C2 and C12, and one of 49 contradicts C11. In both no swap is legal, and still RI-worst never fails. They are no counterexamples to Conjecture 1, because some arcs lie in no legal cycle. They show that this route to a proof is closed.

**What is new here and what is not.** That the hub family keeps strong RI is known in substance (see [Credit](#credit)). Our claim is that all other bans fail, under the assumptions stated in each theorem.

**What is missing.** By Theorem 9, Conjecture 1 is equivalent to this statement:

> If every ordered pair lies in a legal cycle and strong RI holds, then some agent has all its swaps legal.

It would be enough to prove this with "RI-worst never fails" in place of "strong RI holds". That version is formally stronger than Conjecture 1. Two steps are missing, both under the assumptions of the statement in the box:

1. The graph of legal swaps is connected.
2. If it is connected, has no cycle of length 4, and no three agents have all five cycles among them legal, then one agent is joined to all others.

Step 1 is settled if every arc lies in a legal cycle of length at most 6 (Corollary 35). In general both steps are open.

We found no counterexample. [every-n.md](every-n.md) also shows what a smallest one would look like (Theorem 8). That theorem uses the computations for n = 4, 5, 6.

## What this says about the remark

For this reading, and for the classes of bans in results 1, 3 and 4 and in Theorems 33, 9 and 20, the authors' expectation is right when n ≥ 4: only the exceptions listed there keep strong RI, and one banned cycle of length at least 3 is already enough for a sharp failure. For arbitrary F there are many more exceptions (245 of 44,832 classes at n = 4).

## Why it works

*Failures.* Two four-agent examples do the work for result 1. One needs a banned 4-cycle with a legal shortcut that leaves out one agent. The other needs a legal 4-cycle with a banned shortcut. If F bans some long cycles but not all, one of the two patterns occurs somewhere, after a detour through extra agents if needed.

*Result 4.* Assume RI-worst never fails. Three small examples then turn into rules, of the form "if these cycles are legal, so is that one". Applied again and again, the rules leave only two possibilities: nothing is banned, or all legal cycles pass through one hub.

*Every number of agents.* The same method needs more rules when cycles are long. Theorem 33 follows three trees of cases, one for each of the lengths 4, 5 and 6. They show that an arc whose shortest legal cycle has this length always leads to a market where an owner is hurt. New agents may appear in a case, but only a few at a time, and it does not matter how many others there are. This is why three finite trees are enough for every n. For Theorem 9 the agent who can swap with everybody is used as a tool: it can interrupt any cycle, and this produces the markets that are needed. For Theorem 20 four agents in a square of legal swaps turn out to have all their cycles legal, and this property then spreads along the lines of the graph.

*The harmless bans.* If there is always exactly one stable outcome, shorten the owner's list to the objects that are at least as good as the old one. This cannot remove the old outcome, and the only stable outcome after the change must then be at least as good for the owner.

## What Lean proves and what it does not

[lean/Main.lean](lean/Main.lean) uses Lean 4 with Mathlib and only the axioms `propext`, `Classical.choice` and `Quot.sound`. It proves

* the four-agent example above,
* the two four-agent examples P1 and P2 behind result 1, whatever the status of the other long cycles that occur in them,
* strong RI for three agents, whichever of the two 3-cycles are banned, with all swaps legal.

**Not in Lean:** every statement for general n, everything about banned swaps, results 2 to 5, all of [every-n.md](every-n.md), and [other-readings.md](other-readings.md). See [lean/faithfulness.md](lean/faithfulness.md).

## Who checked what

**Results 0 to 5**

* **The AI referee** read every step of the proofs, found one false sentence in a proof (the conclusion survived) and asked for four corrections of scope. [All five](audit-opus/AUDIT.md) have been applied. The referee has not read the corrected text.
* **The coordinating AI session** read the whole proof. Its own program confirmed the four-agent example, the examples for one banned swap (RI-worst at n = 4, RI-best at n = 5), all 16,382 families of banned longer cycles at n = 4, one example with a banned five-cycle, and 400 random hub markets at n = 5.
* **A second AI referee, on our other machine,** checked Theorems 1 to 4 and [other-readings.md](other-readings.md) by hand and with its own programs: every set of banned cycles and every strict profile for three and four agents, and samples for five to seven. It found no wrong statement and one small hole in a proof, now closed. It did not check the source, the citations or novelty.
* **Another AI session** built this page, checked the quotations against the published paper, and checked [other-readings.md](other-readings.md) by hand and with its own program.

**Every number of agents, older part** (sections 1 to 7 of [every-n.md](every-n.md))

* **An AI agent (Claude)** wrote the proofs and the programs.
* **One fresh AI referee (Claude)** read every line of the proofs and tested them with its own programs. It found no wrong theorem. It found one sentence that claimed too much, and asked for three changes of wording. [All of these](audit-opus-every-n/AUDIT.md) have been applied. It also reran the author's program for n = 7, but did not write its own.
* **Corollaries 21a and 21b** come from that referee. The coordinating AI session read them once more, and so did the session that added this older part to the page.
* **A separate AI audit** looked for prior work.
* **A second AI referee, on our other machine,** re-derived every proof by hand, tested the rules and lemmas with its own programs for up to six agents, and refuted the case n = 7 with a different program (the SAT solver is trusted there). It found no wrong statement and asked for small corrections. It did not check the literature or the Lean file.

**Every number of agents, newest part** (sections 8 to 10 of [every-n.md](every-n.md), and the two families with seven agents)

* **An AI agent (Claude)** wrote the proofs, the certificates and the programs.
* **One fresh AI referee (Claude)** read every line of the proofs. It wrote its own checker before it read the author's, and this checker accepted the certificates. It also confirmed both families with its own programs, and for the first one it went through all 268,435,456 preference profiles. It found no wrong theorem. It found an incomplete reason, a case that the text treated in two ways, a wrong sentence among the open questions, and two weak points of the author's checker. [All of these](audit-opus-every-n-2/AUDIT.md) have been corrected. The referee has not read the corrected text.
* **The AI session that added this newest part to the page** split the largest certificate into two parts, made the checker stricter, and wrote the program `families7.py`. The referee on our other machine has read these changes.
* **A second AI referee, on our other machine,** re-derived every proof by hand and wrote its own tree checker and its own test of every rule instance before it read the author's programs. All three trees passed. It also read `check_tree6.py` and `families7.py` line by line. It found no wrong theorem, one summary sentence that was false for three agents, and one incomplete reason in the proof of rule N⁺.
* **Not done:** a separate audit of prior work, a test of the rows D1 to D7 and K⁺ in [CONJECTURES.md](CONJECTURES.md) by a second program.

No human has read any of this page.

## Credit

* **The model, the question, RI without bans, and the failures under a length limit** are due to Biró, Klijn, Klimentova and Viana. The housing market is due to Shapley and Scarf.
* **RI-best for pairwise exchange** is due to [Schlotter, Biró and Fleiner](https://doi.org/10.1287/moor.2023.0092). That RI-worst fails there is Example 5 of the source.
* **Result 2** is a consequence of theorems of [Takamiya](https://doi.org/10.1007/s003550200169) and [Ehlers](https://doi.org/10.1287/mnsc.2025.00052).
* **Which restrictions force a single stable outcome** was asked before by Szilvia Pápai, for [coalitions (2004)](https://doi.org/10.1016/j.geb.2003.09.004) and for [trades (2007)](https://doi.org/10.1016/j.jet.2005.05.012). We could not read the second paper, so we do not claim that the hub family is new.

**For every number of agents, and Conjecture 1:**

* The question comes from Remark 6 of [Biró, Klijn, Klimentova and Viana](https://doi.org/10.1287/moor.2022.0092). The precise conjecture is ours.
* That the hub family works is not new in substance: it follows from [Takamiya](https://doi.org/10.1007/s003550200169) and [Ehlers](https://doi.org/10.1287/mnsc.2025.00052). [Pápai](https://doi.org/10.1016/j.jet.2005.05.012) may contain part of it; we could not get the paper.
* [Schlotter and Mendoza-Cadena](https://arxiv.org/abs/2501.15834) treat forbidden arcs, and [Ekici and Yenmez](https://arxiv.org/abs/2611.27684) treat graphs of permitted exchanges for strategy-proof rules. Neither treats bans on single cycles.
* We found no earlier version of the statements that all other bans fail. The conjecture is open for eight or more agents.

For results 1, 3 and 4 we also found no earlier source in a limited search. We do not claim to be first. See [PRIOR_WORK.md](PRIOR_WORK.md).

## Limits

* All rankings are strict. With ties, the positive results can fail. Example: three agents, and only the swap of 0 and 1 is banned. Agents 0 and 2 are indifferent between all objects. Agent 1 likes object 0 best and is indifferent between objects 1 and 2. If object 1 becomes the unique favorite of agent 0, the worst strong-core allotment of agent 1 falls from object 0 to object 2.
* There is no characterization for arbitrary F. If some arc lies in no legal cycle, neither result 4 nor the theorems for every number of agents say anything.
* If every arc lies in a legal cycle, but some only in cycles of length 7 or more, we have an answer for at most seven agents. For eight or more we need the extra assumptions of Theorem 9 or 20.
* Result 4 and the theorems for every number of agents show that RI-worst fails. We have no matching answer for RI-best.
* Everything here is about the strong core, and so also the Wako-core, which is the same for strict preferences. The ordinary core, where every member of a blocking group must gain, is not treated. The profile pairs behind result 1 are not sharp failures there. (The one exception is a short result on RI-best in [other-readings.md](other-readings.md).)
* The failures are statements that such rankings exist. We did not measure how often they occur.
* This is a statement about a mathematical model. It is not medical advice, and we make no recommendation for real exchange programs.

## Running the checks

From this folder, run `bash verify.sh`. It needs Python 3 and no network. An argument other than `full` is refused. It also uses g++, a CaDiCaL 2.x (set `CADICAL` to its path) and Lean 4.33.1 with a built Mathlib project (set `FC` to its folder), and it names what it skips when one is missing. A few checks use the Python package `python-sat`. With everything it takes about six minutes and, for Lean, about 6 GB. `bash verify.sh full` adds the search over all bans at n = 4 (about 12 minutes), the proof for n = 7 (about 3 minutes, 2 GB of memory and 1 GB of temporary disk space), and the tree of Theorem 33 for length 6 (about 14 minutes with four processes). Without `full` the script says that it skips these three.

| Command, in `checks/` | What it checks |
|---|---|
| `python3 check_certs.py` | 19 explicit pairs of profiles, including P1 and P2 with a detour of 0 to 6 extra agents |
| `python3 cover4.py` | Result 1 at n = 4: P1 or P2 covers 16,382 of the 16,384 families, all except "none" and "all" |
| `python3 other_readings.py` | [other-readings.md](other-readings.md), the example above, and the three-agent example in result 0 |
| `python3 small_bans.py` | At n = 4, every ban of 1 to 4 cycles breaks strong RI |
| `python3 check_rules.py CADICAL` | The three rules behind result 4, and how they combine for n = 4, 5, 6 |
| `python3 check_usable.py 6 CADICAL` | Result 5, first item (also with 4 and 5) |
| `python3 mutation.py CADICAL` | Damaged certificates, damaged refutations and false rules are rejected |
| `exhaust.cpp`, `exhaust_all.cpp` | All profiles at n = 3, and at n = 4 for one banned swap; all bans at n = 4 |

`make_certs.py` only writes `certificates.json`.

| Command, in `checks-every-n/` | What it checks |
|---|---|
| `python3 check_tree6.py c4.json` | Theorem 33, length 4: the tree with 11 nodes. Every rule instance is tested from the definition of the core |
| `python3 check_tree6.py c5.json` | The same for length 5, with 41 nodes |
| `python3 check_tree6.py c6-1.jsonl.xz c6-2.jsonl.xz` | The same for length 6, with 349 nodes, about 14 minutes with four processes. Only in `verify.sh full`. Both parts are needed, in this order |
| `python3 mutate6.py c4.json` | 1,308 damaged versions of the tree for length 4. All are rejected, except 255 in which a single redundant rule instance was removed |
| `python3 mutate6.py c5.json FILE` | Writes a damaged tree for length 5 to `FILE`. **`check_tree6.py FILE` must reject this** |
| `python3 families7.py CADICAL` | The two families with seven agents that make C2, C11 and C12 false, with replayed refutations |
| `python3 check_tree4.py` | Theorem 5: the readable tree with 11 nodes, and each of the 102 different uses of a rule, from the definition of the core |
| `python3 check_tree4.py tree4_altered.json` | The same with one altered step. **This must be rejected.** |
| `python3 mutate.py` | 330 damaged versions of the tree are all rejected |
| `python3 check_sc.py 6` | A rule about two long cycles, used for Theorems 6, 7, 8 and 20, on up to 6 agents (also with 4 and 5) |
| `python3 check_full3.py`, `python3 check_squares.py` | Two small cases of the lemmas behind Theorem 20 (needs `python-sat`; the solver is trusted) |
| `python3 test_prop10.py 1 20 4` | Random configurations for Proposition 10, the main step of Theorem 9, without legal swaps among the agents other than p (needs `python-sat`) |
| `python3 check7.py CADICAL` | Conjecture 1 for n = 7, with a replayed refutation. Only in `verify.sh full` |

The hand proofs of Theorems 7, 8, 9 and 20, of Rule K, and of the page of argument behind Theorem 33 are not checked by a program as a whole. The programs in `audit-opus/`, `audit-opus-every-n/` and `audit-opus-every-n-2/` are the referees' own. `verify.sh` does not run them.
