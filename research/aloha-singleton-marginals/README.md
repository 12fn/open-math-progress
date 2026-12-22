# Do individual success probabilities determine when an ALOHA network is stable?

> **Checking status (22 December 2026): AI-generated, read by two separate AI referees, no human review.** Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude). The referee went through the proofs, reran the checks, found no error in the mathematics and asked for five corrections to scope, credit and wording, all applied since. That referee also wrote the part on chosen access probabilities ([access.md](access.md)). Two further AI agents read that part and agree with it. Re-checked on our other machine by a separate AI session, on the corrected text: it re-derived all four theorems and found no error. Its simulation of the two networks over $`10^8`$ slots ends with 626,213 packets waiting in one and 56 in the other. That session did not open the paper. **Lean checks only part of Theorem 1:** the two channels, the comparison of two number sequences that gives the gap, and three facts about queues with given arrivals and services. No random queue, no stability region and nothing of Theorems 2 to 4 is in Lean.

**No, not with three or more users.** In slotted ALOHA several users share a radio channel. Naware, Mergen and Tong conjectured in 2005 that the success probability of each single user, for every set of users transmitting at once, is enough to decide which traffic the network can carry. We give two channels with three users for which all these probabilities agree. At the same traffic, one network is stable and in the other a queue grows without limit. For a natural class of channels with $`N`$ users we also show how much one has to know: the joint success probabilities of groups of up to $`N-1`$ users, and no less.

**Links:** [proof of Theorems 1 and 2](proof.md) · [chosen access probabilities, Theorems 3 and 4](access.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [scope of the Lean proofs](lean/faithfulness.md) · [referee report](audit-opus/AUDIT.md)

## In plain words

Time is divided into slots. Each user has a queue of packets. In each slot a user whose queue is not empty transmits its first packet with a fixed probability, the *access probability*. The receiver may decode none, some or all of the packets sent in a slot. This is called *multipacket reception*. Decoded packets leave their queues. New packets arrive at random.

The network is *stable* if the queues settle into a steady random pattern instead of growing without limit. The *stability region* is the set of arrival rates for which this happens, together with its boundary.

Suppose users 1 and 2 each succeed half of the time. This says nothing about whether they succeed *together*. If their luck is shared, their queues also tend to be empty at the same time. A third user who can only get through when both are silent then finds more free slots. So the third user's fate depends on something that the individual probabilities do not show.

## The counterexample

There are three users, and each transmits whenever its queue is not empty. Packets arrive independently, with probabilities $`1/4`$, $`1/4`$ and $`33/160`$ per slot.

* **Users 1 and 2** succeed with probability $`1/2`$ each when they transmit, whoever else transmits. In channel I two separate fair coins decide this. In channel C one fair coin decides for both.
* **User 3** succeeds with probability $`4/5`$ when alone, and never in company.

| | channel I (separate coins) | channel C (shared coin) |
|---|---|---|
| success probability of user 1 or 2, any company | 1/2 | 1/2 |
| success probability of user 3, alone / in company | 4/5 / 0 | 4/5 / 0 |
| probability that 1 and 2 both succeed when both transmit | 1/4 | 1/2 |
| share of slots in which user 3 could get a packet through | exactly 1/5 | at least 17/80 |
| arrival rate of user 3 | 33/160 | 33/160 |
| result | queue 3 grows without limit | the whole network is stable |

Here $`1/5=32/160`$ and $`17/80=34/160`$, so the arrival rate lies strictly between the two.

**Why it works.** Queues 1 and 2 ignore user 3. Each is empty half of the time and has length one a third of the time. With separate coins they are independent, so both are empty in $`1/4`$ of the slots, and user 3 gets $`\frac45\cdot\frac14=\frac15`$. With a shared coin, fix the whole past of the coin. Then the two queues are independent, each with the same probability $`G`$ of being empty, and both are empty with probability $`\mathbb E\,G^2`$. This is larger than $`(\mathbb E\,G)^2=\frac14`$. Using only the most recent coin, $`G`$ averages $`3/8`$ after a failure and $`5/8`$ after a success, which gives

```math
\frac45\cdot\frac{(3/8)^2+(5/8)^2}{2}=\frac{17}{80}.
```

The bound $`17/80=0.2125`$ is not sharp. Numerically the share in channel C is about $`0.2253808`$.

## Exact statements

The source is Naware, Mergen and Tong, [*Stability and Delay of Finite-User Slotted ALOHA With Multipacket Reception*](https://doi.org/10.1109/TIT.2005.850060), *IEEE Transactions on Information Theory* 51 (2005), 2636–2656. In §VI-B, on p. 2643 just before equation (25), they write

> We conjecture that the marginal probabilities of success are sufficient to completely characterize the stability region for a fixed transmission probability.

**How we read this.** The data in (25) are the probability that each particular user succeeds, conditional on each transmitting set. Equation (25) lists $`q_{i|S}`$ for single users $`i`$ only. This is the intended reading: two sentences earlier the paper says these marginals "are not enough to characterize the probability transition matrix", and p. 2639 says stability "can be characterized with only the marginal probabilities of success of users", listing $`q_{i|\mathcal T}`$. The broader collection in (2) with **all subsets** determines the full reception law by inclusion–exclusion, so the question would be trivial for it. Our disproof is for the reading with single users.

The model (1) of the paper allows any joint law of receptions within a slot. It assumes independence only between slots. The example also has the *dominance* property that §VI-B assumes: a user who sends dummy packets from an empty queue never helps the others.

**Theorem 1.** At fixed access probabilities $`(1,1,1)`$ the two channels above have the same data (25), but different stability regions. An open neighbourhood of $`(1/4,1/4,33/160)`$ is stable in channel C and disjoint from the closed stability region of channel I.

All three users transmit whenever nonempty, i.e. access probability one, which the paper allows (Theorem 4). Arrivals are independent Bernoulli with rates $`(1/4,1/4,33/160)`$ and join after the slot's departures, as in (5) of the paper. For rates near the example in channel I, queue 3 tends to infinity with probability one from every starting state. Because the statement holds on an open set, the closure in the paper's Definition 3 does not matter.

**How much must one know?** *Marginals through order $`k`$* specify the probability that every user in each subset of size at most $`k`$ succeeds, for each given transmitting set. Order 1 is the data of (25). Order $`N`$ is the whole reception law.

**Theorem 2.** Fix $`N\ge2`$ and any access probabilities in $`(0,1]`$. Consider reception laws with two properties:

* for all arrival rates strictly between 0 and 1, the network can get from every state to every other state;
* *nested coupling*: for transmitting sets $`T\subseteq T'`$, the receptions can be coupled so that the extra transmitters only remove successes of users in $`T`$ and never add any.

In this class, marginals through order $`N-1`$ determine the stability region (the closure of the stable rates strictly between 0 and 1). Marginals through order $`N-2`$ do not.

For $`N=2`$ sufficiency of the individual probabilities is Lemma 1 of the paper. The new content is $`N\ge3`$. The part that says rates passing a certain test are stable is close to Theorem 5 of the paper. What we add is that the test finds the whole region, and examples that show order $`N-2`$ is not enough. For $`N=3`$ the example is the counterexample above.

## If the access probabilities may be chosen

The region above is the one at fixed access probabilities, as in the conjecture. The paper also defines an ALOHA stability region as a union over all access vectors, in the paragraph after Definition 3: the arrival rates for which *some* choice of access probabilities gives a stable network. The same answers hold there. Proofs are in [access.md](access.md).

**Theorem 3.** The individual success probabilities do not determine this larger region either. The two channels above already show it: near the rates $`(1/4,1/4,33/160)`$, channel I is unstable for every choice of access probabilities, while channel C is stable when everybody always transmits.

**An example without zeros and ones.** The effect does not need probabilities 0 or 1. Let users 1 and 2 succeed with probability $`1/2`$ each as before. The probability that both coins agree is $`1/2`$ in the first channel and $`19/20`$ in the second. User 3 succeeds with probability $`4/5`$ alone and $`1/100`$ in company. Then every reception outcome has probability strictly between 0 and 1 in both channels, and the individual success probabilities agree. At arrival rates $`(1/4,1/4,53/250)`$ the first network is unstable for every choice of access probabilities. The second is stable with all access probabilities equal to $`99/100`$. The exact bounds are

```math
\frac{83}{400}=0.2075\;<\;\frac{53}{250}=0.212\;<\;0.21598<\frac{3455803989}{16000000000}.
```

**Theorem 4.** For the larger region the order needed is again $`N-1`$, for channels that satisfy the two conditions of Theorem 2 at all access probabilities in $`(0,1]`$.

## What Lean proves and what it does not

Lean 4 with Mathlib checks these parts of Theorem 1:

* **The channels.** The two channels are probability laws with the same individual success probabilities for every transmitting set, they differ in the pair probability, and they have the dominance property.
* **The gap.** An explicit recursion for the joint distribution function of queues 1 and 2 is started from two independent queues. The resulting service shares of user 3 converge. The limits are exactly $`1/5`$ for channel I and at least $`17/80`$ for channel C, with $`33/160`$ strictly between.
* **Queues with given inputs.** Three facts about one queue with fixed arrival and service sequences: a finite solution exists under a drift condition, two solutions with the same input meet, and the queue diverges when the sum of arrivals minus services does.

These steps are proved on paper only: that the recursion describes the random queues, the stationary process, the ergodic theorem, the conclusions about stability, the open set of rates, and all of Theorems 2, 3 and 4. See [lean/faithfulness.md](lean/faithfulness.md).

## Credit

* **The question, the model and the case of two users** are from Naware, Mergen and Tong. They also use the joint law of the queues of the other users, in (27), and give a sufficient condition for stability with any number of users (Theorem 5).
* **The method** of isolating one queue and comparing with networks that send dummy packets goes back to [Rao and Ephremides](https://doi.org/10.1109/18.21216) (1988) and [Szpankowski](https://doi.org/10.2307/1427448) (1994).
* **Drift tests that decide stability** are known for related models: [Borst, Jonckheere and Leskelä](https://arxiv.org/abs/1001.1560) and [Ozawa](https://arxiv.org/abs/1208.3043). Ozawa's tables can be applied to three users.
* **The probability that two queues are both empty** already appears in the three-user analysis of [Dimitriou and Pappas](https://arxiv.org/abs/1704.02902).
* **The first idea** for the three-user example, with its numbers and the argument with the shared past, came from an earlier AI literature search for this project. It was given to the AI agent with the problem statement.
* **What we add** is the disproof with a full proof, the sharp order $`N-1`$ for all $`N\ge3`$, and the same results for chosen access probabilities.

We found no earlier answer to the conjecture. The search was limited, and we do not claim to be first. See [PRIOR_WORK.md](PRIOR_WORK.md).

## Limits

* The conjecture is true for two users, under the paper's assumption that company does not help. That is Lemma 1 of the paper.
* Sufficiency of order $`N-1`$ is proved only under nested coupling. We do not know whether it holds without it, see [CONJECTURES.md](CONJECTURES.md).
* The theorems say which data determine the region. They do not give a fast way to compute it.
* We do not know the exact stability limit of user 3 in channel C. The value $`0.2253808`$ is numerical.
* The paper has a second conjecture, about delay for two users (p. 2651). We say nothing about it.

## Running the checks

From this folder, run `bash verify.sh`. The Python programs in it need only the standard library. The Lean step needs `lean` on the path and a checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) with a built Mathlib. Its place is read from the variable `FC`, and the default is `~/lean/formal-conjectures`. We used Lean 4.33.1. Without them the script says that the Lean step was skipped.

| Command | What it checks |
|---|---|
| `python3 checks/check.py` | The counterexample in exact fractions: both channels, equal individual probabilities, dominance, the one-queue law, the two bounds, and the service share after 24 slots from empty queues. |
| `python3 checks/mutate.py` | That 33 damaged certificates are rejected: each of the 32 numbers changed slightly, and one channel replaced by the other. |
| `python3 audit-opus/reject.py` | The referee's 13 larger changes, all rejected, and the 24-slot values computed a second way. |
| `python3 audit-opus/witness_check.py` | The example without zeros and ones, in exact fractions. |
| `bash lean/check.sh` | Compiles the Lean file and compares the axioms used. Only `propext`, `Classical.choice` and `Quot.sound` occur. |
| `bash verify.sh` | All of the above. |

The certificate `checks/certificate.json` numbers sets of users by bits: 1 for user 1, 2 for user 2, 4 for user 3.

The other programs in `audit-opus/` are the referee's and are not part of `verify.sh`. `exact.py` and `upper3.py` need numpy, and `sim3.c` needs a C compiler. They give floating-point numbers or simulations, not proofs. The output of each is in the `.log` file of the same name. `sim3.log` holds new runs with the seeds shown, so for the example without zeros and ones its queue lengths differ a little from the table in the report. `mutlean.sh` damages the Lean file in eight ways and confirms that none of the results compiles.
