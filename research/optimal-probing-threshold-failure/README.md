# After checking the channel, is it always better to send on a better one?

> **Checking status (22 December 2026): AI-generated, read by one AI referee, no human review.** The five-state example, its proof, the exact checks and the Lean file were written by an AI agent (OpenAI GPT-6.3 Astra, via Codex). A separate AI referee from another vendor (Anthropic Claude) found no error in them and asked for corrections to scope, credit and wording, all applied since. The referee also **added** the three-state and two-state examples, the hand proof and the section on one remaining transmission. These additions have had no referee of their own. A second session of the same vendor's model read the hand proofs line by line and recomputed the examples with its own program. It also wrote one short proof for this page (item 4 below), which nobody else has read. Neither the referee nor anyone else has read the corrected text, and nothing here has been re-checked on our other machine yet. **Lean covers only the five-state example.** The three-state and two-state examples and the general statements are not in Lean.

**No, not when costs are discounted.** Jaiswal, Chattopadhyay and Varma study a battery-powered sensor that can pay to check a radio channel before it transmits. They conjecture that after a check the best rule is a threshold: send if and only if the chance of success is high enough. For their discounted problem with a channel that has memory, this is false in general. In a channel with three states and their own remaining settings, the best rule is to send at success probability 0.4, *not* to send at 0.5, and to send at 0.9. A channel with only two states can fail too. We have **not** shown a failure for the exact two-state channel used in the paper's experiments, and the long-run average problem is open.

**Links:** [proofs](proof.md) · [the five-state example in full](five-state.md) · [a condition under which a threshold is optimal](stability.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [scope of the Lean proof](lean/faithfulness.md) · [referee report](audit-opus/AUDIT.md)

## In plain words

A small sensor sends status updates over a radio link. The receiver wants fresh news. The *age of information* is the time since the last update that got through was taken, and every time slot costs as much as the current age.

The sensor lives on harvested energy, such as sunlight, stored in a small battery. In each slot it may wait, or spend energy to *probe* the channel. A probe reveals the chance that a transmission would succeed right now. Then the sensor either sends, which costs more energy, or skips and keeps the energy for later.

It seems obvious that a better channel is a better reason to send. That is right if the channel starts afresh in every slot, and the authors prove it. But real channels have memory, so the state seen now is also a *forecast*. A middling channel that is about to become excellent is a good reason to hold on to the energy. A poor channel that will stay poor gives no such reason, so one may as well try now, while the news is getting old.

## The three-state example

Three channel states $`x,y,g`$ have success probabilities 0.4, 0.5 and 0.9. From one slot to the next the state moves as follows.

| from | to $`x`$ | to $`y`$ | to $`g`$ |
|---|---:|---:|---:|
| $`x`$ (0.4) | 0.8 | 0.2 | 0 |
| $`y`$ (0.5) | 0.1 | 0.1 | 0.8 |
| $`g`$ (0.9) | 0 | 0.1 | 0.9 |

This is a well-behaved channel. Better states lead to better states, in the usual sense of stochastic order, and the chain is reversible. The other settings are those stated in §VI-C of the paper: a battery of 9 units, one unit per probe and one per transmission, a source that switches between "harvesting" and "dry" with probability 0.3, and one unit arriving with probability 0.4 in each harvesting slot. The values 0.4 and 0.9 are also the paper's. We found no discount factor stated for its experiments, so the discount factors are our choice.

Take discount factor $`9/10`$, three units in the battery, age 6, a dry slot, and a last probe six slots ago that showed $`g`$. Probing is strictly better than waiting, by at least 0.88. After the probe the expected total costs are:

| state seen | chance of seeing it | cost if skipping | cost if sending | best |
|---|---:|---:|---:|---|
| $`x`$, success 0.4 | 0.034 | 69.38177 | 65.45137 | **send** |
| $`y`$, success 0.5 | 0.103 | 56.04245 | 57.26532 | **skip** |
| $`g`$, success 0.9 | 0.863 | 53.62346 | 43.50345 | **send** |

The costs are for the infinite horizon, with a proved error below 0.00002. The same happens at discount factor $`4/5`$ with age 4, see [proof.md](proof.md). In a floating-point computation the best policy keeps coming back to such states: at $`9/10`$, about one slot in 200 has a probe in a state where the threshold rule fails.

## Exact statements

The source is Akanksha Jaiswal, Arpan Chattopadhyay and Amokh Varma, *Age-of-Information Minimization via Opportunistic Sampling by an Energy Harvesting Source*, [arXiv:2201.02787v2](https://arxiv.org/abs/2201.02787v2), published in [*IEEE Transactions on Cognitive Communications and Networking* 10 (2024), 2296–2310](https://doi.org/10.1109/TCCN.2024.3408462). Conjecture 5, on [p. 7 of the arXiv version](https://arxiv.org/pdf/2201.02787v2#page=7), says that after a probe "the optimal sampling policy is a threshold policy on p(C)", and more exactly:

> For any $`E\ge E_p+E_s`$ and probed channel state, the optimal action is to sample the source node if and only if $`p(C)\ge p_{\mathrm{th}}(E,T,H)`$ for a threshold function $`p_{\mathrm{th}}(E,T,H)`$ of $`E,T`$ and $`H`$.

Here $`E`$ is the stored energy, $`T`$ the age, $`C`$ the channel state, and $`H`$ is $`H_1`$ (harvesting) or $`H_2`$ (dry). "Sample" is what we call "send". A *reversal* is a state where probing is strictly optimal and, among the states that can be seen, sending is strictly optimal at a smaller $`p`$ and skipping at a larger one. No tie convention or choice among optimal policies then restores the threshold. All statements are about the infinite-horizon discounted problem of equation (7) of the paper.

1. **Three states, the paper's other settings.** There is a reversal at discount factors $`9/10`$ and $`4/5`$. (Added by the referee. Proved by computation with error bounds.)
2. **Three states, by hand.** At discount factor $`1/2`$ the same channel has a reversal for every battery size $`B\ge3`$ and every arrival law, if the probability of leaving the dry state is below $`313/12500`$. The half-page proof is in [proof.md](proof.md). (Added by the referee.)
3. **Two states.** With success probabilities 0.4 and 0.9 there is a reversal if the channel changes only with probability $`1/100`$ per slot, at discount factor $`9/10`$. The best rule is to send in the *bad* state and skip in the *good* one. (Added by the referee. Proved by computation with error bounds.)
4. **Conjecture 3, second half.** The paper also conjectures that the best cost after a probe, $`W^*(E,T,C,H)`$, is decreasing in $`p(C)`$. This fails too. In the five-state example it is about 3.977 at $`p=1/2`$ but about 3.030 at $`p=1/3`$. A two-state example with a short hand proof is in [proof.md](proof.md), Section 5. It was written for this page by the second session and has not been refereed. The first half of Conjecture 3, that the cost grows with the age, is not refuted.
5. **Five states, checked in Lean.** At discount factor $`1/2`$ there is a reversal at success probabilities $`1/4`$ (send) and $`1/3`$ (skip), each seen with probability $`497/1000`$. See [five-state.md](five-state.md).
6. **Two positive results.** If the energy pays for only one more transmission and none will arrive, then sending in the worst state is optimal only if sending in the best state is. So with two channel states a threshold is optimal there. (Added by the referee.) A threshold is also optimal whenever the forecasts from different channel states differ little compared with their success probabilities, see [stability.md](stability.md).

**Why the two-state case fails for another reason.** There the good state does not forecast improvement. The battery is full and a unit is about to arrive, so the probe costs nothing in the long run. In the lasting good state almost any attempt will succeed, so it is better to space the transmissions out. In the lasting bad state most attempts fail, so more attempts are worth making.

## Limits

* **Only the discounted problem.** The paper's original aim is the long-run average age. The conjecture does not name an objective, although Conjecture 4 says "discounted". We treat the discounted problem that Section IV sets up. We prove nothing about the average. Numerical evidence is in [CONJECTURES.md](CONJECTURES.md).
* **The paper's own two-state channel is not refuted.** It changes with probability $`1/10`$ per slot. Random searches found no reversal there. That is weak evidence, not a proof. The paper adds that "the procedure described in this paper can be used to numerically analyze any finite m-state channel model, and similar results can be obtained there too" (§VI-C), so channels with more states are within its stated scope.
* **What still stands.** The authors' theorem for channels without memory is unaffected. So is Conjecture 4, on when to probe.
* **We have not read the journal text**, only the arXiv version. The first author's thesis has a chapter on this model (Chapter 2) that is missing from the public copy. We do not know whether the published versions changed the conjecture.

## What Lean proves and what it does not

For the five-state example, Lean 4 with Mathlib checks that equation (7) has a solution which is the limit of the costs over finitely many slots, that the three comparisons are strict at the stated state, and that no threshold works there. It does not cover the step from the equation to policies that may use the whole history (proved on paper), the variants of the five-state example, or anything about the three-state and two-state examples. See [lean/faithfulness.md](lean/faithfulness.md).

## Credit

* **The model and the conjectures** are from Jaiswal, Chattopadhyay and Varma. They prove the threshold rule for channels without memory (Theorem 1) and state the case with memory openly as a conjecture, supported by experiments.
* **The same send/skip/send pattern in three states, and the reason for it, are older.** [Fabio Cecchi and Peter Jacko (2016)](https://doi.org/10.1016/j.peva.2016.02.002), §5.1, Example 1, show in a scheduling problem that a middle state can deserve service less than both the state below and the state above it. They explain it by the middle state's better prospects of improving. Their problem has a price for service and a job that leaves when done. It has no probe, battery or age.
* **More transmission in the worse of two states** can be seen in a figure of [Aresh Dadlani, Hina Tabassum, Muthukrishnan Senthil Kumar and Masoumeh Moradian (September 2026)](https://arxiv.org/abs/2609.16569), Fig. 5(b). They control the age together with its dispersion under a limit on the transmission rate.
* **Waiting on a better link while sending on a worse one** can also be read off Fig. 2 of [Sunjung Kang, Vishrant Tripathi and Christopher G. Brinton (December 2026)](https://arxiv.org/abs/2612.18139), for satellite links whose quality follows a known cycle. The comparison is our reading of their plot.
* **More erasures can mean more eagerness to send**: [Ahmed Arafa, Jing Yang, Sennur Ulukus and H. Vincent Poor (2022)](https://doi.org/10.1109/TGCN.2021.3105881), comparing different channels with fixed erasure rates.
* **"Send when bad, wait when good" was considered before** by [Mehdi Salehi Heydar Abad, Ozgur Ercetin and Deniz Gündüz (2018)](https://doi.org/10.1109/TGCN.2017.2766173). They argue that it is never best when the aim is to deliver many bits.
* **Who did what here.** An earlier AI search in the same project proposed the five-state example, its approximate gaps and the tail argument. The AI agent added the exact certificates, the analytic proof, the ordered variants, [stability.md](stability.md) and the Lean proof. The AI referee added items 1 to 3, the observation in item 4 and the first half of item 6.

What we did not find in earlier work is a failure of the threshold rule in this model. The search was limited, and we do not claim to be first. [PRIOR_WORK.md](PRIOR_WORK.md) says exactly how each of these works differs.

## Running the checks

From this folder, run `bash verify.sh`. It takes two to three minutes and needs no network. The programs in `checks/` need only Python's standard library, and are run from inside `checks/`. Two of the referee's programs need numpy and are skipped without it. The Lean step needs `lean` on the path and a checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) with a built Mathlib. Its place is read from the variable `FC`, and the default is `~/lean/formal-conjectures`. We used Lean 4.33.1. Without them the script says that the Lean step was skipped.

| Command | What it checks |
|---|---|
| `python3 second_check.py` | All examples and both failures of Conjecture 3, with integers and proved error bounds. Two controls must not give a reversal. This is the program by the second session. |
| `python3 check.py` | The five-state example over ten slots in exact arithmetic, against `certificate.json`. |
| `python3 bounds.py` | The inequalities of the analytic proof and the two ordered variants. |
| `python3 mutate.py` | That 37 damaged certificates are rejected, and also a channel without memory with a correct certificate of its own. |
| `python3 unroll.py`, `python3 ordered.py` | Generate the two certificates again, by another method. |
| `python3 audit-opus/three_state.py` | The hand proof at discount factor $`1/2`$ in exact fractions. |
| `python3 audit-opus/enclose.py` | The referee's error bounds for all examples (needs numpy). |
| `python3 audit-opus/two_state.py` | The referee's separate error bounds for two states (needs numpy). |
| `bash lean/check.sh` | Compiles the Lean file and compares the axioms used. Only `propext`, `Classical.choice` and `Quot.sound` occur. |

The other programs in `audit-opus/` are the referee's searches and floating-point experiments. They are not part of `verify.sh` and prove nothing by themselves.
