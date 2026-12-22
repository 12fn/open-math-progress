# Simpler reversals, two channel states, and a case where two states are safe

> *The referee's additions, as written. The edited version is in [proof.md](../proof.md) and [CONJECTURES.md](../CONJECTURES.md). A second referee later found two mistakes in the table of Section 5: its last row is not evidence for the average cost, and the first row should name the state (2,2,2,x,H1). See [CONJECTURES.md](../CONJECTURES.md), item 1.*

Notation follows equation (7) of arXiv:2201.02787v2. A state is (E, T, τ, C_prev, H). H1 is harvesting and H2 is dry. "Send" is the paper's "sample" action. "Reversal" means that probing is strictly optimal, two observations have positive probability, and it is strictly optimal to send at the one with smaller p and to skip at the one with larger p. Any reversal rules out every threshold p_th(E,T,H).

## 1. Three channel states with every other parameter taken from the paper (certified)

Channels x, y, g have

    p = (2/5, 1/2, 9/10),   P(x,.) = (.8,.2,0),  P(y,.) = (.1,.1,.8),  P(g,.) = (0,.1,.9).

The values 2/5 and 9/10 are the paper's two success probabilities. Everything else is as in Section VI-C: B=9, E_p=E_s=1, h12=h21=3/10, one unit arriving with probability 2/5 in each harvesting slot.

The rows are stochastically increasing and every ordered two-by-two minor is nonnegative. The chain moves only between neighbours, so it is reversible. (`three_state.py` checks this exactly.)

| Cost, enclosed to within 0.00001 | α=9/10, state (3,6,6,g,H2) | α=4/5, state (3,4,4,y,H2) |
|---|---:|---:|
| wait minus probe, at least | 0.88466 | 0.92370 |
| at p=2/5: skip / send | 69.38177 / 65.45137, **send** | 25.39375 / 23.29965, **send** |
| at p=1/2: skip / send | 56.04245 / 57.26532, **skip** | 18.92482 / 20.15064, **skip** |
| at p=9/10: skip / send | 53.62346 / 43.50345, **send** | 17.98939 / 13.99071, **send** |

`python enclose.py` proves these inequalities for the infinite horizon. It iterates (7) in integers, once rounding down from 0 and once rounding up from the never-send cost N(T)=T/(1−α)+α/(1−α)². Beyond age 170 (120 for α=4/5) the lower run uses 0 and the upper run uses N(T). The Bellman operator is monotone and 0 ≤ J\* ≤ N, so the two runs enclose J\*. The same program encloses the submitted five-state example, and it finds no reversal for an i.i.d. control.

These states are not exotic. In a floating-point simulation (`reach.py`) the optimal policy, started with a full battery at age 1, keeps visiting both. It visits (3,6,6,g,H2) in about 0.12% of slots at α=9/10, and about 0.5% of slots have a probe at some reversal state. These frequencies are numerical, not proved.

Why this matters: Section VI-C says that "the procedure described in this paper can be used to numerically analyze any finite m-state channel model, and similar results can be obtained there too." With three states and the paper's own parameters, that is false.

## 2. The same channel, provable by hand

**Claim.** Take the same p and P, α=1/2, E_p=E_s=1, any B≥3, any h12 and any arrival law, and h21 < 313/12500 = 0.02504. At (3,2,1,x,H2) probing is strictly optimal, sending is strictly optimal on seeing x (p=2/5), and skipping is strictly optimal on seeing y (p=1/2). These have probabilities 4/5 and 1/5.

**Proof.** Work with savings against never sending. A success at age T saves T/(1−α)=2T.

*Dry case, h21=0.* Three units pay for at most one transmission. After a skipped probe, two units remain, which is one more probe and send. After a send, nothing useful remains. The means of p after one step are Pp=(.42,.81,.86), and (P²p)_x=.498.

Skipping at age T and sending n slots later saves 2^{-n}·2(T+n)(Pⁿp)_c. For one planned transmission, the best n gives the value of skipping, since nothing is learned while waiting and nothing is left to spend after the next probe.

* On x at age 2, sending saves 4(.4)=1.6. Skipping saves 1.26 for n=1, 0.996 for n=2, and at most .9·1.25=1.125 for n≥3. Sending wins by **17/50**.
* On y at age 2, sending saves 4(.5)=2. Skipping saves at least 3(.81)=2.43. For n=2 it saves at most 1.8 and for n≥3 at most 1.125, so 2.43 is its value. Skipping wins by **43/100**.
* Probing now therefore saves .8(1.6)+.2(2.43)=1.766.
* Waiting one slot and then probing at age 3 sees the law P²(x,.)=(.66,.18,.16). The best actions save 2.4 (send), 3.24 (skip) and 5.4 (send), so this saves ½(.66·2.4+.18·3.24+.16·5.4)=1.5156.
* Waiting two slots gives the law (.546,.166,.288) at age 4, with best savings 3.2, 4.05 and 7.2. This gives 1.1233. After three or more waits, the single transmission saves at most .9·1.25=1.125.
* Probing wins by 1.766−1.5156 = **313/1250** = 0.2504.

*Small h21.* A dry policy is still feasible when extra energy arrives, so each action saves at least its dry value. For the other direction, follow any policy until the first harvesting slot. That slot comes n slots later with probability at most h21, and from then on the savings are at most N(2+n)=2(2+n)+2. The extra savings are at most h21·Σ_{n≥1}2^{-n}(2n+6)=10·h21. Each of the three gaps exceeds 10·h21 when h21<313/12500. ∎

`python three_state.py` checks every number with exact fractions.

For the open problem on the sharp constant in [stability.md](../stability.md): the largest ratio TV(P_i,P_j)/|p_i−p_j| here is .8/.1 = 8. This improves the stated bound L\*(1/2) ≤ 297/25 to **L\*(1/2) ≤ 8**.

## 3. Two channel states can fail (certified)

The channels are "bad" with p=2/5 and "good" with p=9/10, the paper's two values. The channel switches with probability 1/100 each way. Take α=9/10, B=2, E_p=E_s=1, one unit arriving in every harvesting slot, h12=1/2, h21=1/20.

At (2,2,2,bad,H1), `enclose.py` and the separate `two_state.py` both prove, for the infinite horizon:

| | skip | send | optimal |
|---|---:|---:|---|
| p=2/5, probability .9802 | 78.23861 | 77.92611 | **send** (gap at least 0.3124) |
| p=9/10, probability .0198 | 56.92770 | 57.06905 | **skip** (gap at least 0.1413) |

Waiting costs at least 0.3089 more than probing. So Conjecture 5 fails with only two channel states.

The state recurs under the optimal policy. The optimal play there is to probe, usually see "bad", and send. With probability 2/5 this succeeds, leaving (1,1,1,bad,H1) if harvesting continues. The next slot must be a wait, one unit arrives, and with harvesting still on the system is back at (2,2,2,bad,H1).

**Mechanism.** The battery is full and a unit is about to arrive, so the probe costs nothing in the long run. In the persistent good channel a success is almost sure whenever it is attempted, and the age is only 2, so it is better to save the unit and spread the transmissions out. In the persistent bad channel attempts mostly fail, so extra attempts now are worth more. This is different from the submitted example, where the larger success probability also predicts a better next slot.

**What is not settled.** The paper's own two-state chain switches with probability 1/10. Random searches with p=(9/10,2/5) and unit costs found reversals at switching probabilities .01 and .02, and none at .05 or .1. That is weak evidence, not a proof. With other success probabilities and costs, a reversal did appear at switching probability .05.

## 4. A case where two states cannot fail

**Proposition.** Suppose harvesting never resumes (H2 is absorbing and the state is H2), E_p+E_s ≤ E < 2(E_p+E_s), and every p(C) is positive. For any number of channel states, if sending is optimal at a channel with the smallest p, then it is optimal at a channel with the largest p. So with two channel states a threshold is always optimal at these states.

**Proof.** At most one more transmission can be paid for. If E < 2E_p+E_s, nothing can be sent after a skipped probe, and sending is optimal in every channel. Otherwise put g(n)=αⁿ(T+n). A success n slots later saves g(n)/(1−α).

From the lowest channel, skipping now and sending exactly n slots later saves at least g(n)·p_min/(1−α). If sending now is optimal there, then T·p_min ≥ g(n)·p_min, so g(n) ≤ T for every n≥1.

From the highest channel, any plan after a skip makes at most one attempt, at a random later time ν. It saves at most E[g(ν)]·p_max/(1−α) ≤ T·p_max/(1−α), which is what sending now saves. ∎

So a two-state reversal needs energy for a second transmission, either stored or harvested. Three states can fail without it, by Section 2 with h21=0.

## 5. Average cost: numerical evidence only

The conjecture is stated without the word "discounted", and the paper's original objective is the long-run average. Undiscounted value iteration (`average.py`) shows reversals there too. The age cap is a truncation, and nothing here is certified.

| Model | State | Smallest of the three gaps, age cap 30 / 45 / 60 |
|---|---|---:|
| Section 1 channel, B=2, one unit per harvesting slot, h12=h21=.3 | (2,2,1,x,H1) | .8861 / .8871 / .8871 |
| Section 1 channel, paper's Section VI-C parameters | (9,5,1,y,H1) | .431 / .483 / .493 |
| Section 3 channel, B=2, h12=.04, h21=.1 | (2,1,1,bad,H1) | .005 / .053 / .063 |

The first row is stable to three digits and is the best target for a proof.

## Files

`enclose.py` (certificates), `two_state.py` (separate certificate for Section 3), `three_state.py` (exact check of Section 2), `vi.py` (floating-point value iteration), `reach.py`, `average.py`, `extra.py`, `papersetup.py` (numerical tables), `search.cpp`, `climb2.cpp`, `climb_paper.cpp`, `climb_avg.cpp`, `nice2.py` (random searches). All Python files need numpy except `three_state.py`.
