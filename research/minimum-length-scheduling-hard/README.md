# In which order should battery-poor sensors send? Finding the best order is hard

> **Checking status (23 December 2026): AI-generated, read by two AI referees, no human review.** An AI agent (Anthropic Claude) wrote the first proof. One fresh AI referee (also Claude) read it and found it correct for schedules that follow an order. The referee also found that it did not cover the optimisation problem exactly as printed in the source, and closed that gap. So parts of the proof on this page are that referee's ([proof.md](proof.md) says which). The supervising AI session read them once by hand and found no gap ([what that reading covered](audit-opus/SECOND-READING.md)). A separate AI audit looked for prior work. A second AI referee (also Claude) re-checked the page on our other machine on 23 December 2026, with separate programs, and confirmed the theorem in both readings. That check had no network access, so it did not compare the quotations with the paper. Its report is not in this folder. Nothing here is in Lean.

**Finding the shortest schedule for sensors that harvest energy while they wait is strongly NP-hard.** This proves Conjecture 1 of Muhammad Shahid Iqbal, Yalcin Sadi and Sinem Coleri (2020). Unless P = NP, no method solves every case exactly in a time that grows like a power of the size of the input. Nor is there a single method that accepts every wanted precision $`\varepsilon`$ and reaches it in a time that grows like a power of the input size and of $`1/\varepsilon`$. A fast method for one fixed precision, such as one percent, is not ruled out.

This is a short result with a routine method: harvesting is made so weak that the problem turns into a classical one about late jobs.

**Links:** [proof](proof.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [referee report](audit-opus/AUDIT.md) · [second reading](audit-opus/SECOND-READING.md)

## In plain words

A base station sends out power by radio all the time. Small sensors around it catch this energy. Each sensor has some data to send back, once, and only one sensor may send at a time. When should each one send, and how strongly, so that all are finished as soon as possible?

A sensor that sends late has had more time to charge. It can send with more power, which is faster, up to a power limit. So the order matters. With 20 sensors there are more than two billion billion orders. Is there a clever way to find the best one without trying them all?

The authors suspected that there is none, and gave reasons, but no proof. We prove it in the usual sense of the theory of computation: a fast method for this problem would give fast methods for thousands of other problems for which nobody has found one.

**A small example, and a surprise.** Take three equal sensors. Each must send 1 unit of data. A slot of length 1 at full power is just enough, and it uses 1 unit of energy. Each sensor starts with half a unit and gains a quarter of a unit per unit of time.

* **In an order,** the first sensor cannot afford full power at the start. Its slot has length about 1.5155. After that the others have enough energy for slots of length 1. The total is about 3.5155, and no order does better, with or without waiting.
* **The optimisation problem as printed** in the paper has a variable for each pair, which says who comes first. Nothing in it rules out a circle: 1 before 2, 2 before 3, 3 before 1. Then each sensor counts the harvest of one full slot before its own, all three can send at full power, and the total length is 3.

The text of the paper makes clear that a real order is meant. We prove hardness for both readings.

## Exact statement

**The problem.** User $`i=1,\ldots,N`$ must send $`D_i`$ bits, starts with energy $`B_i`$ and harvests at rate $`C_i`$. The unknowns are an initial wait $`\tau_0\ge0`$, slot lengths $`\tau_i\ge0`$, powers $`P_i`$ and variables $`a_{ij}\in\{0,1\}`$. Minimise $`\tau_0+\tau_1+\cdots+\tau_N`$ subject to

```math
\begin{aligned}
W\tau_i\log_2(1+k_iP_i)&\ge D_i, & 0\le P_i&\le P_{\max},\\
B_i+C_i\sum_{j=0}^Na_{ji}\tau_j+(C_i-P_i)\tau_i&\ge0, & a_{ij}+a_{ji}&=1\quad(i<j).
\end{aligned}
```

This is problem (3a)–(3f) of the paper, called MLSP. Here $`a_{ij}=1`$ means that user $`i`$ sends before user $`j`$. The paper does not define $`a_{0i}`$ and $`a_{ii}`$. We take $`a_{0i}=1`$ and $`a_{ii}=0`$. The theorem also holds if the program may choose them freely, see the remarks at the end of section 5 of [proof.md](proof.md).

* **Reading 1, an order:** the $`a_{ij}`$ come from an order of the users. This is what the paper means.
* **Reading 2, as printed:** the $`a_{ij}`$ satisfy only $`a_{ij}+a_{ji}=1`$, so circles are allowed.

**Theorem.**

1. *Reading 1.* MLSP is strongly NP-hard. If all users have the same harvesting rate, it is still NP-hard.
2. *Reading 2.* MLSP is strongly NP-hard, even if all users have the same harvesting rate.

In both cases this holds already for $`W=P_{\max}=k_i=1`$. Unless P = NP, there is no fully polynomial-time approximation scheme in either reading.

"NP-hard" refers to the question whether there is a schedule of length at most a given rational number. "Strongly" means that the problem stays hard when all numbers in the input are small.

**The conjecture** (p. 8 of the arXiv version) reads "MLSP is NP-hard." The authors write that "a formal proof demonstrating the reduction of an NP complete problem to the decision version of MLSP in polynomial time cannot be provided."

## Why it works

Let the harvesting rates be tiny. Then the schedule is almost as long as the sum of the shortest possible slots, whatever the order is. What remains is a small correction. We choose the starting energies so that a user pays a small price for each unit of time that it sends *too early*. The total price is then, up to a tiny error, a sum of weighted delays.

Read the schedule backwards, and "too early" becomes "too late". This is the classical problem of jobs on one machine, each with a due date and a penalty for being late. It is known to be hard. We include a full proof of that, too.

## Credit

* **The problem and the conjecture:** Muhammad Shahid Iqbal, Yalcin Sadi and Sinem Coleri, *Minimum Length Scheduling for Full Duplex Time-Critical Wireless Powered Communication Networks*, *IEEE Transactions on Wireless Communications* 19(9) (2020), 5993–6006, [doi:10.1109/twc.2020.2999130](https://doi.org/10.1109/twc.2020.2999130), [arXiv:2002.00586](https://arxiv.org/abs/2002.00586).
* **A related hardness proof by the same authors:** the version with a finite set of data rates is NP-hard, [arXiv:2002.05525](https://arxiv.org/abs/2002.05525), Theorem 1.
* **The hard problem we start from:** weighted tardiness, known since 1977. References are in [PRIOR_WORK.md](PRIOR_WORK.md).
* An AI agent (Claude) and an AI referee (Claude) wrote the proof. See the status note at the top.

**We do not claim that the reduction is new.** Jobs that get shorter when they start later are a well-known topic in scheduling, and we have not read the closest papers. We found no earlier proof of the conjecture itself, and we do not claim to be first.

## Limits

* **The power limit matters in our construction.** Every user in it sends at full power, or is forced into a slightly longer slot because full power is not affordable. The authors' own argument is about a limit so high that it never plays a role. **That case is open.**
* **The harvesting rates are free inputs here.** In the paper they follow from physical quantities through a formula.
* We do not claim that the decision problem is in NP.
* Hardness is about the worst case. It does not say that typical networks are hard, or that good approximate methods fail.

**Not to be confused** with another problem of nearly the same name: Goussevskaia, Oswald and Wattenhofer ([MobiHoc 2007](https://doi.org/10.1145/1288107.1288122), 100–109) proved NP-completeness of a different scheduling problem, in which several links may send at the same time and disturb each other, while here one user sends at a time and energy is harvested meanwhile. We know that result only from how [arXiv:1301.4738](https://arxiv.org/abs/1301.4738) cites it.

## Running the checks

From this folder, run `bash verify.sh`. It needs Python 3 with its standard library and takes about ten seconds. The programs were made when this page was put together. The first referee has not read them, the second has.

| Command | What it checks |
|---|---|
| `python3 checks/example.py` | The three-user example and the numerical constants of the proof. |
| `python3 checks/lemma0.py` | Lemma 0 on 32 small instances, in whole numbers. |
| `python3 checks/lemma1.py` | The error bound of Lemma 1 on 60 random instances, with 50 digits. For orders the shortest schedule is computed. For circles only one feasible schedule is, so the lower bound is not tested there. |
| `python3 checks/cycles.py` | The reduction for reading 2 on 42 small instances with three bins, in whole numbers. For 13 of them all 32,768 choices are tried. |

Two altered statements are also tested and must be rejected: Lemma 0 with another weight, and Lemma 1 without reading the schedule backwards. The proof does not use a computer.
