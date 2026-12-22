# SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *`EXTENSION.md` is now [access.md](../access.md). It has since been read by two other AI agents, who agree with it. `PRIOR-WORK.md` is now [PRIOR_WORK.md](../PRIOR_WORK.md). Passages in square brackets shorten the original.*

I tried to break this and could not. The counterexample is correct, it refutes the quoted conjecture in the paper's own model, and the order $`N-1`$ theorem holds in the class stated, in both directions. The fixes concern scope, credit and wording. None touches a proof step.

## What I attacked

**(a) Source.** Read from the page images of the PDF.

* The quotation is exact (p. 2643, left column, before (25)). (25) is $`\{q_{i|S}: i\in S, S\subseteq M\}`$, singletons only.
* The singleton reading is forced twice by the paper itself. Two sentences earlier it says the marginals "are not enough to characterize the probability transition matrix", which would be false for all-subset marginals. Page 2639 says stability "can be characterized with only the marginal probabilities of success of users $`(\{q_{i|\mathcal T}\})`$". The files cite neither (fix 1).
* Arrivals are i.i.d. Bernoulli, independent across users. (5) is $`Q^{t+1}=[Q^t-Y^t]^++\beta^t`$, queue at the slot beginning and late arrivals, as used. Footnote 1 allows $`Y=1`$ at an empty queue, so potential service is the paper's convention too.
* Definition 3 is the closure of stable rates for a **given protocol**. The next paragraph defines the ALOHA region as a union over $`p`$. The conjecture says "for a fixed transmission probability", so fixed $`p`$ is right, but the difference is not disclosed (fix 2).
* Probability one is allowed: Theorem 4 and its discussion treat "ALOHA with transmission probability one, i.e., persistent ALOHA". It is not needed either. **Witness with everything strictly inside (0,1):** access $`99/100`$ for all, rates $`(1/4,1/4,53/250)`$, pair law $`\frac14(1\pm\frac9{10})`$, user 3 succeeding with probability $`4/5`$ alone and $`1/100`$ in company. All cells of (1) are positive. Independent opportunity rate $`8217/40000=0.2054`$, correlated at least $`0.21598`$. See `EXTENSION.md`. Simplest change to the original: shared bit, access $`9/10`$ for all, rates $`(1/4,1/4,459/2500)`$, where $`9/50<459/2500<117/625`$.

**(b) Are correlated receptions excluded?** No. (1) is an arbitrary law on received subsets for each transmitting set. Independence is assumed only from slot to slot. (3) lists the joint success probability separately from the marginals. The irreducibility example $`q_{i|i}>0`$ and the dominance assumption of §VI-B both hold for the witness.

**(c) Theorem 1.** Checked line by line.

* Queues 1 and 2 are autonomous, since their success ignores company and the coins are drawn regardless.
* The supremum formula satisfies the late-arrival recursion. Negative drift gives finiteness at all times.
* $`z=1/2`$, $`h=1/3`$ by rate balance and cut flux.
* Given the **whole** past service history the two queues are functions of independent arrival streams, so joint emptiness is $`\mathbb E G^2`$. Coarsening to the last bit is conditional Jensen, and $`(3/8,5/8)`$ is right.
* There is no loop from throughput to recurrence. The argument builds a stationary joint law from the past, then couples any start to it: first queues 1 and 2, then queue 3. Convergence (8) follows directly.
* Divergence uses the forward ergodic theorem after the finite coalescence time, and it kills (9) as well.
* Openness in all three coordinates holds, so closure is handled.

**(d) Theorem 2.** Both directions stand.

* Pairwise nested couplings suffice, because fact 1 redraws the coupling each slot given ordered states.
* The minimal-total-length argument for uniqueness of the recurrent class works with $`p_i<1`$: any larger attempted set, cut down to the original nonempty users and the backlogged ones, is attempted with positive probability from the original state.
* The sufficiency step preserves the one-step kernel given the past. The escape step uses strict $`v_i>\lambda_i\ge m_i(J)`$ and finitely many sums, and contradicts recurrence of the mixed-rate full chain, which is positive recurrent by comparison with $`v`$.
* The closure step is right: $`L\subseteq S`$, and each $`v\in S`$ is a limit of $`\lambda<v`$ in $`L`$.
* Data count: the kernel for $`J`$ needs orders through $`|J|\le N-1`$, and $`m_i(J)`$ needs order one.
* Lower bound: the laws (4) agree through order $`N-2`$ for every transmitting set. The most-recent-first replacement has a nonnegative product increment, and the first gives $`\prod p_i^2(1-a_i)h_i`$. The strictness addendum in §5.3 is also right, including the $`m=2`$, $`\epsilon=1`$ endpoint.
* For $`N=2`$, order one, nested coupling is exactly the paper's $`Q_1,Q_2\ge0`$ and the result is its Lemma 1 (fix 3).

**(e) Machine checks.** Rerun on copies. Both Python scripts pass as documented. Lean compiles in 8 s. Six printed theorems use the three allowed axioms and two use none. There is no sorry, native_decide or declared axiom. `RESULT.md` and `faithfulness.md` describe the Lean scope honestly: no random queue is formalised, and Theorem 2 is not in Lean at all.

* `mutate.py` rejects its 33 corruptions, but adding 1/10000 to an exactly pinned value is a weak test. My 13 structural corruptions (`reject.py`: swapped laws, anticorrelated pair, early-arrival values, negative mass, another geometric law and so on) are all rejected too.
* Eight altered Lean files (`mutlean.sh`), including $`18/80`$, rate $`31/160`$, independent bits in `shared`, a non-nested decoder and an early-arrival recursion, all fail to compile. Two of those failures (the false decoder tables) are kernel-decided falsehoods. The others only show that the given proof no longer works.

## My own computations

| Check | Result |
|---|---|
| Stationary opportunity rate, shared, two-sided bracket by pmf propagation | $`0.225380819`$, above $`17/80=0.2125`$; the first step from the product start gives $`0.2125`$ exactly |
| Same, independent | $`0.2`$ |
| Protocol simulation, $`2\cdot10^8`$ slots, 2 seeds, independent | final $`Q_3`$ 1,260,843 and 1,265,529; drift $`0.0063`$ against predicted $`0.00625`$ |
| Same, shared | final $`Q_3`$ 12 and 20, mean 17; also drains from $`Q_3=20000`$ |
| Strict witness, $`p=0.99`$ | independent $`Q_3=1{,}300{,}591`$; correlated $`21`$, mean 22 |
| Bound (5), $`m=3`$, unequal $`p`$ and $`a`$, $`\epsilon=0.9`$ | bound $`0.365066112`$, attained after one step; limit $`0.365189149`$ |
| Upper bound, $`N=3`$, all queues interacting, only the order-3 term varied ($`\epsilon=\pm0.9`$) | predicted threshold $`0.631647`$ for both laws; at $`\mp0.015`$ both stay near 18, at $`+0.015`$ both grow to about 920 |

The simulator draws the received set from the transmitting set and does not use the potential-service reduction. The truncation in the brackets is at 60 (34 for $`m=3`$), with negligible edge mass. These are floating-point values, not interval proofs.

## Required fixes

**1. `RESULT.md`, singleton reading.** [Replacement text: say that the paper itself forces the reading with single users, quote p. 2643 and p. 2639, and say that model (1) allows any joint law within a slot. Applied in "Exact statements".]

**2. `RESULT.md`, scope of the region.** [Replacement text: say that the region is the one at a fixed access vector and that the paper also defines a union over access vectors. If `EXTENSION.md` is reviewed and adopted, say that the witness separates that union too. Applied in the second form.]

**3. `RESULT.md` and `proof.md`, credit for $`N=2`$.** [Replacement text: sufficiency for $`N=2`$ is Lemma 1 of the paper, and the new content is $`N\ge3`$. Applied in both files.]

**4. `RESULT.md`, undefined term.** [Replacement text: define "late" arrivals and say that access probability one is allowed in the paper. Applied.]

**5. `RESULT.md`, "user" used for a person.** [Replacement text: say that the three-queue construction and the shared-history idea came with the problem statement. Applied, with their origin added.]

## Optional remarks

* State the interior witness, since a referee will ask whether access one is essential. Theorem 2 covers all positive $`p`$, but `RESULT.md` gives no numbers.
* The $`p`$-optimised region also separates, with the original numbers. This is the best cheap strengthening. Proof in `EXTENSION.md`.
* The shared threshold at $`(1/4,1/4)`$ is numerically $`0.2253808`$. It would show readers how loose $`17/80`$ is. Label it numerical.
* `proof.md` §5.1, necessity: write "At any viable prefix $`J\ne M`$".
* `proof.md` §5.3, last paragraph: say the other queues have no arrivals in the extra slot. As written the difference $`p_1`$ needs that.
* Describe `mutate.py` as a perturbation test. The structural cases in `reject.py` are the more convincing ones.

## Not checked

* Priority. I ran no web search. I confirmed only that Dimitriou and Pappas §VI uses the joint empty probability in a three-user region, via individual success probabilities, and that Semantic Scholar lists 335 citations. One narrow arXiv API query returned nothing. I did not open Szpankowski (1994), Luo and Ephremides, Borst et al., or the paper's reference [14], which holds the proof of its Theorem 5.
* The wide repository and index sweep in `PRIOR-WORK.md`, and its URLs.
* The other files of the literature search.
* The general theorem beyond reading the proof and the $`N=3`$ and $`N=4`$ numerics above.
* The question in `ESCALATION.md` about laws without nested coupling.

## Files

`sim3.c`, `exact.py`, `upper3.py`, `witness_check.py`, `reject.py`, `mutlean.sh`, `EXTENSION.md` (not reviewed at that time).
