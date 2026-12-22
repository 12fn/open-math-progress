# Prior work and credit

Checked 22 December 2026. We found no earlier example, disproof or other answer to Conjecture 5 or to the second half of Conjecture 3 in this model. Not finding one is not proof that none exists, and we make no priority claim. Several works already contain the main effect in related problems. They are listed first.

## The source

Akanksha Jaiswal, Arpan Chattopadhyay and Amokh Varma, *Age-of-Information Minimization via Opportunistic Sampling by an Energy Harvesting Source*, [arXiv:2201.02787](https://arxiv.org/abs/2201.02787) and [*IEEE Transactions on Cognitive Communications and Networking* 10, no. 6 (2024), 2296–2310](https://doi.org/10.1109/TCCN.2024.3408462).

* Conjectures 3, 4 and 5 are on p. 7 of version 2 (31 May 2024). Version 1 (8 January 2022) also states them.
* For channels without memory the authors prove the threshold after a probe (Theorem 1) and that the best cost after a probe decreases in the success probability (Lemma 1). For channels with memory they give numerical evidence with two states in §VI-C.
* We read the arXiv version only. The publisher's page did not give us the journal text. We found no correction or withdrawal. The catalogued thesis of the first author has a chapter on this model, Chapter 2, which is not in the public file. We do not know what the journal version or the thesis says about these conjectures.
* Later papers by the authors on [several sources](https://arxiv.org/abs/2408.02570) and on [changing environments](https://arxiv.org/abs/2504.04916) assume that the channel states of different slots are independent.

## The same pattern in three states

**Fabio Cecchi and Peter Jacko**, [*Nearly-optimal scheduling of users with Markovian time-varying transmission rates*](https://doi.org/10.1016/j.peva.2016.02.002), *Performance Evaluation* 99–100 (2016), 16–36 ([open copy](https://pure.tue.nl/ws/portalfiles/portal/72436361/wireless_Markovian3_6_elsarticle_harv_Peter.pdf#page=17)). In §5.1, Example 1, a user has three channel conditions with completion probabilities 0.195, 0.2 and 0.3. The chain moves between neighbouring conditions. The index of the middle condition (13.02) is lower than that of the worst one (14.80), and that of the best one is very large. By their Definition 1, a service price between the first two, such as 14, means serving in conditions 1 and 3 and not in 2. This is the same send/skip/send pattern. They conclude that "this kind of problem is not always solvable by threshold policies". They also give the reason that applies to our three-state example: the potential improvement from condition 2 "is much greater than from condition 1".

*What differs:* they schedule jobs that leave when completed, and service has a price. There is no paid probe, no battery and no age that starts again after each success. Their Theorem 2, on two conditions, puts the better one first.

## Sending more in the worse of two states

**Aresh Dadlani, Hina Tabassum, Muthukrishnan Senthil Kumar and Masoumeh Moradian**, *Joint Freshness and Age-Dispersion Control over Finite-State Markov Wireless Channels*, [arXiv:2609.16569](https://arxiv.org/abs/2609.16569) (September 2026). In Fig. 5(b), at age 4 with no dispersion violation, the computed policy transmits with probability 0 in the good state and 0.50 in the bad one. The success probabilities are 0.95 and 0.20, and the channel changes with probability 0.05 per slot. The authors discuss a "non-monotone channel-dependent behavior" at other ages and attribute it to their joint objective.

*What differs:* they minimize how often the age or its dispersion exceeds a limit, under a bound on the average transmission rate. There is no battery and no charge for a probe. The figure shows one computed, randomized policy. It does not claim that sending in the bad state is strictly better, or that no threshold policy is optimal.

**Sunjung Kang, Vishrant Tripathi and Christopher G. Brinton**, *Age-Optimal Transmit Power Control for LEO Satellite IoT Systems*, [arXiv:2612.18139](https://arxiv.org/abs/2612.18139) (December 2026). In Fig. 2 the age at which the sensor starts to transmit depends on the phase of the satellite. The authors compare phases 4 and 6, which are at equal distance, and explain that the controller waits longer when better phases are coming. On the curve for average power 0.4 we read a threshold of about 49 at phase 4 and about 65 at phase 7, and phase 7 is the nearer one. So at age 55 that policy transmits on the worse link and waits on the better one. This second comparison is our reading of the plot. The authors do not state it.

*What differs:* the link follows a fixed, predictable cycle of ten phases, and the decision is about transmit power. There is no harvesting and no probe.

## Related effects

* **Ahmed Arafa, Jing Yang, Sennur Ulukus and H. Vincent Poor**, [*Timely Status Updating Over Erasure Channels Using an Energy Harvesting Sensor: Single and Multiple Sources*](https://doi.org/10.1109/TGCN.2021.3105881), *IEEE Transactions on Green Communications and Networking* 6 (2022), 6–19, with an [earlier version of the single-source part](https://arxiv.org/abs/1811.04912). With a battery of one unit and no feedback, the sensor waits for a certain age if the erasure probability is below 1/2 and sends as soon as it can otherwise (Theorem 2). They remark that the sensor "should be more eager to send new updates if the erasure probability is high". This is the direction of our two-state example. *What differs:* the erasure probability is fixed, so the comparison is between two systems, not between two states of one channel.
* **Mehdi Salehi Heydar Abad, Ozgur Ercetin and Deniz Gündüz**, [*Channel Sensing and Communication over a Time-Correlated Channel with an Energy Harvesting Transmitter*](https://doi.org/10.1109/TGCN.2017.2766173), *IEEE Transactions on Green Communications and Networking* 2 (2018), 114–126, [arXiv:1703.10519](https://arxiv.org/abs/1703.10519). They have a battery, a paid look at a two-state channel with memory, and a discounted objective. In Appendix D they define the action that defers in the good state and transmits in the bad one, and argue that transmitting in both is better. Their reason, that saving the energy cannot earn more later than sending earns now, is also the idea behind our Proposition in Section 6 of [proof.md](proof.md). *What differs:* they maximize delivered bits. A bit is worth the same whenever it arrives, apart from the discount. With age as the cost, a delivery is worth more after a longer wait. That is why the answer can be the opposite, and why our Proposition needs the assumption on the worst state.

## What we did not find elsewhere

* a reversal in the model of the source paper, with a paid probe, a battery and an age, where probing itself is strictly optimal;
* the hand proof at discount factor 1/2, and the bound on $`h_{21}`$ in it;
* a failure of the second half of Conjecture 3 for channels with memory;
* the Proposition on one remaining transmission, although its main idea is in Salehi Heydar Abad, Ercetin and Gündüz.

We did not search separately for the theorem in [proof.md](proof.md), Section 5, on when the second half of Conjecture 3 is true. It extends the source's own induction for Lemma 1 by a standard argument, and we do not claim that it is new.

## How we searched

One AI agent looked for work on all these points. It went through the papers that cite the source in Semantic Scholar (21) and OpenCitations, by title and by abstract where there was one. OpenAlex counts 26, but its list could not be retrieved. It also searched arXiv, Zenodo, DataCite, GitHub and several lists of recent AI results, and checked version 1 against version 2 of the source. Some searches were cut short by access limits. The passages quoted on this page were then read again in the open copies by the session that wrote the page.

## How this work came about

An earlier AI search in the same project identified this gap, some of the related results above, and the original five-state example with its approximate gaps and tail argument. The independent implementations, analytic bounds, formal proof and ordered variants came next, by OpenAI GPT-6.3 Astra. The three-state and two-state examples, the hand proof and the Proposition were added by the first referee, Anthropic Claude. The theorem on the second half of Conjecture 3 was supplied by a second referee, a separate session of Anthropic Claude.
