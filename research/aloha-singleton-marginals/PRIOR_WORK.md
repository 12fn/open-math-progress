# Prior work and credit

Checked 22 December 2026. We found no earlier example, disproof or other answer to the conjecture. Not finding one is not proof that none exists, and we make no priority claim. The two-user case of Theorem 2 and part of its method are not new, as explained below.

## The source

Vidyut Naware, Gökhan Mergen and Lang Tong, [*Stability and Delay of Finite-User Slotted ALOHA With Multipacket Reception*](https://doi.org/10.1109/TIT.2005.850060), *IEEE Transactions on Information Theory* 51, no. 7 (2005), 2636–2656.

* The conjecture is in §VI-B on p. 2643, just before (25). It has no number. It concerns a fixed transmission probability.
* **Two users.** Lemma 1, with (10) and (11) on p. 2639, gives the stability region for two users as a formula in the individual success probabilities, when company does not help. This is the case $`N=2`$ of the sufficiency half of our Theorem 2.
* **Any number of users.** Equations (26) to (28) and Theorem 5 on p. 2643 give a sufficient condition for stability. Some users are kept permanently busy with dummy packets. The remaining queues form a smaller network, and the service rates use the *joint* law of those queues, in (27). The smaller network has at most $`N-1`$ users, so its data have order at most $`N-1`$. The paper does not state this remark about the order, a converse, or an example that shows the order is needed.
* The paper has a second conjecture, on delay for two users (p. 2651). It is a different question.

## Theorem 1: the disproof

These works come closest. None compares two reception laws with equal individual success probabilities.

* **Ioannis Dimitriou and Nikolaos Pappas**, *Stable Throughput and Delay Analysis of a Random Access Network With Queue-Aware Transmission*, [arXiv:1704.02902](https://arxiv.org/abs/1704.02902) and [*IEEE Transactions on Wireless Communications* 17 (2018), 3170–3184](https://doi.org/10.1109/TWC.2018.2808195). In their §VI the service of a busy third user uses the probability that the two other queues are both empty. That is also the key quantity here. Their calculation is for capture channels, where at most one packet succeeds. There the individual probabilities already fix the whole law.
* **Jie Luo and Anthony Ephremides**, [*On the throughput, capacity, and stability regions of random multiple access*](https://doi.org/10.1109/TIT.2006.874518), *IEEE Transactions on Information Theory* 52 (2006), 2593–2607. They use the correlation of queues for an outer bound. They also state a conjecture on how the region depends on the access probabilities. That is another question.
* **Lin Dai**, [*A Theoretical Framework for Random Access: Stability Regions and Transmission Control*](https://doi.org/10.1109/TNET.2022.3164458), *IEEE/ACM Transactions on Networking* 30 (2022), 2173–2200, uses an independence assumption, and works out multipacket reception for two nodes.
* **Ka-Hung Hui, Wing Cheong Lau and Onching Yue**, [*Partial Interference and Its Performance Impact on Wireless Multiple Access Networks*](https://doi.org/10.1155/2010/735083), *EURASIP Journal on Wireless Communications and Networking* 2010, assume that receptions in a slot are independent.

## Theorem 2: the order N − 1

* **Dummy packets.** Ramesh Rao and Anthony Ephremides, [*On the stability of interacting queues in a multiple-access system*](https://doi.org/10.1109/18.21216), *IEEE Transactions on Information Theory* 34 (1988), 918–930.
* **Isolating one queue, dominance and induction over the users.** Wojciech Szpankowski, [*Stability conditions for some distributed systems: buffered random access systems*](https://doi.org/10.2307/1427448), *Advances in Applied Probability* 26 (1994), 498–515, for the collision channel.
* **Stability inside a region and instability outside its closure.** Sem Borst, Matthieu Jonckheere and Lasse Leskelä, *Stability of Parallel Queueing Systems with Coupled Service Rates*, [arXiv:1001.1560](https://arxiv.org/abs/1001.1560) and [*Discrete Event Dynamic Systems* 18 (2008), 447–472](https://doi.org/10.1007/s10626-007-0021-4), Theorem 4. Their queues run in continuous time and packets never leave at the same moment, so there is no joint law of departures to vary.
* **Three queues.** Toshihisa Ozawa, *Stability of multidimensional skip-free Markov modulated reflecting random walks: Revisit to Malyshev and Menshikov's results and application to queueing networks*, [arXiv:1208.3043](https://arxiv.org/abs/1208.3043). The tests in §3.5.3 and Tables 1 to 4 apply to the slotted model with three users. They use at most pairwise success probabilities of the ordinary queues. So wherever these tests decide, equal pairwise data give equal answers. This is our reading of the tables. The paper does not state the closed region of this model or a lower bound on the order. Its tests could also be used to classify the two networks of Theorem 1, once the two probabilities of joint emptiness are known to differ.

What we did not find in earlier work is a statement that order $`N-1`$ is both enough and necessary in this class, or a family of laws that agree through order $`N-2`$ and have different regions.

## Tools

The construction of a stationary queue from its past is due to R. M. Loynes, [*The stability of a queue with non-independent inter-arrival and service times*](https://doi.org/10.1017/S0305004100036781), *Mathematical Proceedings of the Cambridge Philosophical Society* 58 (1962), 497–520.

## How we searched

We looked at the works that cite the 2005 paper in OpenCitations, Semantic Scholar and OpenAlex, about 300 records, by title and by abstract where one was available. The full OpenAlex list could not be retrieved. We also searched arXiv, Zenodo, GitHub, MathOverflow and several lists of recent AI results. Some of these searches were cut short by access limits.

## How this work came about

An earlier AI literature search for this project found the conjecture and suggested the three-user example, with its numbers and the argument that conditions on the shared past. The full proof, Theorem 2, the checks and the Lean file were made by a second AI agent. Theorems 3 and 4 were added by the AI referee.
