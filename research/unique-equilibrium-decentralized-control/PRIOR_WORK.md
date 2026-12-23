# Prior work and credit

Checked 23 December 2026. We found no earlier proof of Conjecture 1. Not finding one is not proof that none exists, and we make no priority claim.

## The source

**Yan Jiang, Wenqi Cui, Baosen Zhang and Jorge Cortés**, *Equilibria of Fully Decentralized Learning in Networked Systems*, 5th Annual Learning for Dynamics and Control Conference, PMLR 211 (2023), 333–345, [proceedings page](https://proceedings.mlr.press/v211/jiang23a.html), [arXiv:2305.09002](https://arxiv.org/abs/2305.09002). Page numbers are those of the arXiv version.

* **Already there:** the game, the cost formula (Lemma 1), strict convexity of each cost in the player's own gain (Lemma 2), existence of an equilibrium for every symmetric negative definite $`A`$ (Theorem 1), and uniqueness for two players with zero control penalties (p. 7).
* **Conjecture 1** (p. 7): uniqueness for $`n`$ players under strict diagonal dominance. The authors add: "The proof of Conjecture 1 for the general n-player game is a direction of future research."
* **What this page adds:** uniqueness for every $`n`$, every $`\rho_i\ge0`$ and every symmetric negative definite $`A`$, and an example in which Rosen's condition (15) fails.

The conjecture is also question [FRL-406](https://frontierrltheory.com/questions/frl-406.html) of the FrontierRL list. On 23 December 2026 it was listed there with the status "Conjecture".

## Tools

Cramer's rule, the strict convexity of $`-\log\det`$ on positive definite matrices, and the idea of a potential game are all standard. Rosen's uniqueness theorem is from J. B. Rosen, *Existence and uniqueness of equilibrium points for concave n-person games*, *Econometrica* 33(3) (1965), 520–534, [doi:10.2307/1911749](https://doi.org/10.2307/1911749). We know it from the paper above and did not open it.

## Related games

We know these three papers **by title only**. They appear to study a different game, in which the state is a single number.

* Benita Nortmann, Mario Sassano and Thulasi Mylvaganam, *Feedback Nash equilibria for scalar N-player linear quadratic dynamic games*, *Automatica* 174 (2025), 112133, [doi:10.1016/j.automatica.2025.112133](https://doi.org/10.1016/j.automatica.2025.112133).
* Giulio Salizzoni, Reda Ouhamma and Maryam Kamgarpour, *Nash equilibria in scalar discrete-time linear quadratic games*, European Control Conference (2025), 2416–2421, [doi:10.23919/ecc65951.2025.11187226](https://doi.org/10.23919/ecc65951.2025.11187226).
* Chiara Cavalagli, Alberto Bemporad and Mario Zanon, *Characterization and Computation of Feedback Nash Equilibria in Scalar Discounted N-Player Linear Quadratic Games*, *IEEE Control Systems Letters* 10 (2026), 919–924, [doi:10.1109/lcsys.2026.3703771](https://doi.org/10.1109/lcsys.2026.3703771).

The FrontierRL page also lists a later paper by Dong and Cui, [arXiv:2609.30602](https://arxiv.org/abs/2609.30602). As described there, it is about a voltage regulator in discrete time with a shared objective. We did not read it.

## Not opened, not searched

* The audit used DataCite, Crossref, OpenCitations, Europe PMC and several public lists of open and solved problems. Lists of citing papers were nearly empty.
* On 23 December 2026 the supervising session searched code and issues on GitHub by arXiv number and by topic, including "potential game" together with the topic, and found no competing claim. The public question list FRL-406 (synth-laboratories/rl) still states the conjecture as open.
* Not searched: Google Scholar, Semantic Scholar, OpenAlex, zbMATH, MathSciNet, MathOverflow, arXiv full text, and the authors' home pages.
