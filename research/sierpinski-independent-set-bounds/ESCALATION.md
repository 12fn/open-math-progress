# Escalation

**DONE.** The statement in arXiv (7.1), printed (42), has a complete proof and a Lean check starting from the graph. I see no outstanding mathematical step for item 2. Priority remains subject to the limits of the [literature search](PRIOR_WORK.md).

The single most useful observation was to start log-supermodularity at stage one. The occupied junctions there are a matching. After proving a two-sided inequality for the matching-count ratios, the preservation of log-supermodularity under summation turns every later stage into the same argument.

**Harder follow-up.** For which activities $\lambda>0$ do the analogous two endpoint inequalities hold uniformly in $d$ and $m$? More precisely, weight a full independent set $J$ by $\lambda^{|J|}$, take the free energy per vertex, and use pinned counts weighted only by occupied interior vertices. Ask for (7.1) with $1+r^2$ replaced by $1+\lambda r^2$ for both pinned ratios. This convention charges a shared vertex once on gluing. The first place to investigate is the matching sequence with edge weight $\lambda$. This question is separate from the large-dimension expansion and I make no conjecture on its answer.
