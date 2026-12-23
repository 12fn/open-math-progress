# Conjectures and open questions

Nothing here is proved. Conjecture 5.7 and Conjecture 10.1 of the source are no longer listed because [proof.md](proof.md) proves them (written by an AI agent, read by two AI referees, no human review).

## Open questions

1. **Non-maximal models.** Let the full-leak model have dimension below |E| + |In ∪ Out|. Which leak sets L keep the dimension? The Hall-type condition (H) of Theorem B is sufficient.
   *Evidence that it is not necessary:* among models with 4 compartments (up to relabelling) and one output that every compartment can reach, over all leak sets, (H) fails in 35,122 non-maximal cases and the dimension is still kept in 12,405 of them (ranks modulo a prime). A smallest example with one output that every compartment can reach: edges 1→2, 2→1, Out = {1}, In = {2}, L = {1}.
   *Later:* [another page](../leak-dimension-formula/README.md) proves an exact test, by linear algebra at one generic matrix. It agrees with all 35,122 cases. A rule that can be read off the graph is still missing.
2. **Fewer leaks than |In ∪ Out|.** Theorem B does not say when such a model is identifiable. Known results on removing the sole leak belong here. For two-way paths, and for two-way trees whose only input is also an output, unrefereed 2026 results claim a full answer, see [PRIOR_WORK.md](PRIOR_WORK.md). When every compartment has a path to an output, the full-leak model has maximal dimension and at most one sink has no leak, the answer is proved on [another page](../leak-dimension-formula/README.md): the model is identifiable exactly when all leaks can be joined to different input or output compartments by paths that share no compartment.
3. **Maximal dimension from the graph.** Theorem B reduces identifiability with |In ∪ Out| leaks to one number, the dimension of the full-leak model. A graph criterion for that number to be maximal is still missing; we know of none for general graphs. For two-way paths the same paper claims one.
4. **Common factors.** Parts 2 and 3 of Theorem B and Theorem C are about the coefficient map of the 2022 paper, which is not divided by common factors. We did not study what they become if the equations are divided first, as in the 2014 paper of Meshkat and Sullivant. Theorem A and Part 1 of Theorem B hold either way.
