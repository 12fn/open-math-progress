# DONE

The real-feature equality in item 2 is fully settled for positive sample
and feature counts. The proof and the Lean theorems cover the whole
intermediate range. Two independently constructed certificate families
also cover all requested finite cases. I see no remaining mathematical
gap in that claim. Priority is subject to the limits in [PRIOR_WORK.md](PRIOR_WORK.md).

The decisive step is to move a minimum odd cut by a transposition. If it
moves, every label in the cut must separate the two swapped points. That
forces a bipartition even when the middle disjointness graph itself has
odd cycles.

The natural harder question is whether **one list of features works for
every prefix length**. See [CONJECTURES.md](CONJECTURES.md). The best lead
is the descending matching construction in `extra.py`. It would suffice to
order and orient the top pairs and choose the matchings so that at each
rank $j$ the first $\binom mj$ upper slots satisfy Hall's condition against
the $j$-sets. The general theorem gives no control over these particular
slots. I would look for a way to exchange upper pairs while preserving the
already covered ranks.
