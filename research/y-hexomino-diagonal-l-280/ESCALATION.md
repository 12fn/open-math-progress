# DONE

The minimum is 280 under the free-tile, symmetric-board convention. The full lower-bound computation has passed. No smaller case is unresolved. The remaining trust question is formal verification of the finite searches.

**Best lead.** The decisive step was to leave a full-width strip of adjustable height between two independently tiled ends. This lets each scan stop before its family of reachable boundaries becomes too expensive. A trie with one four-bit letter per column supports transfer of a whole row, and the residual strip can then be exact-covered one column at a time. On the last board, width 36 and side 41, scanning from the notched side made the join practical.

**Harder follow-up.** What is the least diagonal L for this Y with a tiling in which both straight cuts from the reentrant corner to the opposite outside edges cross tile interiors? This removes the published two-rectangle construction and asks whether a genuinely interlocking optimum exists at the same area or requires more tiles. A pair of Boolean flags recording which cuts have been crossed would adapt the search to this question. No answer is asserted.
