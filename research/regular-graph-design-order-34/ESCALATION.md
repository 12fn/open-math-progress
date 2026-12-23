*Update, 21 December 2026: order 28 has since been excluded by computer search, see [cubic neighbourhood design spectrum](../cubic-neighbourhood-design-spectrum/README.md). The text below is the record from 20 December.*

# Assessment

**PARTIAL-PROMISING for the two orders together. DONE at 34.**

The question asked for an example at either missing order. The connected order-34 example reaches that target, and the positive verification is short. I do not think the missing negative or positive answer at 28 is close on this hardware. The remaining graph class includes graphs with many different local structures. Losing every nontrivial block symmetry removes the compression that found the construction at 34.

## Single best lead for 28

Build a complete isomorph-free generator of connected nonbipartite cubic graphs of order 28 and girth five or six, pruning with rigorous certificates before exact cover. For scale, [Meringer's table](https://www.mathe2.uni-bayreuth.de/markus/reggraphs.html) reports 656,783,890 connected graphs before the extra restrictions. This external estimate plays no role in the proofs.

The practical question is how much of that search can be eliminated in batches. For a partial graph, try to propagate the pentagon inequality in the proof, then use integer separating weights on residual pairs as soon as the possible four-cliques are constrained. A certificate for a family would need a uniform bound on the weight of every possible four-clique and a lower bound on total edge weight for every completion. On individual graphs this already works well in the bipartite census. Neither a comparable success rate outside it nor a useful bound for a large family is established. The remaining leaves need exact cover. A second generation method, or a verified record of all extensions and isomorphisms, would be needed for a conclusive negative result.

## Harder follow-up at 34

How many isomorphism types of cubic graphs of girth at least five on 34 vertices admit the specified completion? In particular, is there one whose graph has trivial automorphism group? The order-four witness here says nothing about that requirement.
