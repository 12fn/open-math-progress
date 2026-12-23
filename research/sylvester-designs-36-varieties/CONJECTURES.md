# Open questions

Notation: $`G`$ is a 5-regular graph on 36 vertices of girth at least 5, and $`p`$ is its number of 5-cycles. The Sylvester graph has $`p=144`$. See [proof.md](proof.md). Nothing on this page is proved unless it says so.

## 1. Sylvester designs are A-optimal among all binary equireplicate designs (not ours)

This contains the conjecture of Bailey, Cameron, Soicher and Williams for equireplicate binary designs. Bailey and Cameron's Conjecture 3.4.1 is wider still: it also allows repeated varieties in a block and unequal replication, and it includes D- and E-optimality.

By [Theorem E](all-block-designs.md), designs with repeats or unequal replication cannot win for A or D. So for these two criteria the wider conjecture comes down to binary equireplicate designs. For E-optimality this is not known.

* **What is proved.** The A- and D-statements hold when every variety lies in a clean block that belongs to a set of six disjoint blocks. In general a better design needs an excess graph of girth at least 5 with $`117\le p\le143`$.
* **What a graph argument cannot do.** There is a graph with $`p=137`$ whose value beats Sylvester (checked exactly in `checks/check.py`). So one must use that the complete graph plus $`G`$ splits into 48 copies of $`K_6`$.
* **A route that fails in its simplest form.** For a block $`B`$ let $`E(B)`$ be the number of edges of $`G`$ inside it. Let $`\Phi(B)`$ be the sum, over ordered pairs $`(x,z)`$ in $`B`$ at distance at least 3, of 5 minus the number of paths of length 3 from $`x`$ to $`z`$. Over the 48 blocks of a design, $`\sum\Phi=10(p-108)`$ and $`\sum E=180`$. So $`\Phi\ge30-6E`$ for all blocks would prove the A- and D-statements for resolvable designs. It holds for $`E=0`$ in a resolvable design (section 6 of the proof) and trivially for $`E\ge5`$. For arbitrary sets of six vertices it is false for $`E=1,2,3,4`$ (`checks/block_inequality.py` gives examples). Whether it holds, at least on average, for the blocks of a real design is open.
* **Evidence.** Weak. In `checks/sanity.py`, 60 perturbed Sylvester designs were all worse. Longer random searches over symmetric designs never reached a design whose excess graph has girth 5, so they say nothing.

## 2. If G has an independent perfect code, then p ≥ 144

An independent perfect code is a set of 6 pairwise non-adjacent vertices such that every other vertex has exactly one neighbour in the set.

* **What is proved.** $`p\ge117`$ always, and $`p\ge144`$ when such codes cover the vertices. One code alone gives only $`f(x)\ge5`$ on its own six vertices.
* **Why it matters.** It would prove the A- and D-statements for every resolvable design with at least one clean block. It would also cover every resolvable design with a replicate made of six stars (a vertex and its 5 neighbours), since the six centres form such a code.
* **Evidence.** A random search over graphs with a fixed perfect code found no value below 144. It found few graphs and could easily miss rare ones. The program is not published here, so take this as a hint only.

## 3. How small can p be?

The proved lower bound is 117. The smallest value we have found is 137. The number of graphs with $`p\le143`$ decides whether checking them one by one is realistic. We have no good estimate of it.

## 4. E-optimality

Is the smallest $`\mu_i`$ of a design with 36 varieties in 48 blocks of 6 at most 39, its value for the Sylvester designs? We show this only when the excess graph has girth at least 5 and at least 144 pentagons.
