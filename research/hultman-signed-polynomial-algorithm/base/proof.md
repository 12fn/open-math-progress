# Counting circular genomes by 3- and 4-break distance

## Statement and conventions

Use the model of Alexeev, Pologova and Alekseyev (APA), [arXiv:1503.05285v3](https://arxiv.org/pdf/1503.05285v3), §§2–4. Fix the circular order \((+1,\ldots,+n)\). In the signed model let \(Q\) range over all circular one-chromosome genomes on those genes. In the unsigned model require co-orientation. Write \(C_\alpha(p)\) for the number of these \(Q\)'s with breakpoint cycle lengths forming the partition \(p\) of \(n\), where \(\alpha=2\) for signed and \(1\) for unsigned. Define \(T_{\alpha,k}(n,d)\) by counting these \(Q\)'s at distance \(d\).

**Finite theorem.** The four files named A264614, A264615, A264616 and A264617 in [certificates](certificates/) (suffix .txt) give \(T_{1,3},T_{2,3},T_{1,4},T_{2,4}\), respectively, for all \(1\le n\le64\). On each line the first field is \(n\), followed by the entries from \(d=0\) through \(\lfloor n/2\rfloor\) for \(k=3\) or \(\lfloor(n+1)/3\rfloor\) for \(k=4\). All other distances have count zero. For \(1\le n\le30\), [cycles.tsv](certificates/cycles.tsv) gives \((C_1(p),C_2(p))\) for every partition, including unsigned zeros. Its first two fields are \(n\) and the parts in increasing order with repetitions.

Here and below, a vertex is a gene extremity (head or tail). There are three perfect matchings on the same \(2n\) vertices.

* \(I\) pairs the ends of each gene.
* \(B\) pairs consecutive extremities at the junctions of the fixed genome.
* \(G\) does the same for \(Q\).

For unsigned counts, all three matchings must run between heads and tails. For signed counts the third matching may be arbitrary. We retain edge colors and parallel edges. A union of two matchings is a union of alternating cycles. Length means half the edge count, so two parallel edges give length one. A matching \(G\) describes a one-chromosome genome precisely when \(I\cup G\) is connected. Indeed, traversing this cycle starting with gene 1 from tail to head determines one signed circular word with first gene \(+1\). This traversal fixes rotation and direction uniquely. The bipartite condition forces every gene to be positive and conversely. This proves the total
\[
L_\alpha(n)=\alpha^{n-1}(n-1)!
\]
and explains the use of \(n\) circular genes here. The partition \(p\) is read on \(B\cup G\).

The distance allows intermediate adjacency matchings without a one-chromosome constraint. A move rematches at most \(k\) current adjacency edges. For \(n\ge k\) we can pad any smaller move with unchanged edges. For \(n<k\) we use the same at-most convention as the entries obtained by APA (2)–(3), including APA Table 2. Requiring exactly \(k\) distinct available edges even in this range would leave no move. The unsigned restriction is on the genomes being counted. The constructions below can also keep all intermediates bipartite for unsigned inputs.

## Projection to distances

The following verifies the specific distance formulas used from APA (2) and (3), credited there to Alekseyev and Pevzner. Write \(o\) for the number of odd parts and \(r_i\) for the number of parts congruent to \(i\) modulo 3. Then
\[
\begin{aligned}
d_3 &= (n-o)/2 = \sum_{a\in p}\lfloor a/2\rfloor,\\
d_4 &= \left\lceil(n-r_1-\lfloor r_2/2\rfloor)/3\right\rceil
= \sum_{a\in p}\lfloor a/3\rfloor + \lceil r_2/2\rceil .
\end{aligned}
\]
For the second identity expand \(n=3\sum\lfloor a/3\rfloor+r_1+2r_2\) and distinguish even and odd \(r_2\). To see the sharper width in the 4-break case, subtract \(3d_4\) from \(n\). The result is \(r_1+2r_2-3\lceil r_2/2\rceil\ge-1\).

For a lower bound, a move using \(t\) edges changes at most \(t\) old cycles, and the affected vertices form at most \(t\) new cycles. Each such new cycle must use a replaced edge since the cuts left paths. The odd count can increase by at most three on a 3-break, and its parity is fixed by \(n\), so the first expression decreases by at most one. For a 4-break use the integer
\[
g=2\sum\lfloor a/3\rfloor+r_2=(2n-2r_1-r_2)/3.
\]
The increase in \(2r_1+r_2\) is at most eight, so \(g\) decreases by at most two and \(\lceil g/2\rceil\) by at most one. Both target statistics vanish at \(G=B\).

For attainment, in any cycle of length at least \(k\), cut \(k\) consecutive gray (\(G\)) edges along the cycle. Match across each of the \(k-1\) intervening black (\(B\)) edges, leaving one pair of ends to close up. This isolates \(k-1\) unit cycles and shortens the original by \(k-1\). In the bipartite case the remaining pair also has opposite colors by balance. Iterate. For \(k=3\) resolve any residual 2-cycle by one move. For \(k=4\) resolve each residual 3-cycle by one move and take the residual 2-cycles two at a time (a singleton last group is allowed), matching directly to black. This costs exactly the sums displayed above.

## Independent certificate verifier

The following is the matching recurrence of Andrei L. Kanunnikov and Ekaterina A. Vassilieva, [Theorem 2 and §4.2](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v23i1p53) ([preprint, Theorem 2](https://arxiv.org/abs/1409.4356)), specialized to \(\alpha=1,2\). We include the argument to justify the verifier independently of APA. In this argument matchings vary over the complete graph in the signed case and the complete balanced bipartite graph in the unsigned case. In the latter case only color-preserving vertex permutations are needed.

Fix \(B,G\) of type \(p\), **without imposing connectivity with any gene matching**. Let \(D_\alpha(p)\) count matchings \(J\) such that both \(J\cup B\) and \(J\cup G\) are connected. This depends only on \(p\), since cycles of equal length can be identified in matching-color order, starting at corresponding vertices (of like color if bipartite). The same symmetry works when the two matchings share edges.

### Contraction

For \(n=1\), \(D_\alpha((1))=1\). Otherwise fix a vertex \(v\) on a chosen part \(a\), and consider its partner \(w\) in \(J\). Neither its black nor its gray neighbor is allowed, because the corresponding union with \(J\) would have a separate unit cycle. For any other allowed partner remove the two vertices and their \(J\)-edge. Splice their two black stubs together and also their two gray stubs together. In the bipartite case these joins respect the bipartition. In each of the two unions with \(J\), a three-edge path has simply been replaced by one edge. Connectivity in each is therefore equivalent before and after. For each fixed choice of \(w\), adjoining \(vw\) to any qualifying matching of the remaining vertices inverts the deletion.

Put \(R=p\setminus\{a\}\) (multiset deletion). The resulting recurrence, where commas denote multiset union, is
\[
D_\alpha(p)=
(\alpha-1)(a-1)D_\alpha(R,a-1)
+\sum_{i=1}^{a-2}D_\alpha(R,i,a-1-i)
+\sum_{b\in R}\alpha b\,D_\alpha(R\setminus\{b\},a+b-1).
\qquad\text{(1)}
\]
Omit the first term for \(a=1\), count every occurrence of \(b\), and interpret empty sums as zero.

* In another component of size \(b\) there are \(\alpha b\) possible partners. Each opened cycle becomes a path, possibly a single vertex. Joining like-colored stubs connects the paths to give one part of size \(a+b-1\).
* Around the chosen cycle number the vertices \(0,\ldots,2a-1\) from \(v\). A partner at odd position \(2i+1\) must have \(1\le i\le a-2\). On each intervening arc the two cut edges have the same color, so each path closes separately. The remaining vertex counts are \(2i\) and \(2(a-1-i)\).
* At the \(a-1\) other even positions each arc has cut edges of opposite colors, so splicing joins the two paths to a single part of size \(a-1\). These choices occur only in the unrestricted model.

In particular, rooting at a unit part gives
\[
D_\alpha(1,R)=\alpha(n-1)D_\alpha(R)\qquad(n>1).
\qquad\text{(2)}
\]

### Changing which matching is fixed

Let \(c_j\) count the parts of size \(j\), \(l=\sum c_j\), and \(z(p)=\prod j^{c_j}c_j!\). For fixed \(B\) there are
\[
\frac{n!}{z(p)}\alpha^{n-l}
\]
choices of \(G\) of type \(p\). Partition the \(n\) labeled black edges into blocks of the given sizes, in \(n!/\bigl(\prod_j (j!)^{c_j} c_j!\bigr)\) ways. Within a block of size \(j\) the count is \(L_\alpha(j)\), by the rooted traversal with the black edges playing the role of genes. Multiplying proves the formula.

Now count pairs \((G,J)\) for this fixed \(B\), type \(p\) and both connectivity conditions above. Choosing \(G\) first gives the last display times \(D_\alpha(p)\). Choosing \(J\) first gives \(L_\alpha(n)C_\alpha(p)\), since \((J,B)\) is a single alternating cycle and can be identified with \((I,B)\) by a permutation preserving \(B\) as a matching. Hence
\[
\boxed{C_\alpha(p)=\frac{n D_\alpha(p)}{z(p)\alpha^{l-1}}.}
\qquad\text{(3)}
\]
This also proves that adjoining \(q\) ones to a type \(p\) with no ones of weight \(m>0\) multiplies \(C_\alpha\) by \(\binom{m+q}m\), by (2) and (3). The all-ones case has count one directly. Neither distance changes.

### Why the independent program suffices

[check.py](check.py) performs an exact replay from the order-one base. Inductively, its next layer consists of each previous key prefixed by 1, and every nondecreasing tuple with parts at least 2 of the new weight. The generator in `profiles` either stops on a single part or chooses a first part no larger than half the remaining weight and recurses with that lower bound. These cases are disjoint and exhaustive. For the first group `next_layer` uses (2), multiplying \(z\) by the new multiplicity of 1. For the second group `connected` evaluates (1) at the smallest part, sorting the smaller type for each lookup. Its product for \(z\) includes each part and its occurrence number. All recursive data thus come from the preceding weight. The program uses unbounded Python integers. The two divisions in `verify` apply (3), checking remainders before accumulating the distance histograms. It compares entire lists, including zeros and widths, and separately checks each total against \(L_\alpha(n)\).

For the detailed file, the checker rejects duplicate keys and inconsistent weights. It consumes exactly the key of each partition visited up to 30 and compares both values. No unused key is permitted. Thus acceptance verifies the stated finite theorem by induction and exhaustive summation. The prefix hashes are an additional provenance check. No mathematical inference relies on the hashes.

## First computation from the published generating functions

For clarity, here is also a direct justification of the algorithm in [generate.py](generate.py). This is the one-chromosome specialization of APA Theorems 3.1 and 4.1. For a type at size \(m\ge1\), multiply its count by each weight below and add to the indicated type at size \(m+1\). Sum over the indicated part instances and divide the output by \(m\).

| Instances selected | Replacement | Weight |
|---|---|---|
| one part \(a\), each \(1\le j\le a\) | \(j,a+1-j\) | \(a\) |
| one part \(a\) | \(a+1\) | \((\alpha-1)a^2\) |
| ordered distinct parts \(a,b\), possibly equal sizes | \(a+b+1\) | \(\alpha ab\) |

To see this, root the fixed order at the gene that remains distinguished throughout. Insert one new gene into a black adjacency, and into a gray adjacency, respecting co-orientation if required. Label the result in the new fixed order. This construction counts each resulting genome \(m\) times, once for each choice of which nonroot gene was new. Indeed deleting that gene, splicing both adjacencies and relabeling in order recovers the data, including the gray insertion direction by the rooted traversal. There are \(\alpha\) possible directions at each gray adjacency.

When the chosen edges lie in different cycles, their opened paths join into a single longer cycle for either available direction. For two edges in a common alternating cycle, fix the black edge (\(a\) choices), then vary the gray edge (\(a\) choices). Cutting both leaves two paths, each with an even number of edges. Along the alternating cycle these edge counts are \(2(j-1),2(a-j)\), with \(j\) taking every value from 1 to \(a\) once for that black edge. One assignment of the two gray stubs to the two new extremities closes the paths separately with two more edges on each. This is the bipartite choice when the input is bipartite, since each path has ends of like color and the new vertex joining those ends has the opposite color, determined by the black insertion. The other assignment joins them into one cycle. Paths of zero edges are allowed. This proves all weights.

The binomial shortcut can also be obtained without the matching recurrence. Choose exactly the \(q\) shared adjacencies in the fixed genome, with \(q<n\). Along the fixed circle the selected junctions concatenate genes into \(n-q\) nonempty paths. Since the same junctions occur in the other genome, replace each path by a single gene with the same two outer ends, orienting it by the fixed circle. This preserves connectivity and co-orientation where required, and it removes exactly the selected unit cycles. The remaining breakpoint graph has no unit cycles. Conversely each such reduced genome expands uniquely by reinstating the chosen paths, even for paths traversed in reverse. The choice of the junctions supplies the binomial factor. Sharing all junctions forces equality.

The generator uses powers of 128 as multiplicity digits (each multiplicity is at most 64). It stores only outputs without ones. For such an output the input can have at most two ones. Inputs with one use the second or third rule, those with two must use the third rule on both. Their counts are supplied by the binomial identity after (3), starting with the all-ones convention. For inputs with no ones the program groups symmetric splits and groups ordered pairs according to size, with \(c(c-1)\) for two instances from \(c\) equal parts. Restoring the ones by the same binomial identity gives all rows, including the all-ones contribution at distance zero.

## Further checks

[direct.py](direct.py) enumerates all rooted words for small sizes, makes the gray adjacency from adjacent exits and entries, and walks gray-black cycles on numbered extremities. The traversal argument at the start of the proof makes this a check directly from the definitions. [lean/faithfulness.md](lean/faithfulness.md) describes the separate kernel computation and its scope.
