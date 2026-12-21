## 3. Eriksson’s quadratic Gröbner basis conjecture for phylogenetic trees

**Target.** For every finite full rooted binary tree $T$ with at least one internal vertex, direct edges away from the root and observe a binary label at every vertex. For a labeling $u$, let $a_{ij}(u)$ count edges with labels $i\to j$. Does the kernel of $p_u\mapsto\prod_{ij}t_{ij}^{a_{ij}(u)}$ admit a Gröbner basis of degree at most two over every field? Identify equal columns first to state the purely quadratic version. The four parameters are shared across edges, with no extra root variable.

**Source.** [Nicholas Eriksson, §2, Conjecture 2](https://arxiv.org/pdf/math/0401175#page=2), “There exists a quadratic Gröbner basis for the toric ideal of a binary tree.” I checked equation (1) against the [original model](https://arxiv.org/pdf/math/0401175#page=1), resolving the referee's question about a root parameter.

**Foothold.** [eriksson-nine-vertex, “A finite test for all normal products”](../../grinds/eriksson-nine-vertex/proof.md) turns a chosen weight order into an all-degree test. In each maximal clique of normal pairs, independent free columns have zero adjusted price. The remaining letters occur at most once and have a finite price budget. A lattice test excludes all competitors. The [three certificates](../../grinds/eriksson-nine-vertex/certificates/) use 413 such cliques.

**Obstacle.** Even the [nine-vertex comb](../../grinds/eriksson-nine-vertex/certificates/comb.json) has a hole. In its zero-based column order, $b=(4,0,0,4)=4a_{12}-2a_6-a_0$ lies in the column lattice, and $2b=a_0+a_{65}$. It cannot be a column. With both off-diagonal counts zero, connectedness forces a constant labeling. All columns sum to eight, so it cannot be a sum of several either. Thus a strategy demanding a normal semigroup already fails. The price test allows precisely this kind of missing point. On a comb, recurse on the two root-label classes of column sets, adding a leaf and a new root. Look for a fixed list of clique types with parameter-dependent prices. At a general fork, different child decompositions can produce the same parent column, so the normal choices must be compatible after projection.

**Success rule and fallback.** Give a uniform construction with a proof of unique normal products in every fiber, or a tree with a checkable exclusion of **all** quadratic term orders. A disconnected fiber under quadratic moves after column identification would even disprove generation. For **partial credit**, settle Conjecture 2 for every comb, where the internal vertices form one descending path. A finite run of favorable term orders is insufficient.

**Prior work.** [Eriksson, Table 1 and discussion](https://arxiv.org/pdf/math/0401175#page=2) distinguishes generator degrees from Gröbner degrees. Conjecture 1 alone would leave this problem open. Searches for the homogeneous, fully observed model found no general proof. [Left to Solve search](https://lefttosolve.com/api/problems?q=phylogenetic) and [legacy arXiv ID probe](https://lefttosolve.com/api/desk/board?problem=arxiv-math-0401175). The slash form of the old identifier returned HTTP 400.

<a id="prophet"></a>

