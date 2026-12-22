# Direct proof at the one-source point

Here is a direct proof of the signed cycle formula without spin variables or polynomial continuation. The formula is a rooted form of the known identity between spanning forests and O(−2) loops and dimers ([Bondesan, Caracciolo and Sportiello](https://arxiv.org/abs/1608.02916), eqs. (16)–(21)), so this is only a short separate derivation. We give the short finite inequality argument as well. See [proof.md](proof.md) §1 for the elementary Tutte, duality and limit facts.

In a $`w`$ by $`m`$ vertex grid the bounded faces form a $`(w-1)`$ by $`(m-1)`$ nearest-neighbor array. For a set $`S`$ of these faces let $`H`$ be the induced graph of their centers. Attach a root $`o`$ to each $`i\in S`$ by $`a_i=4-\deg_H(i)`$ parallel edges to obtain $`D`$. Write $`N_S=T_D(0,1)`$. For rectangular $`S`$ this is the one-source number of the corresponding primal grid by duality. For $`S=\varnothing`$ use one, also the answer for a primal path.

For every $`S`$, $`D`$ is connected and bridgeless. Every nonempty subset of $`S`$ has at least four edges to its complement including $`o`$, by taking an extreme vertex in each coordinate direction and counting the edge outward in that direction (missing neighbors give distinct root edges). Thus $`N_S>0`$ by contracting non-loops in deletion-contraction, since contractions preserve absence of bridges and final loops contribute one.

### The cancellation

The subset definition gives $`T_D(0,1)`$ as the sum over spanning forests of $`D`$ of $`(-1)^{\#\text{components}-1}`$. After fixing the forest $`F`$ on $`H`$, each component $`C`$ can attach to $`o`$ by exactly one edge, in $`\sum_{i\in C}a_i`$ ways, or stay separate and contribute a minus sign. Hence
```math
 N_S=\sum_{F\text{ forest on }H}\ \prod_{C\text{ component of }F}
 \left(\sum_{i\in C}a_i-1\right).
```
Here and below the forest includes all vertices, even isolated ones. For a tree component $`C`$, write the factor as
```math
 3|C|-\sum_{i\in C}\big(\deg_H(i)-\deg_F(i)\big)-|E_F(C)|.
```
This follows from $`\sum_{i\in C}\deg_F(i)=2(|C|-1)`$.

Expand each factor by choosing one of three types of marks.

* A vertex in the tree with weight $`3`$. Direct the tree toward it and leave that vertex without an outgoing arrow.
* An incidence $`(i,e)`$ with $`e`$ outside the forest and $`i`$ in this tree, with weight $`-1`$. Direct the tree toward $`i`$ and send one more arrow from $`i`$ along $`e`$, even if the other endpoint belongs to this tree.
* A tree edge with weight $`-1`$. Direct the two halves toward its endpoints and put an arrow each way on the edge.

Group the terms by the resulting arrows on $`H`$. Each vertex has zero or one outgoing arrow. Following arrows ends at a sink or a directed cycle. For a fixed such system recover all terms as follows.

* A vertex with no outgoing arrow is marked with weight $`3`$.
* A pair of opposite arrows along one edge is either the marked tree edge, with weight $`-1`$, or two marked incidences of a missing edge, with product $`+1`$.
* On each longer directed cycle, cut a nonempty set of its arrows. For an arrow off all cycles, cut or keep it freely. Each cut means a marked incidence of weight $`-1`$. Each kept arrow here gives an ordinary tree edge.

These choices are independent apart from the stated cycle condition. Indeed, following the retained arrows terminates at a sink, a cut tail or a retained marked pair. The two endpoints of every retained edge have the same terminal object, so each remaining connected component has exactly one such object. It is a tree since all vertices except the terminal vertex send one arrow toward it, or in the paired case the edge of the pair counts only once. A cut uses a nonforest edge since opposite arrows were handled together. This proves the reconstruction in both directions.

Every arrow off the cycles cancels by its two choices. Each opposite pair also cancels. For each longer directed cycle the sum over nonempty cuts is $`-1`$ by the binomial theorem. There are two directions for each undirected cycle. We have proved
```math
 Z(S):=N_S/3^{|S|}=
 \sum_{\mathcal C}\ \prod_{C\in\mathcal C}(-2/3^{|C|}),
```
where $`\mathcal C`$ runs over vertex-disjoint simple cycles in $`H`$, including the empty collection.

### Comparing the two boundary rows

Put $`p_C=2/3^{|C|}`$. For $`i\notin S`$, let $`r_i(S)=Z(S\cup\{i\})/Z(S)>0`$. Partitioning by the cycle covering $`i`$ gives
```math
 r_i(S)=1-\sum_{i\in C\subseteq S\cup\{i\}}p_C\frac{Z(S\setminus C)}{Z(S)}\le1 .
```
For $`S\subseteq T`$ with $`i\notin T`$, each term already present in $`S`$ can only increase in the sum for $`T`$. Prove this together with $`r_i(S)\ge r_i(T)`$ by induction on $`|T|`$, starting with empty $`T`$. Indeed, order the other vertices of a common cycle as $`j_1,\ldots,j_t`$. The quotient in the sum is the product of $`1/r_{j_p}(S\setminus\{j_1,\ldots,j_p\})`$, each nondecreasing by induction when $`S`$ is replaced by $`T`$. Every new summand is at least $`p_C`$ since every such quotient is at least one. Consequently
```math
 \log r_i(S)-\log r_i(T)\ge r_i(S)-r_i(T)
 \ge\sum_{\substack{i\in C\subseteq T\cup\{i\}\\ C\not\subseteq S\cup\{i\}}} p_C ,
```
the first step using $`0<r_i(T)\le r_i(S)\le1`$.

For two sets $`I,J`$, add the vertices of $`I\setminus J`$ in the same order to $`I\cap J`$ and to $`J`$. The log differences telescope. Each cycle in the union meeting both exclusive sides is charged when its last vertex of $`I\setminus J`$ is added. Replacing $`Z`$ by $`N`$ cancels the powers of three. Thus
```math
 \log\frac{N_I N_J}{N_{I\cap J}N_{I\cup J}}
 \ge\sum_{C\text{ meeting both exclusive sides in the union}}p_C .
```
Take $`I`$ and $`J`$ to omit respectively the first and the last row of the $`w`$ by $`(m-1)`$ face array. For $`w\ge2,m\ge3`$ every two adjacent columns have a perimeter cycle through all $`2w`$ of their vertices. Keeping these $`m-2`$ distinct cycles gives the lower bound $`(m-2)2/9^w`$. They may overlap because the inequality charges individual cycles. Dividing by $`m`$ and passing to the limit proves strict log-concavity for every width. For $`m=1,2`$ there are no cycles in the face graph and the finite inequality is an equality.
