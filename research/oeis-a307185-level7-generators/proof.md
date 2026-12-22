# Counting level-7 generators

**Theorem.** Up to directed multigraph isomorphism there are **415,513,391** level-7 generators in the sense of Gambette, Berry and Paul. With $s$ hybrids of outdegree zero the counts are as follows.

| $s$ | Classes |
|---:|---:|
|1|2,150,116|
|2|21,401,437|
|3|76,990,501|
|4|133,023,773|
|5|119,184,366|
|6|53,339,080|
|7|9,424,118|

[Definition 2.1, p. 2](https://hal.science/lirmm-00371485/document) says “A level-k generator (see Fig. 2) is a biconnected strict level-k network.” We evaluate the seventh term of [OEIS A307185](https://oeis.org/A307185). Both computations start from the definition. Neither assumes that the published expansion rules generate the whole set.

Sections 1–3 give a direct count, implemented in [check.py](check.py). Sections 4–7 give a second derivation, implemented in [inventory.py](inventory.py). Section 8 gives the integer specialization checked in [Lean](lean/Count.lean). The two algorithms share the combinatorial interpretation of the vertices. The direct algorithm enforces biconnectivity locally and sums over dependency graphs. The series algorithm never lists dependency graphs and eliminates bridges by inversion.

## 1. The objects

Take $k\ge 1$. The network is a finite DAG. Its root has (indegree, outdegree) $(0,2)$ and is the unique source. Other types allowed by §2.1 are splits $(1,2)$, hybrids $(2,0)$ or $(2,1)$, and distinctly labelled ordinary leaves $(1,0)$. Arcs can be multiple. The unique source reaches every vertex, by tracing incoming arcs backwards. Connectivity tests forget orientation and retain multiplicities.

A biconnected network is itself one blob, so strict level $k$ means exactly $k$ hybrids. A leaf's neighbor would disconnect it from the rest upon deletion. The two-vertex possibility with a hybrid has both root arcs ending at that hybrid. Hence there are no ordinary leaves. There is no order on either pair of arcs at a vertex. Isomorphisms are vertex bijections preserving every directed arc multiplicity. In particular they preserve the root and all types. If there are $s$ hybrid sinks, where $1\le s\le k$ by acyclicity, degree balance gives $k+s-2$ splits and $2k+s-1$ vertices.

Here biconnectivity is equivalent to having no undirected bridge. A bridge forces a cut vertex since both ends have degree at least two and there are no loops. Conversely, if deleting a vertex leaves multiple components, at least one has just one incident edge to the deleted vertex, by the degree bound three. That edge is a bridge. This also handles the double arc at level one.

Temporarily label the hybrids $1,\ldots,k$ and call the root 0. All objects with these labels are still taken up to label-preserving isomorphism. The symmetric group on the hybrid labels acts by renaming. Its orbits are exactly the desired unlabelled classes. For any invariant statistic, the sum of numbers fixed by group elements, divided by group order, gives the orbit count at that statistic. Indeed each orbit contributes its size times a stabilizer size, hence the group order. We use this argument for other finite groups below too.

## 2. Direct enumeration

### A tree at each source of arcs

Cut each arc entering a hybrid $j$ at its head, leaving a terminal token of color $j$ in its place. Splits have unique inputs, so what remains is a family of unordered full binary trees. At 0 the tree has a branching root. A hybrid $i$ has either no output or one edge, the **stem**, to such a tree, possibly just a token. Call the tree $T_i$, allowing the empty case at hybrids. In this section a tree leaf is a token. Each color appears exactly twice across the family. Tokens of one color are indistinguishable.

Record an edge $i\to j$ for each occurrence of $j$ in $T_i$. This is a dependency multigraph $D$ on $0,\ldots,k$. It is acyclic, since its edges represent directed paths. Conversely, choose for every $j>0$ an unordered pair of parents, with repetition allowed, giving an acyclic $D$. Each vertex is reached from 0. The first hybrid in a topological order has both inputs from 0, so $T_0$ has at least two tokens. Fill the trees with the prescribed multisets and identify their tokens with the respective hybrids, retaining multiplicities. Any directed cycle would pass through hybrids and give a cycle in $D$. The degrees are correct. Cutting recovers the family. A label-preserving isomorphism restricts to unordered tree isomorphisms after cutting, and such isomorphisms glue back. Thus there is a bijection before the bridge test.

### Deciding bridges within one tree

Fix $i$ and delete $i$ from the undirected $D$. Group its outgoing tokens by the component in which their color now lies. Exclude from selection the component containing 0 if $i\ne 0$. Call a nonempty multiset **forbidden** if it is the entire collection of outgoing tokens of a union of selectable components. All copies in $T_i$ of any selected color have to be taken.

For an edge of the tree at $i$, including a stem when present, take the token multiset below it. **The original edge is a bridge exactly when this multiset is forbidden.** To see this, remove the edge and contract connected sets as follows. Each other hybrid together with its own output splits contracts to one vertex, and likewise for the root with its own splits if $i\ne0$. Split the $i$ part along the removed edge into the side containing $i$ and the detached tree of splits. Contract that detached tree to a vertex $b$. If the removed edge ended directly at a token, one may first subdivide that edge with $b$ and remove its upper segment, which has the same bridge status. This also covers a stem ending at a token.

The remaining picture is $D-i$ with two vertices added. The $i$ side receives all former incoming edges and keeps all unselected tokens. The $b$ side has precisely the selected tokens. Each component of $D-i$ touches at least one of the two sides. Connectivity fails exactly if none touches both. All parents of $i\ne0$ are in the component of 0, since a path from 0 to a parent avoids $i$ by acyclicity. Every other component is incident to $i$ in $D$ only through edges leaving $i$. For $i=0$ there are no inputs. This proves the criterion, including its converse. The full multiset at the branching root itself has no edge above it and is exempt. Every original arc is examined in this way.

With a single outgoing token at a hybrid, the stem is safe. If $i\to j$ is that occurrence in $D$, the other parent of $j$ is different and reachable without $i$. Otherwise, reaching that parent via $i$ would pass through $j$, creating a cycle. This justifies the shortcut in `local`.

### Counting the permitted trees fixed by a permutation

Let $p$ permute the colors preserving the full multiset and the forbidden family. Within a tree, write $F(m,p)$ for the count on a $p$-invariant nonempty submultiset $m$ satisfying the edge tests, fixed under color renaming. Test $m$ itself for being forbidden, returning zero if forbidden, except at the exempt top. A surviving singleton has count one. Otherwise sum over all **ordered** decompositions $m=L+R$ into nonempty multisets, once per pair of multiplicity vectors. Then

```math
2 F(m,p) =
\sum_{L+R=m}
\left( [pL=L] F(L,p) F(R,p)
+[pL=R] F(L,p^2) \right).
```

Here and below an inapplicable term is ignored. A fixed unordered pair of children either has its children individually preserved or exchanged. In the exchange term the second child is forced from the first and consistency requires invariance under $p^2$. More precisely, count ordered children together with a choice of preserving or exchanging the two positions after applying $p$. A fixed unordered pair of distinct trees has two orders and one valid choice per order. Equal children have one order and two valid choices. This explains both the factor two and why the two tests in `trees` can both contribute. Testing the inverse permutation on multiplicity vectors has the same effect since $L,R$ are complementary in invariant $m$.

If a hybrid permutation $\pi$ fixes $D$, take each cycle of sources, including the singleton 0. For a representative $i$ of a cycle of length $d$, count just its tree under $p=\pi^d$ restricted to the colors there. The other trees on that cycle are forced by transport. Deleting vertices and forming components commute with renaming, so the required invariance of all tests holds. Empty outputs contribute one. Multiply these independent counts over source cycles. Denote the product by $W(D,\pi)$.

For reuse of equal subproblems, `local` renumbers the colors of a single tree in a list called `order`. Each cycle is written consecutively, so this is a permutation of the color indices. The multiplicities and component groups are relabelled with it, and the action is conjugated by the same relabelling. This maps admissible fixed trees bijectively to admissible fixed trees. The cache uses the entire resulting tuple, with no assumption that all equivalent inputs obtain identical keys.

## 3. Exhausting the dependency graphs and certifying the sum

Give each vertex its longest directed path length from 0. The nonempty positive layers have sizes forming a composition of $k$. In a fixed consecutive labelling by these layers, choose each hybrid's two parents in earlier layers with at least one in the immediately preceding layer. This is necessary and sufficient by the longest-path recursion. Sorting each pair removes just the order of its two members. In `layers` and `level`, `previous` is the first index of the immediately preceding layer, initially 0. These loops cover precisely all such $D$ once for each fixed assignment of labels to layers.

Let $H$ be the product of symmetric groups of these layers. Every automorphism belongs to $H$. For a cycle type $\lambda$ of the hybrids, accumulate over all compositions and their consecutive labellings

```math
S_{\lambda,s} =
\sum_D \frac{k!}{|H|}
\sum_{\substack{\pi\in H,\ \pi D=D\\
\mathrm{type}(\pi)=\lambda}}
[\#\{i>0:T_i=\emptyset\}=s]\,W(D,\pi).
```

There are $k!/|H|$ assignments of label sets to layers. Transport to any such assignment preserves the sum for each type by conjugation. Thus $S_{\lambda,s}$ counts all fixed labelled families summed over permutations of that type. The number of empty outputs is known from $D$ alone.

For a list of cycle lengths $\lambda$ in nondecreasing order, write $m_i(\lambda)$ for its multiplicity of $i$, $|\lambda|$ for its sum, $\ell(\lambda)$ for its length, and

```math
z_\lambda=\prod_i i^{m_i(\lambda)}m_i(\lambda)! .
```

There are $k!/z_\lambda$ permutations of type $\lambda$, by writing down ordered cycles and dividing out rotations and reorderings of equal length cycles. All have the same fixed count. The checker actually enumerates the permutation group to obtain the class sizes. Its `fixed` entries are
$S_{\lambda,s}/(k!/z_\lambda)$, its `sinks` entries are $\sum_\lambda S_{\lambda,s}/k!$, and `total` sums the latter. These are exact divisions, checked for zero remainder. The singleton cycle of 0 is never included in $\lambda$.

This gives a standalone finite algorithm with no generated parent sets, order-dependent pruning or graph hashes. [check.py](check.py) recomputes every field of [the certificate](certificates/counts.json) for $k=1,\ldots,7$. Sections 1–3 prove coverage, the bridge test and all multiplicities. The last row gives the theorem by addition. See [RESULT.md](RESULT.md) for the verification commands.

## 4. A second count using arbitrary networks

Now allow bridges and ordinary leaves. Include also the one-vertex tree consisting of an ordinary leaf. The two sorts of labels are hybrids and ordinary leaves, each distinctly labelled within its sort. Again take label-preserving isomorphism classes. Count true hybrid sinks with weight $u$ each. There are finitely many classes at fixed label counts, by the same degree balance as in §1 with one extra split per ordinary leaf (apart from the singleton convention).

For hybrid and leaf permutations of types $a,b$, let $N_{a,b}(u)$ count fixed classes by weight. Write $P^a=\prod_{i\in a}P_i$ and similarly $X^b$, with repeated factors. Put

```math
N(P,X,u)=\sum_{a,b} N_{a,b}(u)\frac{P^a X^b}{z_a z_b},
\qquad N_a(X,u)=\sum_b N_{a,b}(u)\frac{X^b}{z_b}.
```

Let $G(P,u)$ be the analogous inventory of generators of positive level, with only hybrid labels. In particular $z_a[P^a u^s]G$ is the fixed count of §3. All series are formal with cycle variables of weight their index. A shift $F^{[i]}$ replaces each cycle variable of index $j$ by that of index $ij$ and $u$ by $u^i$.

We detail two counting principles to fix normalization and the treatment of symmetries.

1. Suppose a finite group $K$ forgets some auxiliary labelling by passage to orbits. A renaming $p$ that takes $K$ to itself by conjugation acts on the orbits. The fixed-orbit count is the average over $g\in K$ of the fixed counts of $gp$ **before** forgetting the labelling. Indeed a stable orbit contributes for each member $v$ exactly $|K|/|\mathrm{Orb}(v)|$ choices of $g$ carrying $pv$ to $v$. An unstable orbit contributes none. This works with invariant weights and with a nonfaithful action.
2. Inventory multiplication allocates disjoint sets of labels to distinguished factors. A fixed allocation must allocate whole cycles. For example the factor $z_b/(z_c z_{b-c})$ for taking submultiset $c$ from $b$ is exactly $\prod_i\binom{m_i(b)}{m_i(c)}$. An $i$-cycle of positions, with identical rules at each position, filled by transported structures of inventory $F$, contributes $F^{[i]}$. Indeed a label cycle used there has to have length $ij$. There are $i$ choices of phase for it, specifying which residue class goes to a given representative position. After one turn the labels at that position form a $j$-cycle under the $`i`$th power. A fixed structure there determines the entire cycle of structures. Replacing $j$ by $ij$ in the normalization contributes a factor $i$ in $z$ for every cycle, precisely cancelling the phases. The weights repeat $i$ times. This applies to both label sorts, including empty allocations where allowed.

In particular, if outer structures have additional distinctly labelled sockets, and in each socket one puts a nonempty inner structure, the composite inventory is obtained by substituting the shifted inner inventory for each socket variable. For a proof, temporarily number the sockets. A composite is an orbit of the outer object with its matching tuple of fillings under simultaneous socket renaming. Average as in principle 1 over socket permutations, using principle 2 on each cycle and allocating disjoint labels to outer and inner objects. The factor for socket cycle type $b$ becomes $1/z_b$. This proves the substitution rule even in the presence of automorphisms of the outer object.

## 5. Computing the arbitrary-network inventory

With no hybrids we have the inventory $T(X)$ of nonempty unordered full binary trees. Taking the singleton or an unordered pair at the root gives

```math
T=X_1+\tfrac12\big(T^2+T^{[2]}\big).
```

The two pair terms average over the identity and swap of two positions by the principles above. Thus $N_\varnothing=T$.

Cut inputs as in §2, now retaining ordinary leaves in the trees. Call a hybrid **terminal** if it has no hybrid below it. It can be a true sink or have a nonempty output tree with ordinary leaves only. If the network contains hybrids, its last hybrid in any topological order is terminal. In particular when $a\ne\varnothing$, terminal hybrids form a nonempty invariant union of cycles in a fixed network.

For a length $i$ define the linear operator

```math
D_i=\tfrac12\left(i^2\frac{\partial^2}{\partial X_i^2}
+2i\frac{\partial}{\partial X_{2i}}\right).
```

Then for nonempty $a$,

```math
N_a=\sum_{\varnothing\ne S\subseteq \mathrm{cycles}(a)}
(-1)^{\#S-1}
\left(\prod_{i\in S}(u^i+T^{[i]})\right)
\left(\prod_{i\in S}D_i\right)N_{a\setminus S}.
\qquad\text{(1)}
```

The cycles in the subset are individually selectable, even for equal lengths, and the products use their lengths. All derivatives act only on the last network series.

To prove (1), mark a nonempty subset of terminal cycles. Given $q>0$ terminal cycles, summing the indicated signs over the choices gives $1-(1-1)^q=1$. Remove each chosen hybrid and save its output separately. Its two incoming arcs now lead to two new ordinary leaves, a pair reserved for that hybrid. The remainder is an arbitrary network on the remaining hybrid labels and its ordinary leaves including those pairs. Conversely glue each pair into the corresponding hybrid, supplying the chosen output. This creates no directed cycle since its output contains no hybrid. The old hybrids retain their outdegrees. The saved output trees are disjoint since they contain no further merges. This gives inverse operations up to swapping the two markers of each pair. The allowed outputs yield exactly the first product in (1).

To see the second product, temporarily distinguish the markers in each pair. Around an $i$-cycle of removed hybrids, lifting the permutation to markers gives two $i$-cycles if the number of swaps is even, one $2i$-cycle if odd. Each case has half the lifts, independently per hybrid cycle. Principle 1 therefore requires averaging the two possibilities, even for parallel arcs. Adding a prescribed extra leaf cycle of length $j$ to a fixed-count query on the remainder is $j\partial/\partial X_j$ on its normalized series. This follows by comparing $`z_{b\cup\{j\}}`$ with $z_b$ and differentiating. Applying this rule once or twice gives $D_i$. The sign in (1) depends on the number of selected cycles.

## 6. Removing every bridge by inversion

The following identity picks out the completely bridgeless networks.

```math
\boxed{\quad N(P,X,u)\big|_{X_i=-G^{[i]}(P,u)}=0 .\quad}\qquad\text{(2)}
```

There is one minus sign per leaf cycle, regardless of length.

Here is a proof using a unique decomposition. In a nonsingleton network delete the undirected bridges and retain the component of the root. An edge is a nonbridge precisely when it lies on an undirected cycle, including a double edge. Its entire cycle is retained within its component. The graph of components joined by bridges is a tree since any cycle there would contradict the bridge property. Every bridge is directed away from the root component by reachability. The head of a bridge has indegree one. Otherwise a path from the root through another parent would avoid the bridge by acyclicity. Each branch immediately below the root component is thus an arbitrary network, rooted at a split with its input removed, or a singleton leaf.

Keep each outgoing bridge of the root component as an edge ending at a new socket. Let $R(P,Y,u)$ inventory the resulting outer structures with socket variables $Y$ and weight $u$ per hybrid with no output, treating an edge to a socket as an output. There are no ordinary leaves within the root component. The root can be isolated in it, in which case it has two socket edges. Replacing sockets by arbitrary networks is inverse to the cut, since every attachment edge is a bridge and no internal edge of the root component becomes a bridge. Sockets in this argument are numbered only for the inventory. In particular

```math
N=X_1+R(P,(N^{[i]})_{i\ge1},u),\qquad R(P,0,u)=G(P,u).
```

For the second equality use §1 and the fact that a nonsingleton tree has bridges. When there are no hybrids the only possible outer structure is the root with two sockets. Every other outer structure contains a hybrid.

Substitute $X_i=-G^{[i]}$ and write $B$ for the resulting $N$. The substitution commutes with shifts, since a shift only reindexes the cycle variables and replaces $u$ by its power. The equations give

```math
B=R(P,(B^{[i]})_{i\ge1},u)-R(P,0,u).
```

There is no constant term in $B$. If $B$ had least positive hybrid weight $d$, each term on the right would have weight at least $d+1$ from a hybrid and a socket, or at least $2d$ from two sockets. This is impossible, proving (2). All substitutions are locally finite by the positive weight of a substituted series and the degree bounds on the structures.

## 7. Recovering the coefficients

Equation (2) is triangular. The term $X_1$ contributes $-G$. In every other monomial of $N$ involving leaves, either a hybrid is already present or the total leaf weight is at least two. Hence at hybrid weight $h$, these terms can use only coefficients of $G$ of smaller weight. Starting with zero, substitute the known part of $G$ into $N$ as in (2) and add the residual of weight $h$ to $G$. This determines the whole series uniquely, including the sink variable.

For terms through weight $K$, the queries for $N_a$ in this substitution need leaf weight at most $K-|a|$. In (1) the marked inputs increase the required leaf weight by at most twice the removed hybrid weight. Thus the larger bound $2(K-|a|)$ is closed under the computation. Computing $T$ through weight $2K$ needs only $2K$ iterations of its equation from zero, since a binary tree of at most $2K$ leaves has at most $2K$ vertices on a root-to-leaf path.

[inventory.py](inventory.py) uses exact rational coefficients. `trees` computes $T$, `mark_inputs` implements $D_i$, `networks` implements (1), and `substitute` and `solve` implement (2) degree by degree, checking a zero final residual. Finally `certificate` multiplies by $z_a$ for fixed counts and sums the normalized coefficients for orbit counts, by §1. At $K=7$ this gives exactly the file separately checked in §3. In particular, agreement checks the individual fixed counts before averaging.

## 8. Integer formulation for the Lean check

Here we prove a specialization sufficient for the unrefined total. Set $u=1$ and $P_i=z^i$. Write $g(z)=G((z^i)_i,1)$. For leaf cycle type $x$ define

```math
A(n,x)=\sum_{|a|=n}\frac{n!}{z_a}N_{a,x}(1).
```

It is the sum over all permutations of $n$ hybrid labels of the numbers fixed with a given leaf permutation. Consequently the coefficient of $z^n X^x$ in the specialized $N$ is $A(n,x)/(n!z_x)$.

**Dyadic restriction.** Any automorphism of one of these graphs has order a power of two as a permutation of vertices. It fixes the root. If its $`2^d`$th power fixes all vertices at directed distance at most $d$, this power acts on the at most two children of each such vertex. Squaring fixes these children too. Reachability and induction prove the assertion. A fixed labelled isomorphism class under a permutation of labels provides an automorphism on the underlying graph inducing that permutation or its inverse. Thus any nonzero fixed count uses only powers of two as cycle lengths, for both sorts of labels. With

```math
2n+|x|\le 14,
```

which suffices by §7, a leaf type is represented by its four multiplicities at $1,2,4,8$. Hybrid cycle types have no 8. Use multiset notation $y\le x$, and write $\binom{x}{y}=z_x/(z_y z_{x-y})$. Write $[d]x$ for multiplying each part by $d$, and $x/d$ for dividing all parts when possible. Use $y+y$ for doubling multiplicities.

**Tree row.** Put $t(x)=A(0,x)$, with $t(\varnothing)=0$. From the equation for $T$, for $x\ne\varnothing$,

```math
2t(x)=2[|x|=1]+
\sum_{\varnothing\ne y\lneq x}\binom{x}{y}t(y)t(x-y)
+[2\text{ divides all parts of }x]\,2^{\ell(x)}t(x/2).
```

Here $\lneq$ denotes proper submultiset. The shift factor is $z_x/z_{x/2}$.

**Network rows.** Let $s$ be a type of selected terminal cycles, $|s|\le n$. For one such cycle of length $i$, with leaf cycles $y$ assigned to its output, use

```math
E_i(y)=
\begin{cases}
1 & y=\varnothing,\\
i^{\ell(y)}t(y/i)& y\ne\varnothing,\ i\text{ divides every part},\\
0 & \text{otherwise}.
\end{cases}
```

This is the phase rule of §4. Set $E(\varnothing,x)=[x=\varnothing]$. Taking one occurrence $i$ out of nonempty $s$, define

```math
E(s,x)=\sum_{y\le x}\binom{x}{y} E_i(y) E(s-\{i\},x-y).
```

This allocates cycles among distinguished outputs. Define

```math
M(r,s,b)=\sum_{v\le s}\binom{s}{v}
A\big(r,b+v+v+[2]\bigl(s-v\bigr)\big).
```

Here $v$ selects marker lifts giving two cycles each, with the remaining lifts giving double-length cycles. The denominator $2^{\ell(s)}$ is accounted for in the next formula.

For $n>0$, put $r=n-|s|$ and

```math
C(n,x,s)=\frac{n!}{r!\,z_s}\, 2^{n-\ell(s)}
\sum_{y\le x}\binom{x}{y} E(s,y)\, M(r,s,x-y).
```

The number of ways to choose the marked labels and the permutation on them is $\binom n{|s|}|s|!/z_s$. The remaining hybrid permutations are already summed in $A(r,\cdot)$. Including the empty selection and multiplying the signed identity (1) by $2^n$ therefore gives

```math
2^n A(n,x)+
\sum_{\substack{0<|s|\le n\\\ell(s)\ {\rm even}}} C(n,x,s)
=
\sum_{\substack{|s|\le n\\\ell(s)\ {\rm odd}}} C(n,x,s).
\qquad\text{(3)}
```

Indeed the empty selection has contribution $2^n A(n,x)$. Omitted nondyadic hybrid permutations make no contribution, since every marked fixed object would still be fixed upon forgetting the marking.

Every table reference in (3) besides the leading unknown has strictly smaller $n$ and satisfies the same domain bound. In $M$ the new leaf weight is $|b|+2|s|$. For the tree row the nontrivial references have strictly smaller leaf weight. Consequently restricting references to the domain and to ranks strictly below $15n+|x|$ leaves these equations unchanged. Their solution on the domain is unique by induction. This is the finite system used in the Lean proof, which also proves uniqueness there.

**Final extraction.** Let $p$ contain only the already computed positive degrees of $g$ below $k$. Equation (2) and §7 give

```math
k![z^k]g =
\sum_{h=0}^k \sum_{|x|\le k-h}(-1)^{\ell(x)}
\frac{k!}{h!\,z_x} A(h,x)
[z^{k-h}]\prod_{i\in x}p(z^i).
\qquad\text{(4)}
```

An empty product contributes one at degree zero only. The multiplier is integral since $z_x$ divides $|x|!$ and $h+|x|\le k$. The right side is nonnegative and divisible by $k!$ by the derivation from the orbit count. Thus natural-number subtraction of the odd sum from the even sum and natural-number division in Lean are exact here. All table references in (4) lie within the domain and have rank less than 120.

The [Lean theorem](lean/Count.lean) checks existence of a table satisfying the finite equations and proves that **every** such table gives the list

```math
(1,\ 4,\ 65,\ 1993,\ 91454,\ 5539121,\ 415513391).
```

The [mapping](lean/faithfulness.md) specifies the formal boundary. Equations (1)–(4) and the graph argument above supply the paper proof of why this computation counts generators. No assumption of asymmetry, simplicity of the graph, or correctness of any prior numerical term is needed.
