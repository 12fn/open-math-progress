# What the Lean theorem says

The reference is Ichishima and Oshima, [pp. 60–61 and 68](https://media.neliti.com/media/publications/92563-EN-on-the-super-edge-magic-deficiency-and-a.pdf#page=2).
All identifiers below are in namespace `Q4` in [Q4.lean](Q4.lean).

## The graph

On p. 68 the recursive product seems to repeat the subscript $n$ on
the right. We use the standard cube meant by the description there,
starting with $K_2$ and taking the Cartesian product with $K_2$ three
more times. The literal recurrence would double the stated order on the
right-hand side. By the Cartesian adjacency rule on that page, each new factor
adds a bit, and edges either preserve that bit along an old edge or
change only that bit.

* `Point` is a four-tuple of Booleans, least significant bit first.
  `Vertex d` adds a disjoint summand `Fin d`. These extra vertices are
  isolated since both endpoints in `Super` use `Sum.inl`.
* `Edge` stores the changing bit's position and the three fixed bits.
  `tip e false` and `tip e true` insert the two possible bits there.
  `toggle` changes one specified coordinate of a point.
  `along` proves every edge makes such a change and `complete` proves
  every such change occurs. `ends_ne` excludes loops and `simple` excludes
  repetitions in either orientation. Thus the edge type indexes the
  undirected edges once each. `sizes` proves the counts $16+d$ and 32.

## The labeling and minimum

* `Numbers f lo n` gives both bounds on every value, injectivity, and a
  preimage for every value $lo+j$ with $`0\le j<n`$.
* `Super d` existentially quantifies the two label functions and the
  valence. Its ranges are $[1,16+d]$ on vertices and $[17+d,48+d]$
  on edges. These bijections combine to a bijection on the disjoint union
  with exactly the initial segment on the vertices. Conversely the paper's
  bijection must restrict to these two bijections, since the vertex labels
  occupy the entire first interval. Its constant-sum equation is exactly the
  last conjunct in `Super`. No interval characterization is assumed.
* `upper` proves `Super 3` by giving both functions. The vertex table is
  literal. `exampleEdge` subtracts the endpoint sum from 55. The default in
  list indexing and truncated subtraction need no assumptions since the
  kernel checks the resulting ranges, bijections and equations.
* `lower` proves $3\le d$ from any `Super d`. Under the contrary
  assumption it uses edge-label surjectivity to force 32 successive sums.
  Either the original point labels or their reflections realize 3 through
  7. Only positivity and injectivity on points are needed after this step.
  `noWindow` uses the parity color and strong induction to force five
  labels on neighbors of a single point, contradicting the bound of four
  directions via `Fintype.card_le_of_injective`.
* `deficiency_eq_three` proves `IsLeast {d : ℕ | Super d} 3`. This includes
  attainability, so the paper's infinite-deficiency alternative is
  excluded. It requires no assumption that feasibility is monotone.

## Checking

From the workspace root run `FC=~/lean/formal-conjectures ./check-all.sh`.
The Lean part reads the existing toolchain and Mathlib builds. The script
checks the printed dependencies and tries a separate, deliberately
transposed labeling through standard input. Only the positive run supplies
the theorem. The Lean proof consumes neither Python output nor JSON.
