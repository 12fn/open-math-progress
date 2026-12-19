# Correspondence with Lange's conjectures

The source for the statements and definitions here is the local [report](../REPORT.md), §1, checked against the local [audit](../audit/AUDIT.md), part (a). The audit identifies lines 88–102, 1461–1475 and 1877–1921 of the TeX for arXiv:2610.06906v1. The paper directory mentioned in the report is absent in this checkout. I used the audited transcription and did not retrieve anything online.

The starting computation, graph decomposition and conjecture statements are from `research/rainbow-domination-p6tt/` at commit `4b4bab0f0285435e5f7a6cb89e4187e816a97a47`. The alternative finite certificate is described in [certificate.md](certificate.md). All Lean names below are in namespace `Rainbow`.

## Definitions from the paper

| Paper | Lean in [Model.lean](Model.lean) | Interpretation |
|---|---|---|
| Vertices of P(n,t) | `Vertex n` | `(false,i)` is uᵢ and `(true,i)` is vᵢ. The finite index type is `Fin n`. |
| Open neighbourhood | `P n t x y`, `jump` | y is the spoke mate of x, or lies on the same ring with index displaced by ±1 for u and ±t for v. Addition and subtraction in `Fin n` are modulo n. |
| Singleton labels | `Hue k` | The values of `Fin (k+1)` are 0 for the empty set and i for the singleton {i}, 1 ≤ i ≤ k. |
| Rainbow condition | `RainbowDom k G f` | For each empty vertex and each `c : Fin k`, a neighbour has label c+1. A coloured vertex has no obligation. |
| Weight | `wt`, `weight` | Sum of 0 for empty and 1 for a singleton, over the entire vertex type. |
| Feasibility at exact weight | `Achieves k G w` | There exists a labelling satisfying the condition with weight w. |
| γ̃ₖ(G) | `gamma k G`, `gamma_eq` | The least feasible natural weight by `Nat.find`. A default 0 makes the function total on infeasible instances. Every main theorem supplies a feasible labelling through `gamma_eq`, so the default is unreachable. |

The adjacency formula takes any positive n. In both theorems n = 6t and t ≥ 2, so all offsets are nonzero modulo n and the positive and negative offsets are distinct. This gives the simple undirected graph of the paper. The local `NeZero` instance in each statement is derived from the displayed lower bound on t.

## Transfer states and the twist

* `D k = Fin (k+3)` agrees with [src/tms.cpp](../src/tms.cpp) for k ∈ {2,3}. Codes below k carry colour code+1. Codes 3 through k+2 represent a pending request for colour code−2. Code 2 for k=2 represents an empty, already satisfied vertex. For k=3, code 2 is colour 3.
* `hue` recovers the label, `charge` its contribution, and `cost` the sum for a spoke pair. `Line a b z` requires that the new vertex b meets the preceding request a. If b is empty, the colours missing from the preceding label and spoke label z are *exactly* those requested by b. The quantifier checks every colour.
* `Cell a b c d` uses `Line` twice, along the outer and inner directions. The inner six-cycle is handled by giving it boundary states too. `Covers` is the three-neighbour predicate and `Fits` specifies an encoding of one label in its local context. The finite lemma `fits_exists` and the converse `line_covers` justify this encoding. In `Grid`, the states stored at index i are the states **before** i. Its cell at i records the labels at i in the outputs at i+1 and i+t. The theorem `model` proves equivalence to the paper's definition at each exact weight.
* In [Trace.lean](Trace.lean), `Row = Fin 6` and `State k = Row → D k`. At column j and row r, `ix t j r` is j+rt modulo 6t. `blocks` proves this enumeration bijective for 0 ≤ j < t. `ixv` gives the inner increment by t, `ixh` the outer increment by 1. The closing equation in `grid_trace` is ix(t,r) = ix(0,r+1). This retains both distinct outer neighbours even for t=2.
* `Valid` checks six cells, identifying the final vertical boundary with the first. `bill` sums six spoke costs. `Edge s b w` existentially chooses the vertical states and permits every realizable cost w. `Walk` composes edges with addition and `Trace` connects s to `rot s`, where `rot s r = s (r+1)`. The starting boundary precedes column 0. Equivalently, the report starts its walk one column later. Theorem `lemma1` relates `Trace` to `Achieves` in both directions.
* [MinPlus.lean](MinPlus.lean) represents a cost by the set of budgets that suffice. `MinPlus.T` takes the minimum over `Edge` costs in this representation. `mul` uses a split budget and an intermediate state, `power` starts with the identity, `addCost` shifts a finite cost and leaves infinity unchanged, and `twisted` takes the minimum of the twisted diagonal. `MinPlus.gamma_trace` proves equality at every budget. `MinPlus.lemma2` and `MinPlus.periodic_gamma` prove the propagation implication, including the case with infinite entries.

## Final expressions

[Bounds.lean](Bounds.lean) defines `f2` and `f3`. [Main.lean](Main.lean) spells them out in `conjecture25` and `conjecture26`. All divisions are natural division, hence floors. In the three-colour formula the t=3 exception precedes the residue test. After residues 1, 5 and 3 have been handled, exactly 0, 2 and 4 remain. There is no upper limit on t and no computational premise in either theorem.
