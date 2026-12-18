# Faithfulness of the Lean definitions (M1)

Every definition that appears in the statement of Theorem A, next to the source text it formalises.
Source files read locally: `../(not included) (Veselovac, "Frog jumping problem on simple
graphs", final thesis, J. J. Strossmayer University of Osijek, 2022), `../(not included)
(Fay, Hurlbert, Tennant, "Cup stacking in graphs", arXiv:2310.06192v2, Discrete Math. 347 (2024)), and the
MathOverflow 370694 statement as quoted in `../audit-opus/REPORT.md` (the page itself was not re-fetched).

The statement that is proved:

```lean
def TheoremA : Prop := ∀ h : ℕ, 3 ≤ h → Solvable h []      -- Cup/Defs.lean
theorem theoremA : TheoremA                                  -- Cup/Main.lean
```

It unfolds to five definitions (`V`, `dist`, `init`, `move`/`Step`/`Reach`, `solved`/`Solvable`), all in
`Cup/Defs.lean`, about 45 lines, no Mathlib notions other than `List`, `ℕ` and `Relation.ReflTransGen`.

## 1. The tree T_h

Sources.
* Thesis, Section 5: "Let T_h be a complete binary tree with vertices in V and height of h. Then |V| = 2^(h+1) − 1.
  Let v_0 be the root vertex and v(i, j) = v_{i,j} ∈ V be the ith vertex at distance j from v_0, j ∈ {1, 2, 3, ..., h},
  i ∈ {1, 2, 3, ..., 2^j}."
* FHT, Conjecture 30: "The complete binary tree T_h with depth h ..."

Lean.
```lean
abbrev V := List Bool            -- the path from the root; false = left child, true = right child; root = []
-- T_h = the paths of length ≤ h
```
* A vertex at distance j from the root is a path of length j; there are 2^j of them; T_h has the vertices of depth
  0..h. `Cup.card_TV : Nat.card {p : V // p.length ≤ h} = 2 ^ (h + 1) - 1` (file `Cup/Graph.lean`) checks the count.
* The edges: `Cup.treeGraph h` (file `Cup/Graph.lean`) is the `SimpleGraph` on `{p // p.length ≤ h}` in which `p`
  is adjacent to `p ++ [b]`. So every vertex of depth < h has exactly the two children `p ++ [false]`, `p ++ [true]`.
  `Cup.treeGraph_connected` proves it is connected.

## 2. Distance

Sources.
* Thesis, Def. 1.2 (3): "There exists a path from v to w with exactly f(v) unique edges ... If G is acyclic, then
  |d(v, w)| = 1. For example, if G is a tree graph."
* FHT, Section 1: "dist(u, v) = C(u)".
* MathOverflow 370694: "both vertices are exactly f edges apart".

Lean.
```lean
def dist : V → V → ℕ
  | a :: p, b :: q => if a = b then dist p q else (p.length + 1) + (q.length + 1)
  | [], q => q.length
  | p, [] => p.length
```
(strip the common prefix, i.e. go to the lowest common ancestor, then add the two remaining depths).

Faithfulness theorem (kernel-checked, `Cup/Graph.lean`):
```lean
theorem treeGraph_dist (h : ℕ) (p q : {p : V // p.length ≤ h}) : (treeGraph h).dist p q = dist p.1 q.1
```
i.e. `Cup.dist` is Mathlib's graph distance (`SimpleGraph.dist`, length of a shortest walk) of the tree. In a tree
the path between two vertices is unique, so "a path with exactly f(v) edges" (thesis) and "dist = C(u)" (FHT) agree.

## 3. Configurations, the initial configuration

Sources.
* Thesis, Def. 1.1: "A problem state is a vertex-weighted graph G^f where f : V → Z* assigns a nonnegative integer
  weight to each vertex such that Σ f(v) = |V|. An initial problem state is a problem state G^{f_0} such that
  ∀v ∈ V, f_0(v) = 1."
* FHT: "A configuration C on G is a function C : V(G) → N that encodes the number C(v) of cups on each vertex v. ...
  We define the configuration 1 to have one cup on each vertex of G".

Lean.
```lean
abbrev Config := V → ℕ
def init (h : ℕ) : Config := fun p => if p.length ≤ h then 1 else 0
```
A configuration is a function on all bit strings; the vertices outside T_h carry 0 cups initially and can never be
used (a move needs both ends in T_h, see below). The condition Σ f = |V| of the thesis is not imposed on `Config`;
it is an invariant: `Cup.Reach.total` and `Cup.total_init` (file `Cup/Shave.lean`) prove that the number of cups on
T_h stays `2^(h+1) - 1`.

## 4. Moves

Sources.
* Thesis, Def. 1.2: "G^h is reachable from G^f ... if there exists vertices v, w ∈ V such that: 1. ∀u ∈ V \ {v, w},
  f(u) = h(u). 2. h(v) = 0, h(w) = f(v) + f(w) and f(v) ≠ 0, f(w) ≠ 0. 3. There exists a path from v to w with
  exactly f(v) unique edges".
* FHT: "A cup stacking move from vertex u to vertex v ... can be made if both vertices have at least one cup and
  dist(u, v) = C(u), and consists of moving all the cups from u onto v. ... The resulting configuration C′ satisfies
  C′(u) = 0, C′(v) = C(u) + C(v), and C′(w) = C(w) otherwise."
* MathOverflow 370694: "All of the f frogs on some vertex can jump to some other vertex iff both vertices have at
  least one frog on them and both vertices are exactly f edges apart."

Lean.
```lean
def move (c : Config) (u v : V) : Config :=
  fun p => if p = u then 0 else if p = v then c u + c v else c p

inductive Step (h : ℕ) : Config → Config → Prop
  | mk (c : Config) (u v : V) : u.length ≤ h → v.length ≤ h → c u ≠ 0 → c v ≠ 0 → dist u v = c u →
      Step h c (move c u v)

def Reach (h : ℕ) : Config → Config → Prop := Relation.ReflTransGen (Step h)
```
* `u.length ≤ h`, `v.length ≤ h`: both ends are vertices of T_h.
* `c u ≠ 0`, `c v ≠ 0`: both vertices have at least one cup.
* `dist u v = c u`: the distance is exactly the size of the moving stack. Since `c u ≠ 0` this forces `u ≠ v`
  (`Cup.dist_self`), so `move` (which tests `p = u` first) is exactly C′(u) = 0, C′(v) = C(u) + C(v), C′(w) = C(w).
* `Reach` is the reflexive-transitive closure: a finite sequence of legal moves.

## 5. Solvable target

Sources.
* Thesis, Def. 1.1 and 1.3: "A solved problem state in vertex v ∈ V is a problem state G^{f_x} such that
  f_x(v) = |V|." "Let G^{f_0} → G^{f_1} → ··· → G^{f_x} be a sequence of reachable problem states ending in a solved
  problem state in vertex v ∈ V. ... If G^{f_0} is an initial problem state, then v is a solvable vertex".
* FHT: "For a target vertex r, we say that G is (C, r)-stackable if it is possible to stack every cup on r".

Lean.
```lean
def solved (h : ℕ) (r : V) : Config := fun p => if p = r then 2 ^ (h + 1) - 1 else 0
def Solvable (h : ℕ) (r : V) : Prop := r.length ≤ h ∧ Reach h (init h) (solved h r)
```
`solved h r` has all `|V| = 2^(h+1) - 1` cups on `r` and none elsewhere (for a problem state, f(v) = |V| forces
all other vertices to be empty, so this is the thesis' solved state).

## 6. The conjecture and what is proved

* Thesis: "Conjecture 5.1. Every vertex of every T_h, h ≥ 4 is solvable." Before it: "T_1 ≃ P_3 is solvable in every
  vertex. T_2 is solvable only in v_1 ∈ V_1. T_3 is solvable in every vertex except in v_1 ∈ V_1."
* FHT: "Conjecture 30. [17] The complete binary tree T_h with depth h is stackable for all h ≥ 1." (As printed this
  includes h = 2, 3, where it is false by the thesis; see the audit.)

Lean: `theoremA : ∀ h, 3 ≤ h → Solvable h []` is the root case (r = root = `[]`) for every h ≥ 3, which contains the
root case of Conjecture 5.1 (h ≥ 4). Also kernel-checked: `solvable_zero`, `solvable_1` (h = 0, 1) and
`not_solvable_two : ¬ Solvable 2 []` (the root of T_2 is not solvable, as the thesis says).
Nothing is claimed about non-root vertices.

## 7. Internal notions (not in the statement of Theorem A, but in the statements of the lemmas)

* `Pop := (ℕ × ℕ) →₀ ℕ` and `pop K L c`: the population of Section 3 (multiset of types (size, height) of the
  non-empty stacks on the vertices of height ≤ K of T_L), defined by recursion on the tree.
* `St K L X`: "in T_L, from one cup per vertex, a position is reachable in which every vertex of height > K still
  has exactly its own cup and the population of the bottom vertices is X". The text says "a move sequence using only
  vertices of S(s)"; the two are equivalent because a vertex that was a source is empty for ever and a vertex that
  was a target never has exactly one cup again unless it is emptied. Only the Lean form is used; the equivalence is
  not formalised (it is not needed: every lemma is stated and proved with the Lean form).
* `IsState v l n` (Definition 4.1): `4 ≤ v ∧ 3 ≤ l ∧ St 3 l (statePop v n)`.
* `ShCert`, `checkShave`, `checkState` (Definition 3.1): the same data as the JSON certificates plus, for each
  level, a witness list for `X_(L-1) - used_L`. The witnesses are checked (`eqPop`), not trusted; they keep the
  kernel computation flat (without them the kernel re-evaluates nested thunks, about 75 s for one certificate).
  The populations `P_t` of the base options are not read from the JSON: they are recomputed in Lean by replaying
  `M_t`. Conditions `k ≥ 1`, `u ≥ 1`, `i, j ≤ K` of Definition 3.1 are not checked (not needed for soundness).
* `MixCert`, `MixCert.Valid`, `mixOK` (Definition 4.3): see the docstring of `MixCert.Valid` for the two small
  differences (no `x ≥ 1`, `t_c ≥ 1`; explicit `4 ≤ h`, `L0 ≤ top`).
* `Good`, `GoodState` (Definition 7.1), `KindGood` (the kind-fraction condition written without division).
* `StepCase`, `N1` .. `N7`, `WF` (Section 7): file `Cup/StepArithDefs.lean`; `WF` collects facts the text uses
  silently (m ≤ 6, the edges are distinct with ends in range, theta0 ≥ 0).
