import Mathlib

/-!
# Maximal route systems: a conjecture of L. Nebesky (1994) is false

A route system on a connected graph `G` is a set of paths of `G` with five closure properties
(`IsRouteSystem`, Axioms I to V of the paper). The set `S(G)` of all shortest paths is one of them.
The conjecture: `S(G)` is a maximal route system if and only if `G` is bipartite.
`conjecture_false` refutes it, and `exists_counterexample` gives a counterexample with `n` vertices for every `n >= 6`.

The statements use only `IsPathIn`, `shortestPaths`, `IsRouteSystem`, `IsMaximalRouteSystem` and notions of Mathlib.
Plan: `isRouteSystem_shortestPaths` (the set `S(G)` satisfies the axioms), `Good.step1`, `Good.step2`, `Good.maximal`
(complete multipartite graphs), and the graphs `K n` with the parts `{0}`, `{1, 2}`, `{3, ..., n - 1}`.
Two tests of the definitions: `maximal_of_bipartite` (Theorem 3 of the paper) and `triangle_not_maximal`.
-/

namespace RouteSystems
variable {V : Type*}

/-- A path of `G`: a nonempty sequence of distinct vertices, each one adjacent to the next one. -/
def IsPathIn (G : SimpleGraph V) (p : List V) : Prop := p ≠ [] ∧ p.IsChain G.Adj ∧ p.Nodup

/-- The set `S(G)` of all shortest paths of `G`. -/
def shortestPaths (G : SimpleGraph V) : Set (List V) :=
  {p | IsPathIn G p ∧ ∀ q, IsPathIn G q → q.head? = p.head? → q.getLast? = p.getLast? → p.length ≤ q.length}

/-- Route systems on `G`: Axioms I to V of the paper. -/
structure IsRouteSystem (G : SimpleGraph V) (R : Set (List V)) : Prop where
  path : ∀ p ∈ R, IsPathIn G p
  ax1 : ∀ u v, G.Adj u v → [u, v] ∈ R
  ax2 : ∀ α, α ∈ R → α.reverse ∈ R
  ax3 : ∀ u α v, u :: (α ++ [v]) ∈ R → u :: α ∈ R
  ax4 : ∀ α u β v γ δ, α ++ u :: (β ++ v :: γ) ∈ R → u :: (δ ++ [v]) ∈ R → α ++ u :: (δ ++ v :: γ) ∈ R
  ax5 : ∀ u v, ∃ α ∈ R, α.head? = some u ∧ α.getLast? = some v

/-- A route system that is not a proper subset of another route system. -/
def IsMaximalRouteSystem (G : SimpleGraph V) (R : Set (List V)) : Prop :=
  IsRouteSystem G R ∧ ∀ R', IsRouteSystem G R' → R ⊆ R' → R' = R

variable {G : SimpleGraph V}

/-! ## The shortest paths form a route system -/

/-- A sequence of vertices, each adjacent to the next, can be shortened to a path; it gets shorter if a vertex is repeated. -/
lemma exists_path (q : List V) (h0 : q ≠ []) (hc : q.IsChain G.Adj) :
    ∃ q', IsPathIn G q' ∧ q'.head? = q.head? ∧ q'.getLast? = q.getLast? ∧ q'.length ≤ q.length ∧
      (q.length ≤ q'.length → q.Nodup) := by
  classical
  let w := SimpleGraph.Walk.ofSupport q h0 hc
  have hw : w.support = q := SimpleGraph.Walk.support_ofSupport h0 hc
  refine ⟨w.bypass.support, ⟨w.bypass.support_ne_nil, w.bypass.isChain_adj_support, w.bypass_isPath.support_nodup⟩, ?_, ?_, ?_, ?_⟩
  · rw [List.head?_eq_some_head w.bypass.support_ne_nil, List.head?_eq_some_head h0]; simp
  · rw [List.getLast?_eq_some_getLast w.bypass.support_ne_nil, List.getLast?_eq_some_getLast h0]; simp
  · have h1 := w.length_bypass_le_length
    have h2 := congrArg List.length hw
    simp only [SimpleGraph.Walk.length_support] at h2 ⊢; omega
  · intro h
    have h2 := congrArg List.length hw
    have h3 := SimpleGraph.Walk.bypass_eq_self_of_length_le_length_bypass w
      (by simp only [SimpleGraph.Walk.length_support] at h h2 ⊢; omega)
    have h4 := w.bypass_isPath.support_nodup
    rw [h3] at h4; exact hw ▸ h4

lemma mem_S {p : List V} : p ∈ shortestPaths G ↔ p ≠ [] ∧ p.IsChain G.Adj ∧
    ∀ q, q ≠ [] → q.IsChain G.Adj → q.head? = p.head? → q.getLast? = p.getLast? → p.length ≤ q.length := by
  constructor
  · rintro ⟨⟨h0, hc, _⟩, h⟩
    refine ⟨h0, hc, fun q q0 qc h1 h2 => ?_⟩
    obtain ⟨q', hq, e1, e2, e3, _⟩ := exists_path q q0 qc
    exact (h q' hq (e1.trans h1) (e2.trans h2)).trans e3
  · rintro ⟨h0, hc, h⟩
    obtain ⟨q', hq, e1, e2, _, e4⟩ := exists_path p h0 hc
    exact ⟨⟨h0, hc, e4 (h q' hq.1 hq.2.1 e1 e2)⟩, fun q hq => h q hq.1 hq.2.1⟩

lemma ends (u v : V) (β : List V) : (u :: (β ++ [v])).getLast? = some v := by
  rw [← List.cons_append, List.getLast?_concat]

lemma last_eq (α β γ : List V) (u v : V) : (α ++ u :: (β ++ v :: γ)).getLast? = (v :: γ).getLast? := by
  rw [show α ++ u :: (β ++ v :: γ) = (α ++ u :: β) ++ v :: γ by simp, List.getLast?_append_of_ne_nil _ (by simp)]

/-- The set of all shortest paths of a connected graph is a route system. -/
theorem isRouteSystem_shortestPaths (hG : G.Connected) : IsRouteSystem G (shortestPaths G) where
  path p hp := hp.1
  ax1 u v h := by
    refine mem_S.2 ⟨by simp, by simpa using h, fun q q0 _ h1 h2 => ?_⟩
    match q, q0 with
    | [a], _ => simp at h1 h2; exact absurd (h1.symm.trans h2) h.ne
    | a :: b :: q, _ => simp
  ax2 α h := by
    obtain ⟨h0, hc, h⟩ := mem_S.1 h
    refine mem_S.2 ⟨by simpa using h0, ?_, fun q q0 qc h1 h2 => ?_⟩
    · rw [List.isChain_reverse]; exact hc.imp fun _ _ h => h.symm
    · have := h q.reverse (by simpa using q0) (by rw [List.isChain_reverse]; exact qc.imp fun _ _ h => h.symm)
        (by simpa using h2) (by simpa using h1)
      simpa using this
  ax3 u α v h := by
    obtain ⟨h0, hc, h⟩ := mem_S.1 h
    rw [← List.cons_append] at hc
    have hc' := List.isChain_append.1 hc
    refine mem_S.2 ⟨by simp, hc'.1, fun q q0 qc h1 h2 => ?_⟩
    have := h (q ++ [v]) (by simp) (List.isChain_append.2 ⟨qc, by simp, fun x hx y hy => hc'.2.2 x (h2 ▸ hx) y hy⟩)
      (by rw [List.head?_append_of_ne_nil _ q0, h1]; simp) (by rw [ends]; simp)
    simp at this ⊢; omega
  ax4 α u β v γ δ h k := by
    obtain ⟨_, hc, h⟩ := mem_S.1 h
    obtain ⟨_, kc, k⟩ := mem_S.1 k
    have e : ∀ ε, α ++ u :: (ε ++ v :: γ) = α ++ (u :: (ε ++ [v])) ++ γ := fun ε => by simp
    have hc1 := hc; rw [e] at hc1
    obtain ⟨c1, c2, c3⟩ := List.isChain_append.1 hc1
    obtain ⟨d1, d2, d3⟩ := List.isChain_append.1 c1
    have kl := k _ (by simp) d2 (by simp) (by rw [ends, ends])
    refine mem_S.2 ⟨by simp, ?_, fun q q0 qc h1 h2 => ?_⟩
    · rw [e]
      refine List.isChain_append.2 ⟨List.isChain_append.2 ⟨d1, kc, ?_⟩, c2, ?_⟩
      · simpa using d3
      · intro x hx y hy
        rw [List.getLast?_append_of_ne_nil _ (by simp), ends] at hx c3
        exact c3 x hx y hy
    · have := h q q0 qc (by rw [h1]; cases α <;> simp) (by rw [h2, last_eq, last_eq])
      simp at this kl ⊢; omega
  ax5 u v := by
    obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist u v
    have e1 : w.support.head? = some u := by rw [List.head?_eq_some_head w.support_ne_nil]; simp
    have e2 : w.support.getLast? = some v := by rw [List.getLast?_eq_some_getLast w.support_ne_nil]; simp
    refine ⟨w.support, mem_S.2 ⟨w.support_ne_nil, w.isChain_adj_support, fun q q0 qc h1 h2 => ?_⟩, e1, e2⟩
    rw [e1, List.head?_eq_some_head q0, Option.some.injEq] at h1
    rw [e2, List.getLast?_eq_some_getLast q0, Option.some.injEq] at h2
    subst h1 h2
    have := G.dist_le (SimpleGraph.Walk.ofSupport q q0 qc)
    have h3 := congrArg List.length (SimpleGraph.Walk.support_ofSupport q0 qc)
    simp only [SimpleGraph.Walk.length_support] at h3 ⊢
    omega

/-! ## Consequences of the axioms -/

lemma IsRouteSystem.suffix {R : Set (List V)} (hR : IsRouteSystem G R) {u v : V} {α : List V}
    (h : u :: (α ++ [v]) ∈ R) : α ++ [v] ∈ R := by
  have := hR.ax2 _ (hR.ax3 v α.reverse u (by simpa using hR.ax2 _ h))
  simpa using this

lemma IsRouteSystem.take {R : Set (List V)} (hR : IsRouteSystem G R) (u : V) (α β : List V)
    (h : u :: (α ++ β) ∈ R) : u :: α ∈ R := by
  induction β using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton β v ih => exact ih (hR.ax3 u (α ++ β) v (by simpa using h))

/-- Two edges `uv`, `vw` with `u`, `w` different and not adjacent form a shortest path. -/
lemma two_mem {u v w : V} (h1 : G.Adj u v) (h2 : G.Adj v w) (h : ¬ G.Adj u w) (hne : u ≠ w) :
    [u, v, w] ∈ shortestPaths G := by
  refine mem_S.2 ⟨by simp, by simp [h1, h2], fun q q0 qc e1 e2 => ?_⟩
  match q, q0 with
  | [a], _ => simp at e1 e2; exact absurd (e1.symm.trans e2) hne
  | [a, b], _ => simp at e1 e2 qc; subst e1 e2; exact absurd qc h
  | a :: b :: c :: q, _ => simp

lemma IsRouteSystem.not_mem {R : Set (List V)} (hR : IsRouteSystem G R) {p : List V} (h : ¬ p.Nodup) : p ∉ R :=
  fun hp => h (hR.path p hp).2.2

/-! ## Theorem 3 of the paper: bipartite graphs (known, as a test of the definitions) -/

/-- In a graph with a proper colouring by `Bool`, the colours of the ends of a path give the parity of its length. -/
lemma parity (c : V → Bool) (hc : ∀ u v, G.Adj u v → c u ≠ c v) :
    ∀ (p : List V) (u v : V), p.IsChain G.Adj → p.head? = some u → p.getLast? = some v →
      (c u = c v ↔ p.length % 2 = 1)
  | [], _, _, _, h, _ => by simp at h
  | [a], u, v, _, h1, h2 => by simp at h1 h2; subst h1 h2; simp
  | a :: b :: p, u, v, h, h1, h2 => by
    simp at h1; subst h1
    rw [List.isChain_cons_cons] at h
    have h3 := parity c hc (b :: p) b v h.2 (by simp) (by rw [← h2]; simp [List.getLast?_cons])
    have h4 := hc _ _ h.1
    simp only [List.length_cons] at h3 ⊢
    revert h3 h4; cases c a <;> cases c b <;> cases c v <;> simp <;> omega

/-- **Theorem 3 of the paper.** For a connected bipartite graph the set of all shortest paths is a maximal route system. -/
theorem maximal_of_bipartite (hG : G.Connected) (hb : G.IsBipartite) : IsMaximalRouteSystem G (shortestPaths G) := by
  refine ⟨isRouteSystem_shortestPaths hG, fun R hR hS => (Set.Subset.antisymm hS fun p hp => ?_).symm⟩
  obtain ⟨c0⟩ := hb
  let c : V → Bool := fun v => decide (c0 v = 0)
  have hc : ∀ u v, G.Adj u v → c u ≠ c v := by
    intro u v h h'
    have := c0.valid h
    simp only [c, decide_eq_decide] at h'
    omega
  induction hn : p.length using Nat.strong_induction_on generalizing p with
  | _ n ih =>
  obtain ⟨p0, pc, pn⟩ := hR.path p hp
  match p, p0 with
  | [a], _ => exact mem_S.2 ⟨by simp, by simp, fun q q0 _ _ _ => List.length_pos_iff.2 q0⟩
  | u :: b :: p, _ =>
  obtain ⟨α, w, e⟩ : ∃ α w, b :: p = α ++ [w] := ⟨_, _, (List.dropLast_append_getLast (by simp : b :: p ≠ [])).symm⟩
  rw [e] at hp pc pn hn ⊢
  rcases List.eq_nil_or_concat α with rfl | ⟨α, v, rfl⟩
  · exact (isRouteSystem_shortestPaths hG).ax1 u w (by simpa using pc)
  rw [List.concat_eq_append] at hp pc pn hn ⊢
  have h1 : u :: (α ++ [v]) ∈ shortestPaths G := ih _ (by rw [← hn]; simp) _ (hR.ax3 _ _ _ hp) rfl
  refine mem_S.2 ⟨by simp, pc, fun q q0 qc e1 e2 => ?_⟩
  by_contra hlt
  have hvw : G.Adj v w := by
    have := pc; rw [← List.cons_append, ← List.cons_append, List.append_assoc] at this
    simpa using (List.isChain_append.1 this).2.1
  have hq1 := (mem_S.1 h1).2.2 (q ++ [v]) (by simp)
    (List.isChain_append.2 ⟨qc, by simp, fun x hx y hy => by
      rw [e2, ends] at hx; simp at hx hy; subst hx hy; exact hvw.symm⟩)
    (by rw [List.head?_append_of_ne_nil _ q0, e1]; simp) (by rw [ends]; simp)
  have p1 := parity c hc _ u w pc (by simp) (ends _ _ _)
  have p2 := parity c hc q u w qc (by rw [e1]; simp) (by rw [e2, ends])
  have p3 := p1.symm.trans p2
  simp at hq1 hlt p3
  have h2 : q ++ [v] ∈ shortestPaths G := by
    refine mem_S.2 ⟨by simp, List.isChain_append.2 ⟨qc, by simp, fun x hx y hy => by
      rw [e2, ends] at hx; simp at hx hy; subst hx hy; exact hvw.symm⟩, fun r r0 rc f1 f2 => ?_⟩
    have := (mem_S.1 h1).2.2 r r0 rc (by rw [f1, List.head?_append_of_ne_nil _ q0, e1]; simp)
      (by rw [f2, ends]; simp)
    simp at this ⊢; omega
  -- `q` begins with `u` and ends with `w`
  obtain ⟨q1, w', rfl⟩ : ∃ q1 w', q = q1 ++ [w'] := ⟨_, _, (List.dropLast_append_getLast q0).symm⟩
  rw [ends, List.getLast?_concat, Option.some.injEq] at e2
  subst e2
  match q1 with
  | [] =>
    simp at e1; subst e1; simp at pn
  | a :: q1 =>
    simp at e1; subst e1
    have := hR.ax4 [] a α v [w'] (q1 ++ [w']) (by simpa using hp) (hS (by simpa using h2))
    exact hR.not_mem (by simp [List.nodup_append]) this

/-! ## The triangle (a second test of the definitions) -/

/-- For the triangle the set of all shortest paths is not maximal: one may add the path `0, 2, 1` and its reversal. -/
theorem triangle_not_maximal : ¬ IsMaximalRouteSystem (⊤ : SimpleGraph (Fin 3)) (shortestPaths ⊤) := by
  rintro ⟨-, h⟩
  let R : Set (List (Fin 3)) := {p | IsPathIn ⊤ p ∧ (p.length ≤ 2 ∨ p = [0, 2, 1] ∨ p = [1, 2, 0])}
  have h1 : ∀ p : List (Fin 3), IsPathIn ⊤ p → p.length ≤ 3 := fun p hp => by
    simpa using hp.2.2.length_le_card
  have hR : IsRouteSystem (⊤ : SimpleGraph (Fin 3)) R := by
    refine ⟨fun p hp => hp.1, fun u v e => ⟨⟨by simp, by simpa using e, by simpa using e.ne⟩, by simp⟩, ?_, ?_, ?_, ?_⟩
    · rintro α ⟨⟨a, b, c⟩, d⟩
      refine ⟨⟨by simpa using a, ?_, by simpa using c⟩, ?_⟩
      · rw [List.isChain_reverse]; exact b.imp fun _ _ h => h.symm
      · rcases d with d | rfl | rfl <;> simp_all
    · rintro u α v ⟨⟨a, b, c⟩, d⟩
      have hl := h1 _ ⟨a, b, c⟩
      rw [← List.cons_append] at b c
      refine ⟨⟨by simp, (List.isChain_append.1 b).1, (List.nodup_append.1 c).1⟩, Or.inl ?_⟩
      simp at hl ⊢; omega
    · rintro α u β v γ δ ⟨e1, e2⟩ ⟨e3, e4⟩
      have hl := h1 _ e1
      have kl := h1 _ e3
      simp only [List.length_append, List.length_cons, List.length_nil] at hl kl
      match α, β, γ, δ with
      | [], [], [], [] | [], [], [a], [] | [a], [], [], [] | [], [a], [], [] | [], [], [], [a] | [], [], [a], [b]
      | [a], [], [], [b] | [], [a], [], [b] =>
        simp only [R, IsPathIn, Set.mem_ofPred_eq, List.nil_append, List.cons_append, List.isChain_cons_cons,
          List.isChain_singleton, SimpleGraph.top_adj, and_true] at *
        clear h1 hl kl h; decide +revert
      | _ :: _ :: _, _, _, _ | _, _ :: _ :: _, _, _ | _, _, _ :: _ :: _, _ | _, _, _, _ :: _ :: _
      | _ :: _, _ :: _, _, _ | _ :: _, _, _ :: _, _ | _, _ :: _, _ :: _, _ => simp at hl kl; omega
    · intro u v
      by_cases e : u = v
      · exact ⟨[u], ⟨⟨by simp, by simp, by simp⟩, by simp⟩, by simp, by simp [e]⟩
      · exact ⟨[u, v], ⟨⟨by simp, by simpa using e, by simpa using e⟩, by simp⟩, by simp, by simp⟩
  have hS : shortestPaths (⊤ : SimpleGraph (Fin 3)) ⊆ R := by
    refine fun p hp => ⟨hp.1, Or.inl ?_⟩
    obtain ⟨h0, -, h⟩ := mem_S.1 hp
    by_cases e : p.head h0 = p.getLast h0
    · exact (h [p.head h0] (by simp) (by simp) (by simp [List.head?_eq_some_head h0])
        (by simp [List.getLast?_eq_some_getLast h0, e])).trans (by simp)
    · exact h [p.head h0, p.getLast h0] (by simp) (by simpa using e) (by simp [List.head?_eq_some_head h0])
        (by simp [List.getLast?_eq_some_getLast h0])
  have h2 : [0, 2, 1] ∈ shortestPaths (⊤ : SimpleGraph (Fin 3)) := by
    rw [← h R hR hS]; exact ⟨⟨by simp, by simp, by decide⟩, by simp⟩
  have := (mem_S.1 h2).2.2 [0, 1] (by simp) (by simp) (by simp) (by simp)
  simp at this

/-! ## Complete multipartite graphs -/

/-- The part of `x` has at least three vertices. -/
def Big {ι : Type*} (f : V → ι) (x : V) : Prop := ∃ y z, f y = f x ∧ f z = f x ∧ y ≠ x ∧ z ≠ x ∧ y ≠ z

/-- `G` is complete multipartite with the parts `{v | f v = i}`, and it satisfies the condition of Theorem 2 of the page:
at most one part has only one vertex (`single`), and among any three parts one has at least three vertices (`small`). -/
structure Good {ι : Type*} (G : SimpleGraph V) (f : V → ι) : Prop where
  adj : ∀ u v, G.Adj u v ↔ f u ≠ f v
  single : ∀ u v, f u ≠ f v → (∃ u', f u' = f u ∧ u' ≠ u) ∨ ∃ v', f v' = f v ∧ v' ≠ v
  small : ∀ u v w, f u ≠ f v → f v ≠ f w → f u ≠ f w → Big f u ∨ Big f v ∨ Big f w

variable {ι : Type*} {f : V → ι}

/-- Two different vertices of the same part and a vertex of another part between them form a shortest path. -/
lemma Good.two (h : Good G f) {u v w : V} (h1 : f u ≠ f v) (h2 : f u = f w) (hne : u ≠ w) :
    [u, v, w] ∈ shortestPaths G :=
  two_mem ((h.adj _ _).2 h1) ((h.adj _ _).2 (h2 ▸ h1.symm)) (fun e => (h.adj _ _).1 e h2) hne

/-- Step 1: no larger route system has a route `a d x` round a triangle, if the part of `x` has at least three vertices. -/
lemma Good.step1 (h : Good G f) {R : Set (List V)} (hR : IsRouteSystem G R) (hS : shortestPaths G ⊆ R)
    {a d x : V} (hdx : f d ≠ f x) (hax : f a ≠ f x) (hx : Big f x) : [a, d, x] ∉ R := by
  intro h0
  obtain ⟨y, z, hy, hz, hyx, hzx, hyz⟩ := hx
  -- `z a x` becomes `z a d x`; so `z a d` is a route
  have h1 : [z, a, d, x] ∈ R :=
    hR.ax4 [z] a [] x [] [d] (hS (h.two (by rw [hz]; exact hax.symm) hz hzx)) h0
  have h2 : [z, a, d] ∈ R := hR.ax3 z [a, d] x h1
  -- `x a y` becomes `x d a y`; so `d a y` is a route
  have h3 : [x, d, a, y] ∈ R :=
    hR.ax4 [] x [] a [y] [d] (hS (h.two hax.symm hy.symm hyx.symm)) (hR.ax2 _ h0)
  have h4 : [d, a, y] ∈ R := hR.suffix (α := [d, a]) h3
  -- `z d y` becomes `z a d y`, and this becomes `z a d a y`, which is not a path
  have h5 : [z, a, d, y] ∈ R :=
    hR.ax4 [] z [] d [y] [a] (hS (h.two (by rw [hz]; exact hdx.symm) (hz.trans hy.symm) hyz.symm)) h2
  exact hR.not_mem (by simp) (hR.ax4 [z, a] d [] y [] [a] h5 h4)

/-- Step 2: nor any other route round a triangle. -/
lemma Good.step2 (h : Good G f) {R : Set (List V)} (hR : IsRouteSystem G R) (hS : shortestPaths G ⊆ R)
    {u v w : V} (huv : f u ≠ f v) (hvw : f v ≠ f w) (huw : f u ≠ f w) : [u, v, w] ∉ R := by
  -- if the part of `v` has at least three vertices: `u w u'` becomes `u v w u'`, so `v w u'` is a route
  have key : ∀ u w u', f u ≠ f v → f v ≠ f w → f u ≠ f w → Big f v → f u' = f u → u' ≠ u → [u, v, w] ∉ R := by
    intro u w u' huv hvw huw hv hu' hne h0
    have h1 : [u, v, w, u'] ∈ R := hR.ax4 [] u [] w [u'] [v] (hS (h.two huw hu'.symm hne.symm)) h0
    have h2 : [v, w, u'] ∈ R := hR.suffix (α := [v, w]) h1
    exact h.step1 hR hS hvw.symm (by rw [hu']; exact huv) hv (hR.ax2 _ h2)
  rcases h.small u v w huv hvw huw with hu | hv | hw
  · exact fun h0 => h.step1 hR hS huv.symm huw.symm hu (hR.ax2 _ h0)
  · rcases h.single u w huw with ⟨u', h1, h2⟩ | ⟨w', h1, h2⟩
    · exact key u w u' huv hvw huw hv h1 h2
    · exact fun h0 => key w u w' hvw.symm huv.symm huw.symm hv h1 h2 (hR.ax2 _ h0)
  · exact h.step1 hR hS hvw huw hw

/-- **Theorem 2 of the page, the direction "if".** The set of all shortest paths of such a graph is a maximal route system. -/
theorem Good.maximal (h : Good G f) (hG : G.Connected) : IsMaximalRouteSystem G (shortestPaths G) := by
  refine ⟨isRouteSystem_shortestPaths hG, fun R hR hS => (Set.Subset.antisymm hS fun p hp => ?_).symm⟩
  -- no route goes round a triangle
  have tri : ∀ u v w, G.Adj u w → [u, v, w] ∉ R := by
    intro u v w huw h0
    have hc := (hR.path _ h0).2.1
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, h.adj] at hc
    exact h.step2 hR hS hc.1 hc.2 ((h.adj _ _).1 huw) h0
  -- no route has four vertices
  have four : ∀ u v w z, [u, v, w, z] ∉ R := by
    intro u v w z h0
    obtain ⟨-, hc, hn⟩ := hR.path _ h0
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, h.adj] at hc
    have huw : f u = f w := by_contra fun e => tri u v w ((h.adj _ _).2 e) (hR.ax3 u [v, w] z h0)
    have nuw : u ≠ w := by rintro rfl; simp at hn
    -- `u z w` is a shortest path, so `u v w z w` would be a route
    exact hR.not_mem (by simp) (hR.ax4 [] u [] z [w] [v, w] (hS (h.two (huw ▸ hc.2.2) huw nuw)) h0)
  obtain ⟨p0, pc, pn⟩ := hR.path p hp
  match p, p0 with
  | [a], _ => exact mem_S.2 ⟨by simp, by simp, fun q q0 _ _ _ => List.length_pos_iff.2 q0⟩
  | [u, v], _ => exact (isRouteSystem_shortestPaths hG).ax1 u v (by simpa using pc)
  | [u, v, w], _ =>
    have huw : ¬ G.Adj u w := fun e => tri u v w e hp
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at pc
    exact two_mem pc.1 pc.2 huw (by rintro rfl; simp at pn)
  | u :: v :: w :: z :: p, _ => exact absurd (hR.take u [v, w, z] p (by simpa using hp)) (four u v w z)

/-! ## The counterexamples `K(1, 2, n - 3)` -/

/-- The part of a vertex: `0` alone, then `1` and `2`, then all others. -/
def part (i : ℕ) : ℕ := if i = 0 then 0 else if i ≤ 2 then 1 else 2

/-- The complete tripartite graph with `1`, `2` and `n - 3` vertices in its parts. For `n = 6` this is `K(1, 2, 3)`. -/
def K (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := part i ≠ part j
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

lemma K_good {n : ℕ} (hn : 6 ≤ n) : Good (K n) (fun i : Fin n => part i) where
  adj _ _ := Iff.rfl
  single u v h := by
    have key : ∀ u : Fin n, u.1 ≠ 0 → ∃ u' : Fin n, part u' = part u ∧ u' ≠ u := by
      intro u hu
      by_cases h2 : u.1 ≤ 2
      · refine ⟨⟨3 - u.1, by omega⟩, ?_, by simp only [ne_eq, Fin.ext_iff]; omega⟩
        simp only [part]; split_ifs <;> omega
      · by_cases h3 : u.1 = 3
        · exact ⟨⟨4, by omega⟩, by simp [part, h3], by simp [Fin.ext_iff, h3]⟩
        · exact ⟨⟨3, by omega⟩, by simp [part, hu, h2], by simp only [ne_eq, Fin.ext_iff]; omega⟩
    by_cases hu : u.1 = 0
    · exact Or.inr (key v fun hv => h (by simp [hu, hv]))
    · exact Or.inl (key u hu)
  small u v w h1 h2 h3 := by
    have key : ∀ u : Fin n, part u = 2 → Big (fun i : Fin n => part i) u := by
      intro u hu
      have hu2 : ¬ u.1 ≤ 2 := fun h => by simp only [part] at hu; split_ifs at hu; omega
      by_cases h3 : u.1 = 3
      · exact ⟨⟨4, by omega⟩, ⟨5, by omega⟩, by simp [part, h3], by simp [part, h3], by simp [Fin.ext_iff, h3],
          by simp [Fin.ext_iff, h3], by simp⟩
      by_cases h4 : u.1 = 4
      · exact ⟨⟨3, by omega⟩, ⟨5, by omega⟩, by simp [part, h4], by simp [part, h4], by simp [Fin.ext_iff, h4],
          by simp [Fin.ext_iff, h4], by simp⟩
      · exact ⟨⟨3, by omega⟩, ⟨4, by omega⟩, by simp only [hu]; rfl, by simp only [hu]; rfl,
          by simp only [ne_eq, Fin.ext_iff]; omega, by simp only [ne_eq, Fin.ext_iff]; omega, by simp⟩
    have h : ∀ i, part i ≤ 2 := fun i => by simp only [part]; split_ifs <;> omega
    have hu := h u; have hv := h v; have hw := h w
    rcases (by omega : part u = 2 ∨ part v = 2 ∨ part w = 2) with e | e | e
    · exact Or.inl (key u e)
    · exact Or.inr (Or.inl (key v e))
    · exact Or.inr (Or.inr (key w e))

lemma K_connected {n : ℕ} (hn : 6 ≤ n) : (K n).Connected := by
  have h0 : ∀ i : Fin n, (K n).Reachable i ⟨0, by omega⟩ := by
    intro i
    by_cases h : i.1 = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext h]
    · exact SimpleGraph.Adj.reachable (show part i ≠ part 0 by simp only [part]; split_ifs <;> simp_all)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact ⟨fun i j => (h0 i).trans (h0 j).symm⟩

lemma K_not_bipartite {n : ℕ} (hn : 6 ≤ n) : ¬ (K n).IsBipartite := by
  rintro ⟨c⟩
  have h1 := c.valid (show (K n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ by simp [K, part])
  have h2 := c.valid (show (K n).Adj ⟨0, by omega⟩ ⟨3, by omega⟩ by simp [K, part])
  have h3 := c.valid (show (K n).Adj ⟨1, by omega⟩ ⟨3, by omega⟩ by simp [K, part])
  omega

/-- **Counterexamples of every order `n ≥ 6`.** -/
theorem exists_counterexample (n : ℕ) (hn : 6 ≤ n) : ∃ G : SimpleGraph (Fin n),
    G.Connected ∧ ¬ G.IsBipartite ∧ IsMaximalRouteSystem G (shortestPaths G) :=
  ⟨K n, K_connected hn, K_not_bipartite hn, (K_good hn).maximal (K_connected hn)⟩

/-- **The conjecture of the paper is false.** -/
theorem conjecture_false : ¬ ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
    (IsMaximalRouteSystem G (shortestPaths G) ↔ G.IsBipartite) := by
  intro h
  obtain ⟨G, h1, h2, h3⟩ := exists_counterexample 6 le_rfl
  exact h2 ((h 6 G h1).1 h3)

end RouteSystems

#print axioms RouteSystems.conjecture_false
#print axioms RouteSystems.exists_counterexample
#print axioms RouteSystems.Good.maximal
#print axioms RouteSystems.isRouteSystem_shortestPaths
#print axioms RouteSystems.maximal_of_bipartite
#print axioms RouteSystems.triangle_not_maximal
