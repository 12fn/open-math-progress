import Mathlib

/-!
# Graphs with the largest number of edges in their switching class: deleting vertices

Switching a set `U` of vertices of a graph `G` exchanges edges and non-edges between `U` and the other vertices.
`G` is s-maximal (S. Kozerenko, 2015) if no graph that is isomorphic to a switching of `G` has more edges than `G`.

* `orders`: for `n > 0`, an s-maximal graph with `n` vertices such that `G - v` is s-maximal for no vertex `v`
  exists exactly for `n = 7, 9, 11` and `n ≥ 13`.
* `seven`: the complement of the 7-cycle is an example. `odd_family`, `fourteen`, `K16`, `even_family`: the others.
* `many_deletions`: an s-maximal graph with `7 ^ k` vertices from which one has to delete more than 4%
  of the vertices (at least 2 in 49)
  before an s-maximal graph remains.

The statements use only `switch`, `SMaximal`, `del` and notions of Mathlib.
-/

open Finset
namespace SwitchingMaximal

section Definitions
variable {V : Type*}

/-- Seidel switching of the set `U` in `G`: pairs with one vertex in `U` and one outside are reversed. -/
def switch (G : SimpleGraph V) (U : Set V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (G.Adj u v ↔ (u ∈ U ↔ v ∈ U))
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [G.adj_comm]; exact h.2.trans Iff.comm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `G` has the largest number of edges among all graphs that are isomorphic to a switching of `G`. -/
def SMaximal (G : SimpleGraph V) : Prop :=
  ∀ H : SimpleGraph V, (∃ U : Set V, Nonempty (switch G U ≃g H)) → H.edgeSet.ncard ≤ G.edgeSet.ncard

/-- The graph `G - v`. -/
abbrev del (G : SimpleGraph V) (v : V) : SimpleGraph ({v}ᶜ : Set V) := G.induce {v}ᶜ
end Definitions

/-! ## The criterion -/
section Criterion
open Classical
variable {V : Type*}

/-- `1` for an edge, `-1` for a pair that is not an edge, `0` on the diagonal. -/
noncomputable def sg (G : SimpleGraph V) (u v : V) : ℤ := if u = v then 0 else if G.Adj u v then 1 else -1

lemma sg_self (G : SimpleGraph V) (u : V) : sg G u u = 0 := by simp [sg]
lemma sg_comm (G : SimpleGraph V) (u v : V) : sg G u v = sg G v u := by
  simp only [sg, eq_comm (a := u), G.adj_comm u v]
lemma sg_le (G : SimpleGraph V) (u v : V) : sg G u v ≤ 1 := by unfold sg; split_ifs <;> norm_num
lemma sg_odd (G : SimpleGraph V) {u v : V} (h : u ≠ v) : Odd (sg G u v) := by
  unfold sg; rw [if_neg h]; split_ifs <;> decide

/-- Edges minus non-edges between `U` and `A \ U`. -/
noncomputable def cut (G : SimpleGraph V) (A U : Finset V) : ℤ := ∑ u ∈ U, ∑ v ∈ A \ U, sg G u v

lemma sg_switch (G : SimpleGraph V) (U : Finset V) (u v : V) :
    sg (switch G U) u v = (if u ∈ U then -1 else 1) * (if v ∈ U then -1 else 1) * sg G u v := by
  unfold sg switch
  by_cases huv : u = v
  · simp [huv]
  · by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;> by_cases ha : G.Adj u v <;> simp [huv, hu, hv, ha]

variable [Fintype V]

lemma sum_sg (G : SimpleGraph V) :
    ∑ u, ∑ v, sg G u v = 4 * (G.edgeSet.ncard : ℤ) - ∑ u : V, ∑ v : V, (if u = v then (0:ℤ) else 1) := by
  have h : ∀ u v, sg G u v = 2 * (if G.Adj u v then (1:ℤ) else 0) - (if u = v then (0:ℤ) else 1) := by
    intro u v; unfold sg
    by_cases huv : u = v
    · subst huv; simp
    · by_cases ha : G.Adj u v <;> simp [huv, ha]
  have h2 : ∑ u : V, ∑ v : V, (if G.Adj u v then (1:ℤ) else 0) = 2 * (G.edgeSet.ncard : ℤ) := by
    have := G.sum_degrees_eq_twice_card_edges
    rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.edgeFinset]
    have h3 : ∀ u, ∑ v : V, (if G.Adj u v then (1:ℤ) else 0) = (G.degree u : ℤ) := by
      intro u; rw [Finset.sum_boole, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
    simp_rw [h3]; exact_mod_cast this
  simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, h2]; ring

lemma edges_switch (G : SimpleGraph V) (U : Finset V) :
    (G.edgeSet.ncard : ℤ) - ((switch G U).edgeSet.ncard : ℤ) = cut G univ U := by
  have h1 := sum_sg G
  have h2 := sum_sg (switch G U)
  have h3 : ∑ u, ∑ v, sg G u v - ∑ u, ∑ v, sg (switch G U) u v = 4 * cut G univ U := by
    have e : ∀ u v, sg G u v - sg (switch G U) u v =
        2 * (if u ∈ U then (if v ∈ univ \ U then sg G u v else 0) else 0) +
        2 * (if v ∈ U then (if u ∈ univ \ U then sg G u v else 0) else 0) := by
      intro u v; rw [sg_switch]
      by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;> simp [hu, hv] <;> ring
    have c1 : ∑ u, ∑ v, (if u ∈ U then (if v ∈ univ \ U then sg G u v else 0) else 0) = cut G univ U := by
      unfold cut
      rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ U)]
      rw [Finset.sum_eq_zero (s := univ.filter (¬ · ∈ U))]
      · rw [add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
        refine Finset.sum_congr rfl fun u hu => ?_
        simp only [hu, if_true]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      · intro u hu; simp [(Finset.mem_filter.1 hu).2]
    have c2 : ∑ u, ∑ v, (if v ∈ U then (if u ∈ univ \ U then sg G u v else 0) else 0) = cut G univ U := by
      rw [Finset.sum_comm, ← c1]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [sg_comm]
    simp_rw [← Finset.sum_sub_distrib, e, Finset.sum_add_distrib, ← Finset.mul_sum, c1, c2]; ring
  linarith

/-- The criterion: every set `U` has at least as many edges as non-edges to the other vertices. -/
lemma smax_iff (G : SimpleGraph V) : SMaximal G ↔ ∀ U : Finset V, 0 ≤ cut G univ U := by
  constructor
  · intro h U
    have := h (switch G U) ⟨U, ⟨SimpleGraph.Iso.refl⟩⟩
    rw [← edges_switch]; omega
  · rintro h H ⟨U, ⟨f⟩⟩
    have h1 := h U.toFinset
    rw [← edges_switch, Set.coe_toFinset] at h1
    have h2 : H.edgeSet.ncard = (switch G U).edgeSet.ncard := (Set.ncard_congr' f.mapEdgeSet).symm
    omega

omit [Fintype V] in
/-- The criterion for the graph on a subset `A` of the vertices. -/
lemma smax_induce_iff (G : SimpleGraph V) (A : Finset V) :
    SMaximal (G.induce (A : Set V)) ↔ ∀ U ⊆ A, 0 ≤ cut G A U := by
  have key : ∀ T : Finset (A : Set V),
      cut (G.induce (A : Set V)) univ T = cut G A (T.map (Function.Embedding.subtype _)) := by
    intro T; unfold cut
    rw [Finset.sum_map]
    have h : A \ T.map (Function.Embedding.subtype _) = (univ \ T).map (Function.Embedding.subtype _) := by
      ext x; simp only [mem_sdiff, mem_map, Function.Embedding.coe_subtype, mem_univ, true_and]
      constructor
      · rintro ⟨hx, h⟩; exact ⟨⟨x, hx⟩, fun h' => h ⟨_, h', rfl⟩, rfl⟩
      · rintro ⟨y, hy, rfl⟩; refine ⟨y.2, ?_⟩; rintro ⟨z, hz, h⟩; rw [Subtype.ext h] at hz; exact hy hz
    rw [h]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_map]
    refine Finset.sum_congr (by ext; simp) fun v _ => ?_
    by_cases huv : u = v <;> by_cases ha : G.Adj u v <;> simp [sg, huv, ha]
  rw [smax_iff]
  constructor
  · intro h U hU
    have := h (univ.filter fun x : (A : Set V) => (x : V) ∈ U)
    rw [key] at this
    convert this using 2
    ext x; simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
    exact ⟨fun hx => ⟨⟨x, hU hx⟩, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
  · intro h T; rw [key]; apply h
    intro x hx; obtain ⟨y, _, rfl⟩ := Finset.mem_map.1 hx; exact y.2

lemma cut_erase (G : SimpleGraph V) {v : V} {U : Finset V} (hv : v ∉ U) :
    cut G (univ.erase v) U = cut G univ U - ∑ u ∈ U, sg G v u := by
  unfold cut; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have : univ \ U = insert v (univ.erase v \ U) := by
    ext x; by_cases hx : x = v <;> simp [hx, hv]
  rw [this, Finset.sum_insert (by simp), sg_comm G v u]; ring

lemma del_iff (G : SimpleGraph V) (v : V) :
    SMaximal (del G v) ↔ ∀ U : Finset V, v ∉ U → 0 ≤ cut G univ U - ∑ u ∈ U, sg G v u := by
  have e : ({v}ᶜ : Set V) = ((univ.erase v : Finset V) : Set V) := by ext x; simp
  unfold del; rw [e, smax_induce_iff]
  constructor
  · intro h U hv; rw [← cut_erase G hv]; exact h U fun x hx => by
      simp only [mem_erase, mem_univ, and_true]; rintro rfl; exact hv hx
  · intro h U hU
    have hv : v ∉ U := fun h' => by simpa using hU h'
    rw [cut_erase G hv]; exact h U hv

/-! ## Small orders -/

lemma cut_univ_eq (G : SimpleGraph V) (U : Finset V) :
    cut G univ U = ∑ u ∈ U, ∑ v, sg G u v - ∑ u ∈ U, ∑ v ∈ U, sg G u v := by
  unfold cut; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_sdiff (subset_univ U)]; ring

omit [Fintype V] in
lemma cut_compl (G : SimpleGraph V) (A U : Finset V) (h : U ⊆ A) : cut G A (A \ U) = cut G A U := by
  unfold cut; rw [Finset.sdiff_sdiff_eq_self h, Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => sg_comm G v u

lemma cut_insert (G : SimpleGraph V) {v : V} {U : Finset V} (hv : v ∉ U) :
    cut G univ (insert v U) = cut G univ U + ∑ u, sg G v u - 2 * ∑ u ∈ U, sg G v u := by
  rw [cut_univ_eq, cut_univ_eq, Finset.sum_insert hv, Finset.sum_insert hv, Finset.sum_insert hv, sg_self]
  have : ∑ u ∈ U, ∑ w ∈ insert v U, sg G u w = ∑ u ∈ U, sg G v u + ∑ u ∈ U, ∑ w ∈ U, sg G u w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by rw [Finset.sum_insert hv, sg_comm G u v]
  rw [this]; ring

lemma sum_mod_two {ι : Type*} (s : Finset ι) (f : ι → ℤ) (h : ∀ i ∈ s, Odd (f i)) :
    (∑ i ∈ s, f i) % 2 = (#s : ℤ) % 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := ih fun i hi => h i (mem_insert_of_mem hi)
    have h2 := Int.odd_iff.1 (h a (mem_insert_self _ _))
    push_cast; omega

/-- If the deletion of every vertex fails, then every vertex has a large degree. -/
lemma degree_bound (G : SimpleGraph V) (hG : SMaximal G) (h : ∀ v, ¬ SMaximal (del G v)) (v : V) :
    2 ≤ ∑ u, sg G v u ∧ (Even (Fintype.card V) → 5 ≤ ∑ u, sg G v u) := by
  have h1 := h v
  rw [del_iff] at h1; push Not at h1
  obtain ⟨U, hv, hU⟩ := h1
  have h2 := (smax_iff G).1 hG U
  have h3 := (smax_iff G).1 hG (insert v U)
  rw [cut_insert G hv] at h3
  refine ⟨by omega, fun he => ?_⟩
  have p1 : (∑ u, sg G v u) % 2 = ((Fintype.card V : ℤ) - 1) % 2 := by
    rw [← Finset.add_sum_erase _ _ (mem_univ v), sg_self, zero_add,
      sum_mod_two _ _ fun u hu => sg_odd G (ne_of_mem_erase hu).symm, Finset.card_erase_of_mem (mem_univ v),
      Finset.card_univ]
    have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
    omega
  have p2 : (cut G (univ.erase v) U) % 2 = 0 := by
    have hs : U ⊆ univ.erase v := fun x hx => by
      simp only [mem_erase, mem_univ, and_true]; rintro rfl; exact hv hx
    unfold cut; rw [← Finset.sum_product', sum_mod_two, Finset.card_product, Finset.card_sdiff_of_subset hs,
      Finset.card_erase_of_mem (mem_univ v), Finset.card_univ]
    · have h5 := Finset.card_le_card hs
      rw [Finset.card_erase_of_mem (mem_univ v), Finset.card_univ] at h5
      have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
      have h6 : Even (#U * (Fintype.card V - 1 - #U)) := by
        rw [Nat.even_mul]
        rcases Nat.even_or_odd #U with h7 | h7
        · exact Or.inl h7
        · right; rw [Nat.even_iff] at *; rw [Nat.odd_iff] at h7; omega
      obtain ⟨r, hr⟩ := h6
      rw [hr]; push_cast; omega
    · rintro ⟨a, b⟩ hab
      rw [mem_product, mem_sdiff] at hab
      exact sg_odd G fun h => hab.2.2 (h ▸ hab.1)
  rw [cut_erase G hv] at p2
  have he' : ((Fintype.card V : ℤ)) % 2 = 0 := by exact_mod_cast Nat.even_iff.1 he
  omega

/-- With at most `2 k + 1` vertices left after the deletion and all degrees large, a deletion works. -/
lemma small_aux (G : SimpleGraph V) (v : V) (k : ℕ) (hk : ∀ u, (k : ℤ) ≤ ∑ w, sg G u w)
    (hn : Fintype.card V ≤ 2 * k + 2) : SMaximal (del G v) := by
  have e : ({v}ᶜ : Set V) = ((univ.erase v : Finset V) : Set V) := by ext x; simp
  unfold del; rw [e, smax_induce_iff]
  have main : ∀ U ⊆ univ.erase v, #U ≤ k → 0 ≤ cut G (univ.erase v) U := by
    intro U hU hc
    have hv : v ∉ U := fun h' => by simpa using hU h'
    rw [cut_erase G hv, cut_univ_eq, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun u hu => ?_
    have h1 := hk u
    have h2 : ∑ w ∈ U, sg G u w ≤ (#U : ℤ) - 1 := by
      rw [← Finset.add_sum_erase _ _ hu, sg_self, zero_add]
      refine (Finset.sum_le_card_nsmul _ _ 1 fun w _ => sg_le G u w).trans ?_
      rw [Finset.card_erase_of_mem hu]
      have := Finset.card_pos.2 ⟨u, hu⟩
      simp only [nsmul_eq_mul, mul_one]; omega
    have h3 := sg_le G v u
    have h4 : (#U : ℤ) ≤ k := by exact_mod_cast hc
    linarith
  intro U hU
  by_cases hc : #U ≤ k
  · exact main U hU hc
  · rw [← cut_compl G _ U hU]
    refine main _ sdiff_subset ?_
    rw [Finset.card_sdiff_of_subset hU, Finset.card_erase_of_mem (mem_univ v), Finset.card_univ]
    omega

/-- No example with 1 to 6, 8, 10 or 12 vertices. -/
theorem small_orders (G : SimpleGraph V) (hG : SMaximal G) (h : ∀ v, ¬ SMaximal (del G v)) [Nonempty V] :
    Fintype.card V = 7 ∨ Fintype.card V = 9 ∨ Fintype.card V = 11 ∨ 13 ≤ Fintype.card V := by
  by_contra hc
  obtain ⟨v⟩ := ‹Nonempty V›
  have h1 := degree_bound G hG h
  rcases Nat.even_or_odd (Fintype.card V) with he | ho
  · exact h v (small_aux G v 5 (fun u => (h1 u).2 he) (by omega))
  · rw [Nat.odd_iff] at ho
    exact h v (small_aux G v 2 (fun u => (h1 u).1) (by omega))

end Criterion

/-! ## Adding pairs -/
section Pairs
open Classical

lemma sg_eq {V : Type*} (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (u v : V) :
    sg G u v = if u = v then 0 else if G.Adj u v then 1 else -1 := by
  unfold sg; congr

lemma cut_eq {V : Type*} (G : SimpleGraph V) [DecidableEq V] (A U : Finset V) :
    cut G A U = ∑ u ∈ U, ∑ v ∈ A \ U, sg G u v := by
  unfold cut
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr (by ext; simp) fun _ _ => rfl

/-- `1` for `true`, `-1` for `false`. -/
def eps (b : Bool) : ℤ := if b then 1 else -1

/-- The graph `G₀` together with `m` pairs `(j, true), (j, false)`. All `2 m` further vertices are adjacent to each
other. A vertex `b` of `G₀` with `t b = 1` is adjacent to all of them; the other vertices `b` are adjacent
to one vertex of each pair, given by the sign `s b`. -/
def ext {B : Type*} (G₀ : SimpleGraph B) (t s : B → ℤ) (m : ℕ) : SimpleGraph (B ⊕ Fin m × Bool) where
  Adj x y := match x, y with
    | .inl a, .inl b => G₀.Adj a b
    | .inl b, .inr p => t b = 1 ∨ s b = eps p.2
    | .inr p, .inl b => t b = 1 ∨ s b = eps p.2
    | .inr p, .inr q => p ≠ q
  symm := ⟨by rintro (a | p) (b | q) h <;> simp only at h ⊢ <;> first | exact h.symm | exact h⟩
  loopless := ⟨by rintro (a | p) h <;> simp at h⟩

variable {B : Type*} [Fintype B] (G₀ : SimpleGraph B) (t s : B → ℤ) (m : ℕ)

/-- What the signs have to satisfy. -/
def Signs : Prop := ∀ b, (t b = 1 ∧ s b = 0) ∨ (t b = 0 ∧ (s b = 1 ∨ s b = -1))

omit [Fintype B] in
lemma sg_ext_ll (a b : B) : sg (ext G₀ t s m) (.inl a) (.inl b) = sg G₀ a b := by
  unfold sg ext; simp only [Sum.inl.injEq]

omit [Fintype B] in
lemma sg_ext_lr (h : Signs t s) (b : B) (p : Fin m × Bool) :
    sg (ext G₀ t s m) (.inl b) (.inr p) = t b + eps p.2 * s b := by
  obtain ⟨j, σ⟩ := p
  unfold sg ext; simp only [reduceCtorEq, if_false]
  rcases h b with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩ <;> cases σ <;> simp [h1, h2, eps]

omit [Fintype B] in
lemma sg_ext_rr (p q : Fin m × Bool) : sg (ext G₀ t s m) (.inr p) (.inr q) = if p = q then 0 else 1 := by
  unfold sg ext; by_cases h : p = q <;> simp [h]

lemma sum_eps : ∑ p : Fin m × Bool, eps p.2 = 0 := by
  rw [Fintype.sum_prod_type]; simp [eps]

lemma cut_ext (h : Signs t s) (hs : ∑ b, s b = 0) (A : Finset B) (Q : Finset (Fin m × Bool)) :
    cut (ext G₀ t s m) univ (A.disjSum Q) = cut G₀ univ A + (∑ b ∈ A, t b) * (2 * m - #Q)
      + #Q * (∑ b, t b - ∑ b ∈ A, t b) + #Q * (2 * m - #Q) - 2 * (∑ p ∈ Q, eps p.2) * ∑ b ∈ A, s b := by
  have hc : (univ : Finset (B ⊕ Fin m × Bool)) \ A.disjSum Q = (univ \ A).disjSum (univ \ Q) := by
    ext (x | x) <;> simp
  have n1 : (#(univ \ Q) : ℤ) = 2 * m - #Q := by
    rw [Finset.cast_card_sdiff (subset_univ Q)]; simp [mul_comm]
  have e1 : ∑ p ∈ univ \ Q, eps p.2 = - ∑ p ∈ Q, eps p.2 := by
    have := Finset.sum_sdiff (f := fun p : Fin m × Bool => eps p.2) (subset_univ Q)
    rw [sum_eps] at this; linarith
  have t1 : ∑ b ∈ univ \ A, t b = ∑ b, t b - ∑ b ∈ A, t b := by
    rw [← Finset.sum_sdiff (subset_univ A)]; ring
  have s1 : ∑ b ∈ univ \ A, s b = - ∑ b ∈ A, s b := by
    have := Finset.sum_sdiff (f := s) (subset_univ A); linarith
  have x : ∀ (A' : Finset B) (Q' : Finset (Fin m × Bool)), ∑ b ∈ A', ∑ p ∈ Q', (t b + eps p.2 * s b)
      = (∑ b ∈ A', t b) * #Q' + (∑ p ∈ Q', eps p.2) * ∑ b ∈ A', s b := by
    intro A' Q'
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.mul_sum]; ring
  rw [cut_eq, cut_eq, hc, Finset.sum_disjSum]
  simp_rw [Finset.sum_disjSum, sg_ext_ll, sg_ext_lr G₀ t s m h, sg_comm _ (Sum.inr _) (Sum.inl _),
    sg_ext_lr G₀ t s m h, Finset.sum_add_distrib]
  have r : ∑ p ∈ Q, ∑ q ∈ univ \ Q, sg (ext G₀ t s m) (.inr p) (.inr q) = #Q * (2 * m - #Q) := by
    rw [← n1]
    have : ∀ p ∈ Q, ∑ q ∈ univ \ Q, sg (ext G₀ t s m) (.inr p) (.inr q) = #(univ \ Q) := by
      intro p hp
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ))]
      · simp
      · intro q hq; rw [sg_ext_rr, if_neg]; rintro rfl; exact (mem_sdiff.1 hq).2 hp
    rw [Finset.sum_congr rfl this]; simp
  rw [r]
  have x1 := x A (univ \ Q)
  have x2 := x (univ \ A) Q
  rw [Finset.sum_comm] at x2
  simp_rw [Finset.sum_add_distrib] at x1 x2
  rw [n1, e1] at x1; rw [t1, s1] at x2
  rw [t1]
  linear_combination x1 + x2

lemma eps_bound (Q : Finset (Fin m × Bool)) :
    |∑ p ∈ Q, eps p.2| ≤ #Q ∧ |∑ p ∈ Q, eps p.2| ≤ 2 * m - #Q := by
  have b : ∀ Q : Finset (Fin m × Bool), |∑ p ∈ Q, eps p.2| ≤ #Q := by
    intro Q; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ b, |eps b| = 1 := by decide
    simp [this]
  refine ⟨b Q, ?_⟩
  have h1 := b (univ \ Q)
  have := Finset.sum_sdiff (f := fun p : Fin m × Bool => eps p.2) (subset_univ Q)
  rw [sum_eps] at this
  rw [Finset.cast_card_sdiff (subset_univ Q), eq_neg_of_add_eq_zero_left this, abs_neg] at h1
  simpa [mul_comm] using h1

lemma arith_one {b T C m d l z : ℤ} (hd : 0 ≤ d) (d1 : d ≤ C) (d2 : d ≤ 2 * m - C) (hz : z ≤ d * l)
    (hT : T = 0 ∨ T = 1) (hb : l * (l - 1) ≤ b) :
    0 ≤ b + T * (2 * m - C) + C * (1 - T) + C * (2 * m - C) - 2 * z := by
  have h1 : d * d ≤ C * (2 * m - C) := mul_le_mul d1 d2 hd (hd.trans d1)
  have h2 : d ≤ T * (2 * m - C) + C * (1 - T) := by rcases hT with rfl | rfl <;> linarith
  have h3 : 0 ≤ (d - l) * (d - l + 1) := by
    rcases le_or_gt l d with h | h
    · exact mul_nonneg (by linarith) (by linarith)
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  nlinarith

lemma arith_two {b T C m d l z : ℤ} (hd : 0 ≤ d) (hl : 0 ≤ l) (d1 : d ≤ C) (d2 : d ≤ 2 * m - C) (hz : z ≤ d * l)
    (hm : 2 ≤ m) (hT : T = 0 ∨ T = 1 ∨ T = 2) (h0 : 0 ≤ b) (hb : 3 ≤ l → (l - 1) ^ 2 ≤ b) :
    0 ≤ b + T * (2 * m - C) + C * (2 - T) + C * (2 * m - C) - 2 * z := by
  have h1 : d * d ≤ C * (2 * m - C) := mul_le_mul d1 d2 hd (hd.trans d1)
  have h2 : 2 * d ≤ T * (2 * m - C) + C * (2 - T) := by rcases hT with rfl | rfl | rfl <;> linarith
  rcases le_or_gt 3 l with h | h
  · nlinarith [hb h, sq_nonneg (d + 1 - l)]
  · have hl' : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    have hd' : d = 0 ∨ d = 1 ∨ 2 ≤ d := by omega
    rcases hd' with rfl | rfl | hd'
    · nlinarith
    · have : 3 ≤ C * (2 * m - C) := by nlinarith
      rcases hl' with rfl | rfl | rfl <;> linarith
    · rcases hl' with rfl | rfl | rfl <;> nlinarith

/-- The condition on the base graph for `w = ∑ t = 1` and for `w = 2`. -/
lemma smax_ext (h : Signs t s) (hs : ∑ b, s b = 0)
    (hb : (∑ b, t b = 1 ∧ ∀ A : Finset B, |∑ b ∈ A, s b| * (|∑ b ∈ A, s b| - 1) ≤ cut G₀ univ A) ∨
      (∑ b, t b = 2 ∧ 2 ≤ m ∧ ∀ A : Finset B, 0 ≤ cut G₀ univ A ∧
        (3 ≤ |∑ b ∈ A, s b| → (|∑ b ∈ A, s b| - 1) ^ 2 ≤ cut G₀ univ A))) :
    SMaximal (ext G₀ t s m) := by
  rw [smax_iff]; intro U
  rw [← Finset.toLeft_disjSum_toRight (u := U)]
  generalize U.toLeft = A; generalize U.toRight = Q
  rw [cut_ext G₀ t s m h hs]
  obtain ⟨d1, d2⟩ := eps_bound m Q
  have hT0 : 0 ≤ ∑ b ∈ A, t b := Finset.sum_nonneg fun b _ => by rcases h b with h | h <;> omega
  have hT1 : ∑ b ∈ A, t b ≤ ∑ b, t b := Finset.sum_le_univ_sum_of_nonneg fun b => by rcases h b with h | h <;> omega
  have hx : (∑ p ∈ Q, eps p.2) * ∑ b ∈ A, s b ≤ |∑ p ∈ Q, eps p.2| * |∑ b ∈ A, s b| := by
    rw [← abs_mul]; exact le_abs_self _
  have hl : 0 ≤ |∑ b ∈ A, s b| := abs_nonneg _
  have hd : 0 ≤ |∑ p ∈ Q, eps p.2| := abs_nonneg _
  rw [mul_assoc 2]
  rcases hb with ⟨hw, hb⟩ | ⟨hw, hm, hb⟩
  · rw [hw] at hT1 ⊢
    exact arith_one hd d1 d2 hx (by omega) (hb A)
  · rw [hw] at hT1 ⊢
    exact arith_two hd hl d1 d2 hx (by exact_mod_cast hm) (by omega) (hb A).1 (hb A).2

/-- Deleting a vertex of the base graph fails, if it fails there with a set on which `t` is `0`. -/
lemma not_del_inl (h : Signs t s) (hs : ∑ b, s b = 0) (b : B) (A : Finset B) (hA : ∀ a ∈ A, t a = 0) (hb : b ∉ A)
    (hc : cut G₀ univ A < ∑ a ∈ A, sg G₀ b a) : ¬ SMaximal (del (ext G₀ t s m) (.inl b)) := by
  rw [del_iff]; push Not
  refine ⟨A.disjSum ∅, by simpa using hb, ?_⟩
  rw [cut_ext G₀ t s m h hs, Finset.sum_disjSum, Finset.sum_eq_zero hA]
  simp_rw [sg_ext_ll]; simp; exact hc

/-- Deleting a vertex of a pair fails, if there is a suitable set in the base graph. -/
lemma not_del_inr (h : Signs t s) (hs : ∑ b, s b = 0) (p : Fin m × Bool) (A : Finset B) (hA : ∀ a ∈ A, t a = 0)
    (hc : cut G₀ univ A < eps p.2 * ∑ a ∈ A, s a) : ¬ SMaximal (del (ext G₀ t s m) (.inr p)) := by
  rw [del_iff]; push Not
  refine ⟨A.disjSum ∅, by simp, ?_⟩
  rw [cut_ext G₀ t s m h hs, Finset.sum_disjSum, Finset.sum_eq_zero hA]
  simp_rw [sg_comm _ (Sum.inr p) (Sum.inl _), sg_ext_lr G₀ t s m h, Finset.sum_add_distrib, Finset.sum_eq_zero hA,
    ← Finset.mul_sum]
  simp; exact hc
end Pairs

/-! ## The base graphs -/
section Bases

/-- The complement of the 7-cycle with every vertex replaced by `t` adjacent vertices; the vertex `u` belongs
to the class `u / t`. -/
def C7bar (t : ℕ) : SimpleGraph (Fin (7 * t)) where
  Adj u v := u ≠ v ∧ (u.val / t + 1) % 7 ≠ v.val / t ∧ (v.val / t + 1) % 7 ≠ u.val / t
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (t : ℕ) : DecidableRel (C7bar t).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (u.val / t + 1) % 7 ≠ v.val / t ∧ (v.val / t + 1) % 7 ≠ u.val / t))

/-- The complement of the circulant graph with 16 vertices and differences 1, 3 and 8. -/
def K16 : SimpleGraph (Fin 16) where
  Adj u v := u ≠ v ∧ ¬ ((v - u).val ∈ [1, 3, 8, 13, 15])
  symm := ⟨by decide⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel K16.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ¬ ((v - u).val ∈ [1, 3, 8, 13, 15])))

lemma cut_dec {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    cut G univ U = ∑ u ∈ U, ∑ v ∈ univ \ U, if u = v then 0 else if G.Adj u v then 1 else -1 := by
  rw [cut_eq]; simp_rw [sg_eq]

lemma cut_chi {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    cut G univ U = ∑ u, ∑ v, (if u ∈ U then 1 else 0) * (1 - if v ∈ U then 1 else 0) *
      (if u = v then 0 else if G.Adj u v then 1 else -1) := by
  rw [cut_dec, ← Finset.sum_filter_add_sum_filter_not univ (· ∈ U), Finset.sum_eq_zero (s := univ.filter (¬ · ∈ U)),
    add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  · refine Finset.sum_congr rfl fun u hu => ?_
    rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ U), Finset.sum_eq_zero (s := univ.filter (· ∈ U)), zero_add]
    · refine Finset.sum_congr (by ext; simp) fun v hv => ?_
      simp [hu, (Finset.mem_filter.1 hv).2]
    · intro v hv; simp [(Finset.mem_filter.1 hv).2]
  · intro u hu; simp [(Finset.mem_filter.1 hu).2]

/-- The marks `t` for the odd orders: vertex 0 is joined to all pairs, 1, 2, 3 have sign `+`, 4, 5, 6 have sign `-`. -/
def t1 (b : Fin 7) : ℤ := ![1, 0, 0, 0, 0, 0, 0] b
/-- The signs `s` for the odd orders. -/
def s1 (b : Fin 7) : ℤ := ![0, 1, 1, 1, -1, -1, -1] b

lemma base1 : ∀ A : Finset (Fin 7), |∑ b ∈ A, s1 b| * (|∑ b ∈ A, s1 b| - 1) ≤ cut (C7bar 1) univ A := by
  simp_rw [cut_dec]; decide +kernel

/-- The marks `t` for the even orders: the vertices 0 and 1 are joined to all pairs. -/
def t2 (b : Fin 14) : ℤ := ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] b
/-- The signs `s` for the even orders. -/
def s2 (b : Fin 14) : ℤ := ![0, 0, 1, 1, 1, 1, 1, -1, 1, -1, -1, -1, -1, -1] b

/-- `cut` for `C7bar 2` in terms of the numbers of chosen vertices in the seven classes. -/
def f2 (c0 c1 c2 c3 c4 c5 c6 : ℤ) : ℤ :=
  (c0 + c1 + c2 + c3 + c4 + c5 + c6) * (14 - (c0 + c1 + c2 + c3 + c4 + c5 + c6))
  - 4 * (c0 * (1 - c1) + c1 + c1 * (1 - c2) + c2 + c2 * (1 - c3) + c3 + c3 * (1 - c4) + c4
    + c4 * (1 - c5) + c5 + c5 * (1 - c6) + c6 + c6 * (1 - c0) + c0)

/-- The class numbers and the sign sum for 14 truth values. -/
def g2 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : Bool) : ℤ × ℤ :=
  (f2 (x0.toNat + x1.toNat) (x2.toNat + x3.toNat) (x4.toNat + x5.toNat) (x6.toNat + x7.toNat)
      (x8.toNat + x9.toNat) (x10.toNat + x11.toNat) (x12.toNat + x13.toNat),
    x2.toNat + x3.toNat + x4.toNat + x5.toNat + x6.toNat - x7.toNat + x8.toNat
      - x9.toNat - x10.toNat - x11.toNat - x12.toNat - x13.toNat)

/-- The table of `sg (C7bar 2)`. -/
def MM (u v : Fin 14) : ℤ := (!![0, 1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1; 1, 0, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1; -1, -1, 0, 1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1; -1, -1, 1, 0, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1; 1, 1, -1, -1, 0, 1, -1, -1, 1, 1, 1, 1, 1, 1; 1, 1, -1, -1, 1, 0, -1, -1, 1, 1, 1, 1, 1, 1; 1, 1, 1, 1, -1, -1, 0, 1, -1, -1, 1, 1, 1, 1; 1, 1, 1, 1, -1, -1, 1, 0, -1, -1, 1, 1, 1, 1; 1, 1, 1, 1, 1, 1, -1, -1, 0, 1, -1, -1, 1, 1; 1, 1, 1, 1, 1, 1, -1, -1, 1, 0, -1, -1, 1, 1; 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, 0, 1, -1, -1; 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, 1, 0, -1, -1; -1, -1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, 0, 1; -1, -1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, 1, 0] : Matrix (Fin 14) (Fin 14) ℤ) u v

lemma cut_two (A : Finset (Fin 14)) : ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : Bool,
    (cut (C7bar 2) univ A, ∑ b ∈ A, s2 b) = g2 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 := by
  refine ⟨decide (0 ∈ A), decide (1 ∈ A), decide (2 ∈ A), decide (3 ∈ A), decide (4 ∈ A), decide (5 ∈ A), decide (6 ∈ A), decide (7 ∈ A), decide (8 ∈ A), decide (9 ∈ A), decide (10 ∈ A), decide (11 ∈ A), decide (12 ∈ A), decide (13 ∈ A), ?_⟩
  have h : ∀ i, (if i ∈ A then (1 : ℤ) else 0) = ((decide (i ∈ A)).toNat : ℤ) := by
    intro i; by_cases h : i ∈ A <;> simp [h]
  have h2 : ∀ i, ((decide (i ∈ A)).toNat : ℤ) * ((decide (i ∈ A)).toNat : ℤ) = ((decide (i ∈ A)).toNat : ℤ) := by
    intro i; by_cases h : i ∈ A <;> simp [h]
  have h3 : ∑ b ∈ A, s2 b = ∑ b, (if b ∈ A then (1 : ℤ) else 0) * s2 b := by simp
  rw [h3, cut_chi]; simp_rw [h]; unfold g2 f2
  obtain ⟨y, hy⟩ : ∃ y : Fin 14 → ℤ, ∀ i, ((decide (i ∈ A)).toNat : ℤ) = y i := ⟨_, fun _ => rfl⟩
  simp_rw [hy] at *
  refine Prod.ext ?_ ?_
  · have hM : ∀ u v : Fin 14, (if u = v then (0 : ℤ) else if (C7bar 2).Adj u v then 1 else -1) = MM u v := by
      decide +kernel
    simp only [hM, Fin.sum_univ_succ, Fin.sum_univ_zero, MM]
    simp
    linear_combination h2 0 + h2 1 + h2 2 + h2 3 + h2 4 + h2 5 + h2 6 + h2 7 + h2 8 + h2 9 + h2 10 + h2 11 + h2 12 + h2 13
  · simp [Fin.sum_univ_succ, s2]
    ring

lemma table2 : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : Bool, 0 ≤ (g2 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13).1 ∧
    (3 ≤ |(g2 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13).2| → (|(g2 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13).2| - 1) ^ 2 ≤ (g2 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13).1) := by
  decide +kernel

/-- For the graph with 16 vertices: twice the number of non-edges between a set and the rest is at most the
number of pairs. -/
def g16 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : Bool) : Bool :=
  let k := x0.toNat + x1.toNat + x2.toNat + x3.toNat + x4.toNat + x5.toNat + x6.toNat + x7.toNat + x8.toNat + x9.toNat + x10.toNat + x11.toNat + x12.toNat + x13.toNat + x14.toNat + x15.toNat
  Nat.ble (2 * ((xor x0 x1).toNat + (xor x1 x2).toNat + (xor x0 x3).toNat + (xor x2 x3).toNat + (xor x1 x4).toNat + (xor x3 x4).toNat + (xor x2 x5).toNat + (xor x4 x5).toNat + (xor x3 x6).toNat + (xor x5 x6).toNat + (xor x4 x7).toNat + (xor x6 x7).toNat + (xor x0 x8).toNat + (xor x5 x8).toNat + (xor x7 x8).toNat + (xor x1 x9).toNat + (xor x6 x9).toNat + (xor x8 x9).toNat + (xor x2 x10).toNat + (xor x7 x10).toNat + (xor x9 x10).toNat + (xor x3 x11).toNat + (xor x8 x11).toNat + (xor x10 x11).toNat + (xor x4 x12).toNat + (xor x9 x12).toNat + (xor x11 x12).toNat + (xor x0 x13).toNat + (xor x5 x13).toNat + (xor x10 x13).toNat + (xor x12 x13).toNat + (xor x1 x14).toNat + (xor x6 x14).toNat + (xor x11 x14).toNat + (xor x13 x14).toNat + (xor x0 x15).toNat + (xor x2 x15).toNat + (xor x7 x15).toNat + (xor x12 x15).toNat + (xor x14 x15).toNat)) (k * (16 - k))

lemma table16 : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : Bool, g16 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 = true := by
  decide +kernel

/-- The table of `sg K16`. -/
def NN (u v : Fin 16) : ℤ := (!![0, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, 1, 1, -1, 1, -1; -1, 0, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, 1, 1, -1, 1; 1, -1, 0, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, 1, 1, -1; -1, 1, -1, 0, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, 1, 1; 1, -1, 1, -1, 0, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, 1; 1, 1, -1, 1, -1, 0, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1; 1, 1, 1, -1, 1, -1, 0, -1, 1, -1, 1, 1, 1, 1, -1, 1; 1, 1, 1, 1, -1, 1, -1, 0, -1, 1, -1, 1, 1, 1, 1, -1; -1, 1, 1, 1, 1, -1, 1, -1, 0, -1, 1, -1, 1, 1, 1, 1; 1, -1, 1, 1, 1, 1, -1, 1, -1, 0, -1, 1, -1, 1, 1, 1; 1, 1, -1, 1, 1, 1, 1, -1, 1, -1, 0, -1, 1, -1, 1, 1; 1, 1, 1, -1, 1, 1, 1, 1, -1, 1, -1, 0, -1, 1, -1, 1; 1, 1, 1, 1, -1, 1, 1, 1, 1, -1, 1, -1, 0, -1, 1, -1; -1, 1, 1, 1, 1, -1, 1, 1, 1, 1, -1, 1, -1, 0, -1, 1; 1, -1, 1, 1, 1, 1, -1, 1, 1, 1, 1, -1, 1, -1, 0, -1; -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, 1, 1, -1, 1, -1, 0] : Matrix (Fin 16) (Fin 16) ℤ) u v

lemma smax16 : SMaximal K16 := by
  rw [smax_iff]; intro A
  have h0 := Nat.le_of_ble_eq_true (table16 (decide (0 ∈ A)) (decide (1 ∈ A)) (decide (2 ∈ A)) (decide (3 ∈ A)) (decide (4 ∈ A)) (decide (5 ∈ A)) (decide (6 ∈ A)) (decide (7 ∈ A)) (decide (8 ∈ A)) (decide (9 ∈ A)) (decide (10 ∈ A)) (decide (11 ∈ A)) (decide (12 ∈ A)) (decide (13 ∈ A)) (decide (14 ∈ A)) (decide (15 ∈ A)))
  have hk : (decide ((0 : Fin 16) ∈ A)).toNat + (decide (1 ∈ A)).toNat + (decide (2 ∈ A)).toNat + (decide (3 ∈ A)).toNat + (decide (4 ∈ A)).toNat + (decide (5 ∈ A)).toNat + (decide (6 ∈ A)).toNat + (decide (7 ∈ A)).toNat + (decide (8 ∈ A)).toNat + (decide (9 ∈ A)).toNat + (decide (10 ∈ A)).toNat + (decide (11 ∈ A)).toNat + (decide (12 ∈ A)).toNat + (decide (13 ∈ A)).toNat + (decide (14 ∈ A)).toNat + (decide (15 ∈ A)).toNat ≤ 16 := by
    have := fun i => Bool.toNat_le (decide (i ∈ A))
    linarith [this 0, this 1, this 2, this 3, this 4, this 5, this 6, this 7, this 8, this 9, this 10, this 11, this 12, this 13, this 14, this 15]
  zify [hk] at h0
  have h : ∀ i, (if i ∈ A then (1 : ℤ) else 0) = ((decide (i ∈ A)).toNat : ℤ) := by
    intro i; by_cases h : i ∈ A <;> simp [h]
  have h2 : ∀ i, ((decide (i ∈ A)).toNat : ℤ) * ((decide (i ∈ A)).toNat : ℤ) = ((decide (i ∈ A)).toNat : ℤ) := by
    intro i; by_cases h : i ∈ A <;> simp [h]
  have hx : ∀ a b : Bool, ((a ^^ b).toNat : ℤ) = a.toNat + b.toNat - 2 * a.toNat * b.toNat := by decide
  have hM : ∀ u v : Fin 16, (if u = v then (0 : ℤ) else if K16.Adj u v then 1 else -1) = NN u v := by
    decide +kernel
  rw [cut_chi]; simp_rw [h]; simp only [hx] at h0
  obtain ⟨y, hy⟩ : ∃ y : Fin 16 → ℤ, ∀ i, ((decide (i ∈ A)).toNat : ℤ) = y i := ⟨_, fun _ => rfl⟩
  simp_rw [hy] at *
  simp only [hM, Fin.sum_univ_succ, Fin.sum_univ_zero, NN]
  simp
  linear_combination h0 - h2 0 - h2 1 - h2 2 - h2 3 - h2 4 - h2 5 - h2 6 - h2 7 - h2 8 - h2 9 - h2 10 - h2 11 - h2 12 - h2 13 - h2 14 - h2 15

/-- The sets that show that no vertex can be deleted. -/
lemma del16 (v : Fin 16) : ¬ SMaximal (del K16 v) := by
  rw [del_iff]; push Not
  refine ⟨univ.filter fun u => (u - v).val ∈ [1, 3, 5, 7, 10, 12, 14], ?_⟩
  rw [cut_dec]; simp_rw [sg_eq]
  revert v; decide +kernel

lemma signs1 : Signs t1 s1 := by unfold Signs; decide
lemma signs2 : Signs t2 s2 := by unfold Signs; decide

lemma odd_del (b : Fin 7) : ∃ A : Finset (Fin 7), (∀ a ∈ A, t1 a = 0) ∧ b ∉ A ∧
    cut (C7bar 1) univ A < ∑ a ∈ A, sg (C7bar 1) b a := by
  refine ⟨![{1, 3, 5}, {2, 4, 6}, {1, 4, 6}, {1, 4, 6}, {1, 3, 6}, {1, 3, 6}, {1, 3, 5}] b, ?_⟩
  rw [cut_dec]; simp_rw [sg_eq]
  revert b; decide +kernel

/-- The complement of the 7-cycle itself. -/
theorem seven : SMaximal (SimpleGraph.cycleGraph 7)ᶜ ∧ ∀ v, ¬ SMaximal (del (SimpleGraph.cycleGraph 7)ᶜ v) := by
  have e : (SimpleGraph.cycleGraph 7)ᶜ = C7bar 1 := by
    ext u v; revert u v; decide +kernel
  rw [e]
  refine ⟨(smax_iff _).2 fun A => le_trans ?_ (base1 A), fun v => ?_⟩
  · rcases (abs_nonneg (∑ b ∈ A, s1 b)).eq_or_lt with h | h
    · rw [← h]; norm_num
    · exact mul_nonneg h.le (by omega)
  · obtain ⟨A, -, h3, h4⟩ := odd_del v
    rw [del_iff]; push Not
    exact ⟨A, h3, by linarith⟩

/-- The complement of the 7-cycle with `m` pairs: `7 + 2 m` vertices. -/
theorem odd_family (m : ℕ) : SMaximal (ext (C7bar 1) t1 s1 m) ∧ ∀ v, ¬ SMaximal (del (ext (C7bar 1) t1 s1 m) v) := by
  refine ⟨smax_ext _ _ _ m signs1 (by decide) (Or.inl ⟨by decide, base1⟩), ?_⟩
  rintro (b | ⟨j, σ⟩)
  · obtain ⟨A, h2, h3, h4⟩ := odd_del b
    exact not_del_inl _ _ _ m signs1 (by decide) b A h2 h3 h4
  · cases σ
    · refine not_del_inr _ _ _ m signs1 (by decide) _ {1, 4, 6} (by decide) ?_
      change _ < eps false * _
      rw [cut_dec]; decide +kernel
    · refine not_del_inr _ _ _ m signs1 (by decide) _ {1, 3, 5} (by decide) ?_
      change _ < eps true * _
      rw [cut_dec]; decide +kernel

lemma base2 (A : Finset (Fin 14)) : 0 ≤ cut (C7bar 2) univ A ∧
    (3 ≤ |∑ b ∈ A, s2 b| → (|∑ b ∈ A, s2 b| - 1) ^ 2 ≤ cut (C7bar 2) univ A) := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, h⟩ := cut_two A
  have := table2 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
  rw [← h] at this; exact this

lemma even_del (b : Fin 14) : ∃ A : Finset (Fin 14), (∀ a ∈ A, t2 a = 0) ∧ b ∉ A ∧
    cut (C7bar 2) univ A < ∑ a ∈ A, sg (C7bar 2) b a := by
  refine ⟨(![{1, 3, 5}, {2, 4, 6}, {1, 4, 6}, {1, 4, 6}, {1, 3, 6}, {1, 3, 6}, {1, 3, 5}] : Fin 7 → Finset (Fin 7))
    ⟨b.val / 2, by omega⟩ |>.biUnion fun c => {⟨2 * c.val, by omega⟩, ⟨2 * c.val + 1, by omega⟩}, ?_⟩
  rw [cut_dec]; simp_rw [sg_eq]
  revert b; decide +kernel

/-- The doubled graph with `m ≥ 2` pairs: `14 + 2 m` vertices. -/
theorem even_family (m : ℕ) (hm : 2 ≤ m) :
    SMaximal (ext (C7bar 2) t2 s2 m) ∧ ∀ v, ¬ SMaximal (del (ext (C7bar 2) t2 s2 m) v) := by
  refine ⟨smax_ext _ _ _ m signs2 (by decide) (Or.inr ⟨by decide, hm, base2⟩), ?_⟩
  rintro (b | ⟨j, σ⟩)
  · obtain ⟨A, h2, h3, h4⟩ := even_del b
    exact not_del_inl _ _ _ m signs2 (by decide) b A h2 h3 h4
  · cases σ
    · refine not_del_inr _ _ _ m signs2 (by decide) _ {2, 3, 6, 7, 10, 11, 12, 13} (by decide) ?_
      change _ < eps false * _
      rw [cut_dec]; decide +kernel
    · refine not_del_inr _ _ _ m signs2 (by decide) _ {2, 3, 4, 5, 8, 9, 12, 13} (by decide) ?_
      change _ < eps true * _
      rw [cut_dec]; decide +kernel

/-- The doubled graph itself, with 14 vertices. -/
theorem fourteen : SMaximal (C7bar 2) ∧ ∀ v, ¬ SMaximal (del (C7bar 2) v) := by
  refine ⟨(smax_iff _).2 fun A => (base2 A).1, fun v => ?_⟩
  obtain ⟨A, -, h3, h4⟩ := even_del v
  rw [del_iff]; push Not
  exact ⟨A, h3, by linarith⟩
end Bases

/-! ## The orders -/
section Main
open Classical

lemma transfer {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (e : V ≃ W)
    (h : SMaximal G ∧ ∀ v, ¬ SMaximal (del G v)) :
    ∃ H : SimpleGraph W, SMaximal H ∧ ∀ v, ¬ SMaximal (del H v) := by
  let H : SimpleGraph W := G.comap e.symm
  have hs : ∀ u v, sg H (e u) (e v) = sg G u v := by
    intro u v; simp [sg, H]
  have hc : ∀ U : Finset V, cut H univ (U.map e.toEmbedding) = cut G univ U := by
    intro U; unfold cut
    have : (univ : Finset W) \ U.map e.toEmbedding = (univ \ U).map e.toEmbedding := by
      ext x; simp [Finset.mem_map_equiv]
    rw [this, Finset.sum_map]; simp_rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hs u v
  have hu : ∀ U : Finset W, U = (U.map e.symm.toEmbedding).map e.toEmbedding := by
    intro U; ext x; simp [Finset.mem_map_equiv]
  refine ⟨H, (smax_iff H).2 fun U => ?_, fun w => ?_⟩
  · rw [hu U, hc]; exact (smax_iff G).1 h.1 _
  · have h1 := h.2 (e.symm w)
    rw [del_iff] at h1 ⊢; push Not at h1 ⊢
    obtain ⟨U, h2, h3⟩ := h1
    refine ⟨U.map e.toEmbedding, by simpa [Finset.mem_map_equiv] using h2, ?_⟩
    rw [hc, Finset.sum_map]
    have : ∀ u, sg H w (e.toEmbedding u) = sg G (e.symm w) u := by
      intro u; rw [← hs]; simp
    simp_rw [this]; exact h3

/-- **Main theorem.** A graph with `n > 0` vertices that has the largest number of edges in its switching class,
and that loses this property whichever vertex is deleted, exists exactly for `n = 7, 9, 11` and `n ≥ 13`. -/
theorem orders (n : ℕ) (hn : 0 < n) :
    (∃ G : SimpleGraph (Fin n), SMaximal G ∧ ∀ v, ¬ SMaximal (del G v)) ↔ n = 7 ∨ n = 9 ∨ n = 11 ∨ 13 ≤ n := by
  constructor
  · rintro ⟨G, h1, h2⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    simpa using small_orders G h1 h2
  · intro h
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨r, hr⟩ := he
      have : n = 14 ∨ n = 16 ∨ 18 ≤ n := by omega
      rcases this with rfl | rfl | h18
      · exact ⟨C7bar 2, fourteen⟩
      · exact ⟨K16, smax16, del16⟩
      · refine transfer _ (Fintype.equivFinOfCardEq ?_) (even_family (r - 7) (by omega))
        simp; omega
    · obtain ⟨r, hr⟩ := ho
      refine transfer _ (Fintype.equivFinOfCardEq ?_) (odd_family (r - 3))
      simp; omega
end Main


/-! ## Many deletions -/
section Many
open Classical

/-- The part of the cut between different classes. -/
def qq (N u0 u1 u2 u3 u4 u5 u6 : ℤ) : ℤ :=
  u0 * (- (N - u1) + (N - u2) + (N - u3) + (N - u4) + (N - u5) - (N - u6)) + u1 * (- (N - u0) - (N - u2) + (N - u3) + (N - u4) + (N - u5) + (N - u6)) + u2 * ((N - u0) - (N - u1) - (N - u3) + (N - u4) + (N - u5) + (N - u6)) + u3 * ((N - u0) + (N - u1) - (N - u2) - (N - u4) + (N - u5) + (N - u6)) + u4 * ((N - u0) + (N - u1) + (N - u2) - (N - u3) - (N - u5) + (N - u6)) + u5 * ((N - u0) + (N - u1) + (N - u2) + (N - u3) - (N - u4) - (N - u6)) + u6 * (- (N - u0) + (N - u1) + (N - u2) + (N - u3) + (N - u4) - (N - u5))

lemma qq_nonneg {N : ℤ} (hN : 0 < N) : ∀ u0 u1 u2 u3 u4 u5 u6 : ℤ, 0 ≤ u0 → u0 ≤ N → 0 ≤ u1 → u1 ≤ N → 0 ≤ u2 → u2 ≤ N → 0 ≤ u3 → u3 ≤ N → 0 ≤ u4 → u4 ≤ N → 0 ≤ u5 → u5 ≤ N → 0 ≤ u6 → u6 ≤ N → 0 ≤ qq N u0 u1 u2 u3 u4 u5 u6 := by
  have c0 : ∀ u0 u1 u2 u3 u4 u5 u6 : ℤ, (u0 = 0 ∨ u0 = N) → (u1 = 0 ∨ u1 = N) → (u2 = 0 ∨ u2 = N) → (u3 = 0 ∨ u3 = N) → (u4 = 0 ∨ u4 = N) → (u5 = 0 ∨ u5 = N) → (u6 = 0 ∨ u6 = N) → 0 ≤ qq N u0 u1 u2 u3 u4 u5 u6 := by
    have t : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool, 0 ≤ qq 1 b0.toNat b1.toNat b2.toNat b3.toNat b4.toNat b5.toNat b6.toNat := by
      decide +kernel
    have r : ∀ u : ℤ, (u = 0 ∨ u = N) → ∃ b : Bool, u = N * b.toNat := by
      rintro u (rfl | rfl)
      · exact ⟨false, by simp⟩
      · exact ⟨true, by simp⟩
    intro u0 u1 u2 u3 u4 u5 u6 h0 h1 h2 h3 h4 h5 h6
    obtain ⟨b0, rfl⟩ := r _ h0
    obtain ⟨b1, rfl⟩ := r _ h1
    obtain ⟨b2, rfl⟩ := r _ h2
    obtain ⟨b3, rfl⟩ := r _ h3
    obtain ⟨b4, rfl⟩ := r _ h4
    obtain ⟨b5, rfl⟩ := r _ h5
    obtain ⟨b6, rfl⟩ := r _ h6
    have := mul_nonneg (mul_nonneg hN.le hN.le) (t b0 b1 b2 b3 b4 b5 b6)
    unfold qq at *; linarith
  have c1 : ∀ u0 : ℤ, 0 ≤ u0 → u0 ≤ N → ∀ u1 u2 u3 u4 u5 u6 : ℤ, (u1 = 0 ∨ u1 = N) → (u2 = 0 ∨ u2 = N) → (u3 = 0 ∨ u3 = N) → (u4 = 0 ∨ u4 = N) → (u5 = 0 ∨ u5 = N) → (u6 = 0 ∨ u6 = N) → 0 ≤ qq N u0 u1 u2 u3 u4 u5 u6 := by
    intro u0 p0 q0 u1 u2 u3 u4 u5 u6 h1 h2 h3 h4 h5 h6
    have z1 := mul_nonneg (sub_nonneg.2 q0) (c0  0 u1 u2 u3 u4 u5 u6 (Or.inl rfl) h1 h2 h3 h4 h5 h6)
    have z2 := mul_nonneg p0 (c0  N u1 u2 u3 u4 u5 u6 (Or.inr rfl) h1 h2 h3 h4 h5 h6)
    refine nonneg_of_mul_nonneg_right (a := N) ?_ hN
    unfold qq at *; linarith
  have c2 : ∀ u0 u1 : ℤ, 0 ≤ u0 → u0 ≤ N → 0 ≤ u1 → u1 ≤ N → ∀ u2 u3 u4 u5 u6 : ℤ, (u2 = 0 ∨ u2 = N) → (u3 = 0 ∨ u3 = N) → (u4 = 0 ∨ u4 = N) → (u5 = 0 ∨ u5 = N) → (u6 = 0 ∨ u6 = N) → 0 ≤ qq N u0 u1 u2 u3 u4 u5 u6 := by
    intro u0 u1 p0 q0 p1 q1 u2 u3 u4 u5 u6 h2 h3 h4 h5 h6
    have z1 := mul_nonneg (sub_nonneg.2 q1) (c1 u0 p0 q0 0 u2 u3 u4 u5 u6 (Or.inl rfl) h2 h3 h4 h5 h6)
    have z2 := mul_nonneg p1 (c1 u0 p0 q0 N u2 u3 u4 u5 u6 (Or.inr rfl) h2 h3 h4 h5 h6)
    refine nonneg_of_mul_nonneg_right (a := N) ?_ hN
    unfold qq at *; linarith
  have c3 : ∀ u0 u1 u2 : ℤ, 0 ≤ u0 → u0 ≤ N → 0 ≤ u1 → u1 ≤ N → 0 ≤ u2 → u2 ≤ N → ∀ u3 u4 u5 u6 : ℤ, (u3 = 0 ∨ u3 = N) → (u4 = 0 ∨ u4 = N) → (u5 = 0 ∨ u5 = N) → (u6 = 0 ∨ u6 = N) → 0 ≤ qq N u0 u1 u2 u3 u4 u5 u6 := by
    intro u0 u1 u2 p0 q0 p1 q1 p2 q2 u3 u4 u5 u6 h3 h4 h5 h6
    have z1 := mul_nonneg (sub_nonneg.2 q2) (c2 u0 u1 p0 q0 p1 q1 0 u3 u4 u5 u6 (Or.inl rfl) h3 h4 h5 h6)
    have z2 := mul_nonneg p2 (c2 u0 u1 p0 q0 p1 q1 N u3 u4 u5 u6 (Or.inr rfl) h3 h4 h5 h6)
    refine nonneg_of_mul_nonneg_right (a := N) ?_ hN
    unfold qq at *; linarith
  have c4 : ∀ u0 u1 u2 u3 : ℤ, 0 ≤ u0 → u0 ≤ N → 0 ≤ u1 → u1 ≤ N → 0 ≤ u2 → u2 ≤ N → 0 ≤ u3 → u3 ≤ N → ∀ u4 u5 u6 : ℤ, (u4 = 0 ∨ u4 = N) → (u5 = 0 ∨ u5 = N) → (u6 = 0 ∨ u6 = N) → 0 ≤ qq N u0 u1 u2 u3 u4 u5 u6 := by
    intro u0 u1 u2 u3 p0 q0 p1 q1 p2 q2 p3 q3 u4 u5 u6 h4 h5 h6
    have z1 := mul_nonneg (sub_nonneg.2 q3) (c3 u0 u1 u2 p0 q0 p1 q1 p2 q2 0 u4 u5 u6 (Or.inl rfl) h4 h5 h6)
    have z2 := mul_nonneg p3 (c3 u0 u1 u2 p0 q0 p1 q1 p2 q2 N u4 u5 u6 (Or.inr rfl) h4 h5 h6)
    refine nonneg_of_mul_nonneg_right (a := N) ?_ hN
    unfold qq at *; linarith
  have c5 : ∀ u0 u1 u2 u3 u4 : ℤ, 0 ≤ u0 → u0 ≤ N → 0 ≤ u1 → u1 ≤ N → 0 ≤ u2 → u2 ≤ N → 0 ≤ u3 → u3 ≤ N → 0 ≤ u4 → u4 ≤ N → ∀ u5 u6 : ℤ, (u5 = 0 ∨ u5 = N) → (u6 = 0 ∨ u6 = N) → 0 ≤ qq N u0 u1 u2 u3 u4 u5 u6 := by
    intro u0 u1 u2 u3 u4 p0 q0 p1 q1 p2 q2 p3 q3 p4 q4 u5 u6 h5 h6
    have z1 := mul_nonneg (sub_nonneg.2 q4) (c4 u0 u1 u2 u3 p0 q0 p1 q1 p2 q2 p3 q3 0 u5 u6 (Or.inl rfl) h5 h6)
    have z2 := mul_nonneg p4 (c4 u0 u1 u2 u3 p0 q0 p1 q1 p2 q2 p3 q3 N u5 u6 (Or.inr rfl) h5 h6)
    refine nonneg_of_mul_nonneg_right (a := N) ?_ hN
    unfold qq at *; linarith
  have c6 : ∀ u0 u1 u2 u3 u4 u5 : ℤ, 0 ≤ u0 → u0 ≤ N → 0 ≤ u1 → u1 ≤ N → 0 ≤ u2 → u2 ≤ N → 0 ≤ u3 → u3 ≤ N → 0 ≤ u4 → u4 ≤ N → 0 ≤ u5 → u5 ≤ N → ∀ u6 : ℤ, (u6 = 0 ∨ u6 = N) → 0 ≤ qq N u0 u1 u2 u3 u4 u5 u6 := by
    intro u0 u1 u2 u3 u4 u5 p0 q0 p1 q1 p2 q2 p3 q3 p4 q4 p5 q5 u6 h6
    have z1 := mul_nonneg (sub_nonneg.2 q5) (c5 u0 u1 u2 u3 u4 p0 q0 p1 q1 p2 q2 p3 q3 p4 q4 0 u6 (Or.inl rfl) h6)
    have z2 := mul_nonneg p5 (c5 u0 u1 u2 u3 u4 p0 q0 p1 q1 p2 q2 p3 q3 p4 q4 N u6 (Or.inr rfl) h6)
    refine nonneg_of_mul_nonneg_right (a := N) ?_ hN
    unfold qq at *; linarith
  have c7 : ∀ u0 u1 u2 u3 u4 u5 u6 : ℤ, 0 ≤ u0 → u0 ≤ N → 0 ≤ u1 → u1 ≤ N → 0 ≤ u2 → u2 ≤ N → 0 ≤ u3 → u3 ≤ N → 0 ≤ u4 → u4 ≤ N → 0 ≤ u5 → u5 ≤ N → 0 ≤ u6 → u6 ≤ N → 0 ≤ qq N u0 u1 u2 u3 u4 u5 u6 := by
    intro u0 u1 u2 u3 u4 u5 u6 p0 q0 p1 q1 p2 q2 p3 q3 p4 q4 p5 q5 p6 q6 
    have z1 := mul_nonneg (sub_nonneg.2 q6) (c6 u0 u1 u2 u3 u4 u5 p0 q0 p1 q1 p2 q2 p3 q3 p4 q4 p5 q5 0 (Or.inl rfl))
    have z2 := mul_nonneg p6 (c6 u0 u1 u2 u3 u4 u5 p0 q0 p1 q1 p2 q2 p3 q3 p4 q4 p5 q5 N (Or.inr rfl))
    refine nonneg_of_mul_nonneg_right (a := N) ?_ hN
    unfold qq at *; linarith
  exact c7

lemma core {M e0 e1 e2 e3 e4 e5 e6 : ℤ} (n0 : 0 ≤ e0) (n1 : 0 ≤ e1) (n2 : 0 ≤ e2) (n3 : 0 ≤ e3) (n4 : 0 ≤ e4) (n5 : 0 ≤ e5) (n6 : 0 ≤ e6) (hz : e0 = 0)
    (h0 : 0 ≤ (M - e2) * ((M - e0) - (M - e1) - (M - e3) + (M - e5)) + (M - e4) * ((M - e0) + (M - e1) - (M - e3) - (M - e5)) + (M - e6) * (- (M - e0) + (M - e1) + (M - e3) - (M - e5)))
    (h1 : 0 ≤ (M - e3) * ((M - e1) - (M - e2) - (M - e4) + (M - e6)) + (M - e5) * ((M - e1) + (M - e2) - (M - e4) - (M - e6)) + (M - e0) * (- (M - e1) + (M - e2) + (M - e4) - (M - e6)))
    (h2 : 0 ≤ (M - e4) * ((M - e2) - (M - e3) - (M - e5) + (M - e0)) + (M - e6) * ((M - e2) + (M - e3) - (M - e5) - (M - e0)) + (M - e1) * (- (M - e2) + (M - e3) + (M - e5) - (M - e0)))
    (h3 : 0 ≤ (M - e5) * ((M - e3) - (M - e4) - (M - e6) + (M - e1)) + (M - e0) * ((M - e3) + (M - e4) - (M - e6) - (M - e1)) + (M - e2) * (- (M - e3) + (M - e4) + (M - e6) - (M - e1)))
    (h4 : 0 ≤ (M - e6) * ((M - e4) - (M - e5) - (M - e0) + (M - e2)) + (M - e1) * ((M - e4) + (M - e5) - (M - e0) - (M - e2)) + (M - e3) * (- (M - e4) + (M - e5) + (M - e0) - (M - e2)))
    (h5 : 0 ≤ (M - e0) * ((M - e5) - (M - e6) - (M - e1) + (M - e3)) + (M - e2) * ((M - e5) + (M - e6) - (M - e1) - (M - e3)) + (M - e4) * (- (M - e5) + (M - e6) + (M - e1) - (M - e3)))
    (h6 : 0 ≤ (M - e1) * ((M - e6) - (M - e0) - (M - e2) + (M - e4)) + (M - e3) * ((M - e6) + (M - e0) - (M - e2) - (M - e4)) + (M - e5) * (- (M - e6) + (M - e0) + (M - e2) - (M - e4))) :
    2 * M * (e0 + e1 + e2 + e3 + e4 + e5 + e6) ≤ 7 * (e0 + e1 + e2 + e3 + e4 + e5 + e6) ^ 2 := by
  have b0 : 4 * (e2 * (e0 - e1 - e3 + e5) + e4 * (e0 + e1 - e3 - e5) + e6 * (- e0 + e1 + e3 - e5)) ≤ (e0 + e1 + e2 + e3 + e4 + e5 + e6) ^ 2 := by
    linarith [sq_nonneg (e2 + e4 + e6 - e0 - e1 - e3 - e5), mul_nonneg n2 n1, mul_nonneg n2 n3, mul_nonneg n4 n3, mul_nonneg n4 n5, mul_nonneg n6 n0, mul_nonneg n6 n5]
  have b1 : 4 * (e3 * (e1 - e2 - e4 + e6) + e5 * (e1 + e2 - e4 - e6) + e0 * (- e1 + e2 + e4 - e6)) ≤ (e0 + e1 + e2 + e3 + e4 + e5 + e6) ^ 2 := by
    linarith [sq_nonneg (e3 + e5 + e0 - e1 - e2 - e4 - e6), mul_nonneg n3 n2, mul_nonneg n3 n4, mul_nonneg n5 n4, mul_nonneg n5 n6, mul_nonneg n0 n1, mul_nonneg n0 n6]
  have b2 : 4 * (e4 * (e2 - e3 - e5 + e0) + e6 * (e2 + e3 - e5 - e0) + e1 * (- e2 + e3 + e5 - e0)) ≤ (e0 + e1 + e2 + e3 + e4 + e5 + e6) ^ 2 := by
    linarith [sq_nonneg (e4 + e6 + e1 - e2 - e3 - e5 - e0), mul_nonneg n4 n3, mul_nonneg n4 n5, mul_nonneg n6 n5, mul_nonneg n6 n0, mul_nonneg n1 n2, mul_nonneg n1 n0]
  have b3 : 4 * (e5 * (e3 - e4 - e6 + e1) + e0 * (e3 + e4 - e6 - e1) + e2 * (- e3 + e4 + e6 - e1)) ≤ (e0 + e1 + e2 + e3 + e4 + e5 + e6) ^ 2 := by
    linarith [sq_nonneg (e5 + e0 + e2 - e3 - e4 - e6 - e1), mul_nonneg n5 n4, mul_nonneg n5 n6, mul_nonneg n0 n6, mul_nonneg n0 n1, mul_nonneg n2 n3, mul_nonneg n2 n1]
  have b4 : 4 * (e6 * (e4 - e5 - e0 + e2) + e1 * (e4 + e5 - e0 - e2) + e3 * (- e4 + e5 + e0 - e2)) ≤ (e0 + e1 + e2 + e3 + e4 + e5 + e6) ^ 2 := by
    linarith [sq_nonneg (e6 + e1 + e3 - e4 - e5 - e0 - e2), mul_nonneg n6 n5, mul_nonneg n6 n0, mul_nonneg n1 n0, mul_nonneg n1 n2, mul_nonneg n3 n4, mul_nonneg n3 n2]
  have b5 : 4 * (e0 * (e5 - e6 - e1 + e3) + e2 * (e5 + e6 - e1 - e3) + e4 * (- e5 + e6 + e1 - e3)) ≤ (e0 + e1 + e2 + e3 + e4 + e5 + e6) ^ 2 := by
    linarith [sq_nonneg (e0 + e2 + e4 - e5 - e6 - e1 - e3), mul_nonneg n0 n6, mul_nonneg n0 n1, mul_nonneg n2 n1, mul_nonneg n2 n3, mul_nonneg n4 n5, mul_nonneg n4 n3]
  have b6 : 4 * (e1 * (e6 - e0 - e2 + e4) + e3 * (e6 + e0 - e2 - e4) + e5 * (- e6 + e0 + e2 - e4)) ≤ (e0 + e1 + e2 + e3 + e4 + e5 + e6) ^ 2 := by
    linarith [sq_nonneg (e1 + e3 + e5 - e6 - e0 - e2 - e4), mul_nonneg n1 n0, mul_nonneg n1 n2, mul_nonneg n3 n2, mul_nonneg n3 n4, mul_nonneg n5 n6, mul_nonneg n5 n4]
  subst hz
  linarith [h0, h1, h2, h3, h4, h5, h6, b0, b1, b2, b3, b4, b5, b6]


lemma dichotomy (N : ℤ) (a : Fin 7 → ℤ) (hN : ∀ i, a i ≤ N) (h0 : 0 ≤ a 2 * (a 0 - a 1 - a 3 + a 5) + a 4 * (a 0 + a 1 - a 3 - a 5) + a 6 * (- a 0 + a 1 + a 3 - a 5))
    (h1 : 0 ≤ a 3 * (a 1 - a 2 - a 4 + a 6) + a 5 * (a 1 + a 2 - a 4 - a 6) + a 0 * (- a 1 + a 2 + a 4 - a 6))
    (h2 : 0 ≤ a 4 * (a 2 - a 3 - a 5 + a 0) + a 6 * (a 2 + a 3 - a 5 - a 0) + a 1 * (- a 2 + a 3 + a 5 - a 0))
    (h3 : 0 ≤ a 5 * (a 3 - a 4 - a 6 + a 1) + a 0 * (a 3 + a 4 - a 6 - a 1) + a 2 * (- a 3 + a 4 + a 6 - a 1))
    (h4 : 0 ≤ a 6 * (a 4 - a 5 - a 0 + a 2) + a 1 * (a 4 + a 5 - a 0 - a 2) + a 3 * (- a 4 + a 5 + a 0 - a 2))
    (h5 : 0 ≤ a 0 * (a 5 - a 6 - a 1 + a 3) + a 2 * (a 5 + a 6 - a 1 - a 3) + a 4 * (- a 5 + a 6 + a 1 - a 3))
    (h6 : 0 ≤ a 1 * (a 6 - a 0 - a 2 + a 4) + a 3 * (a 6 + a 0 - a 2 - a 4) + a 5 * (- a 6 + a 0 + a 2 - a 4)) :
    (∀ i, a i = a 0) ∨ 2 * N ≤ 7 * ∑ i, (N - a i) := by
  have fin : ∀ M : ℤ, (∀ i, a i ≤ M) →
      2 * M * (7 * M - (a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6)) ≤ 7 * (7 * M - (a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6)) ^ 2 →
      M ≤ N → (∀ i, a i = a 0) ∨ 2 * N ≤ 7 * ∑ i, (N - a i) := by
    intro M hm h hMN
    have g0 := hm 0; have g1 := hm 1; have g2 := hm 2; have g3 := hm 3; have g4 := hm 4; have g5 := hm 5; have g6 := hm 6
    rcases eq_or_lt_of_le (show 0 ≤ 7 * M - (a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6) by linarith) with h1 | h1
    · left
      have e : ∀ i, a i = M := by
        intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
      intro i; rw [e i, e 0]
    · right
      have : 2 * M ≤ 7 * (7 * M - (a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6)) := by
        by_contra hc; push Not at hc; nlinarith
      have e : ∑ i, (N - a i) = 7 * N - (a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6) := by
        simp [Fin.sum_univ_succ]; ring
      rw [e]; linarith
  obtain ⟨j, hm⟩ := Finite.exists_max a
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hm
  · have := core (M := a 0) (sub_nonneg.2 (hm 0)) (sub_nonneg.2 (hm 1)) (sub_nonneg.2 (hm 2)) (sub_nonneg.2 (hm 3)) (sub_nonneg.2 (hm 4)) (sub_nonneg.2 (hm 5)) (sub_nonneg.2 (hm 6)) (sub_self _) (by linarith [h0]) (by linarith [h1]) (by linarith [h2]) (by linarith [h3]) (by linarith [h4]) (by linarith [h5]) (by linarith [h6])
    exact fin _ (hm · ) (by linarith) (hN 0)
  · have := core (M := a 1) (sub_nonneg.2 (hm 1)) (sub_nonneg.2 (hm 2)) (sub_nonneg.2 (hm 3)) (sub_nonneg.2 (hm 4)) (sub_nonneg.2 (hm 5)) (sub_nonneg.2 (hm 6)) (sub_nonneg.2 (hm 0)) (sub_self _) (by linarith [h1]) (by linarith [h2]) (by linarith [h3]) (by linarith [h4]) (by linarith [h5]) (by linarith [h6]) (by linarith [h0])
    exact fin _ (hm · ) (by linarith) (hN 1)
  · have := core (M := a 2) (sub_nonneg.2 (hm 2)) (sub_nonneg.2 (hm 3)) (sub_nonneg.2 (hm 4)) (sub_nonneg.2 (hm 5)) (sub_nonneg.2 (hm 6)) (sub_nonneg.2 (hm 0)) (sub_nonneg.2 (hm 1)) (sub_self _) (by linarith [h2]) (by linarith [h3]) (by linarith [h4]) (by linarith [h5]) (by linarith [h6]) (by linarith [h0]) (by linarith [h1])
    exact fin _ (hm · ) (by linarith) (hN 2)
  · have := core (M := a 3) (sub_nonneg.2 (hm 3)) (sub_nonneg.2 (hm 4)) (sub_nonneg.2 (hm 5)) (sub_nonneg.2 (hm 6)) (sub_nonneg.2 (hm 0)) (sub_nonneg.2 (hm 1)) (sub_nonneg.2 (hm 2)) (sub_self _) (by linarith [h3]) (by linarith [h4]) (by linarith [h5]) (by linarith [h6]) (by linarith [h0]) (by linarith [h1]) (by linarith [h2])
    exact fin _ (hm · ) (by linarith) (hN 3)
  · have := core (M := a 4) (sub_nonneg.2 (hm 4)) (sub_nonneg.2 (hm 5)) (sub_nonneg.2 (hm 6)) (sub_nonneg.2 (hm 0)) (sub_nonneg.2 (hm 1)) (sub_nonneg.2 (hm 2)) (sub_nonneg.2 (hm 3)) (sub_self _) (by linarith [h4]) (by linarith [h5]) (by linarith [h6]) (by linarith [h0]) (by linarith [h1]) (by linarith [h2]) (by linarith [h3])
    exact fin _ (hm · ) (by linarith) (hN 4)
  · have := core (M := a 5) (sub_nonneg.2 (hm 5)) (sub_nonneg.2 (hm 6)) (sub_nonneg.2 (hm 0)) (sub_nonneg.2 (hm 1)) (sub_nonneg.2 (hm 2)) (sub_nonneg.2 (hm 3)) (sub_nonneg.2 (hm 4)) (sub_self _) (by linarith [h5]) (by linarith [h6]) (by linarith [h0]) (by linarith [h1]) (by linarith [h2]) (by linarith [h3]) (by linarith [h4])
    exact fin _ (hm · ) (by linarith) (hN 5)
  · have := core (M := a 6) (sub_nonneg.2 (hm 6)) (sub_nonneg.2 (hm 0)) (sub_nonneg.2 (hm 1)) (sub_nonneg.2 (hm 2)) (sub_nonneg.2 (hm 3)) (sub_nonneg.2 (hm 4)) (sub_nonneg.2 (hm 5)) (sub_self _) (by linarith [h6]) (by linarith [h0]) (by linarith [h1]) (by linarith [h2]) (by linarith [h3]) (by linarith [h4]) (by linarith [h5])
    exact fin _ (hm · ) (by linarith) (hN 6)

/-- `-1` for neighbours on the 7-cycle, `0` for equal classes, `1` otherwise. -/
def tau (i j : Fin 7) : ℤ := if i = j then 0 else if i + 1 = j ∨ j + 1 = i then -1 else 1

variable {V : Type*}

/-- Every vertex of the complement of the 7-cycle is replaced by a copy of `G`. -/
def lex (G : SimpleGraph V) : SimpleGraph (Fin 7 × V) where
  Adj x y := tau x.1 y.1 = 1 ∨ (x.1 = y.1 ∧ G.Adj x.2 y.2)
  symm := ⟨by
    have h : ∀ i j, tau i j = tau j i := by decide
    rintro x y (h1 | h1)
    · exact Or.inl (h _ _ ▸ h1)
    · exact Or.inr ⟨h1.1.symm, h1.2.symm⟩⟩
  loopless := ⟨by rintro x (h | h); · simp [tau] at h
                  · exact h.2.ne rfl⟩

lemma sg_lex (G : SimpleGraph V) (i j : Fin 7) (a b : V) :
    sg (lex G) (i, a) (j, b) = tau i j + if i = j then sg G a b else 0 := by
  by_cases h : i = j
  · subst h; simp [sg, lex, tau]
  · by_cases h2 : i + 1 = j ∨ j + 1 = i <;> simp [sg, lex, tau, h, h2]

variable [Fintype V]

/-- The set with the slices `A i`. -/
noncomputable def glue (A : Fin 7 → Finset V) : Finset (Fin 7 × V) := univ.filter fun x => x.2 ∈ A x.1

lemma sum_glue (A : Fin 7 → Finset V) (f : Fin 7 × V → ℤ) : ∑ x ∈ glue A, f x = ∑ i, ∑ a ∈ A i, f (i, a) := by
  unfold glue; rw [Finset.sum_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => by simp

lemma glue_sdiff (A U : Fin 7 → Finset V) : glue A \ glue U = glue fun i => A i \ U i := by
  ext x; simp [glue]

lemma eq_glue (A : Finset (Fin 7 × V)) : A = glue fun i => univ.filter fun a => (i, a) ∈ A := by
  ext x; simp [glue]

lemma card_glue (A : Fin 7 → Finset V) : (#(glue A) : ℤ) = ∑ i, (#(A i) : ℤ) := by
  have := sum_glue A fun _ => 1
  simpa using this

lemma cut_lex (G : SimpleGraph V) (A U : Fin 7 → Finset V) (h : ∀ i, U i ⊆ A i) :
    cut (lex G) (glue A) (glue U) =
      ∑ i, cut G (A i) (U i) + ∑ i, ∑ j, tau i j * (#(U i) * (#(A j) - #(U j))) := by
  rw [cut_eq, glue_sdiff, sum_glue]
  simp_rw [sum_glue, sg_lex, Finset.sum_add_distrib]
  rw [add_comm]; congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    unfold cut
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj.symm]
    · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.cast_card_sdiff (h j)]; ring

lemma smax_lex (G : SimpleGraph V) [Nonempty V] (hG : SMaximal G) : SMaximal (lex G) := by
  rw [smax_iff]; intro U
  have e : (univ : Finset (Fin 7 × V)) = glue fun _ => univ := by ext; simp [glue]
  obtain ⟨A, rfl⟩ : ∃ A : Fin 7 → Finset V, U = glue A := ⟨_, eq_glue U⟩
  rw [e, cut_lex _ _ _ fun _ => subset_univ _]
  refine add_nonneg (Finset.sum_nonneg fun i _ => (smax_iff G).1 hG _) ?_
  have b : ∀ i, (#(A i) : ℤ) ≤ (Fintype.card V : ℤ) := fun i => by exact_mod_cast Finset.card_le_univ _
  have b0 : ∀ i, (0 : ℤ) ≤ #(A i) := fun i => Int.natCast_nonneg _
  have := qq_nonneg (N := Fintype.card V) (by exact_mod_cast Fintype.card_pos) _ _ _ _ _ _ _
    (b0 0) (b 0) (b0 1) (b 1) (b0 2) (b 2) (b0 3) (b 3) (b0 4) (b 4) (b0 5) (b 5) (b0 6) (b 6)
  refine le_of_le_of_eq this ?_
  simp [Fin.sum_univ_succ, qq, tau]
  ring

/-- The step: if from `G` only large sets can be deleted, then the same holds for `lex G`. -/
lemma step (G : SimpleGraph V) [Nonempty V]
    (h : ∀ W : Finset V, W.Nonempty → SMaximal (G.induce ((univ \ W : Finset V) : Set V)) → 2 * Fintype.card V ≤ 49 * #W)
    (W : Finset (Fin 7 × V)) (hW : W.Nonempty)
    (hs : SMaximal ((lex G).induce ((univ \ W : Finset (Fin 7 × V)) : Set (Fin 7 × V)))) :
    2 * (7 * Fintype.card V) ≤ 49 * #W := by
  rw [smax_induce_iff] at hs
  obtain ⟨w, hw⟩ : ∃ w : Fin 7 → Finset V, W = glue w := ⟨_, eq_glue W⟩
  have e : univ \ W = glue fun i => univ \ w i := by rw [hw]; ext; simp [glue]
  have cW : (#W : ℤ) = ∑ i, (#(w i) : ℤ) := by rw [hw, card_glue]
  rw [e] at hs
  have H : ∀ U : Fin 7 → Finset V, (∀ i, U i ⊆ univ \ w i) →
      0 ≤ ∑ i, cut G (univ \ w i) (U i) + ∑ i, ∑ j, tau i j * (#(U i) * (#(univ \ w j) - #(U j))) := by
    intro U hU; rw [← cut_lex G _ U hU]
    exact hs _ fun x hx => by
      simp only [glue, mem_filter, mem_univ, true_and] at hx ⊢; exact hU _ hx
  have cA : ∀ i, (#(univ \ w i) : ℤ) = Fintype.card V - #(w i) := by
    intro i; rw [Finset.cast_card_sdiff (subset_univ _), Finset.card_univ]
  have z1 : ∀ A : Finset V, cut G A A = 0 := by intro A; simp [cut]
  have z2 : ∀ A : Finset V, cut G A ∅ = 0 := by intro A; simp [cut]
  have K : ∀ p : Fin 7 → Bool, 0 ≤ ∑ i, ∑ j, tau i j *
      ((if p i then (#(univ \ w i) : ℤ) else 0) * (if p j then 0 else (#(univ \ w j) : ℤ))) := by
    intro p
    have := H (fun i => if p i then univ \ w i else ∅) (by intro i; split_ifs <;> simp)
    rw [Finset.sum_eq_zero, zero_add] at this
    · convert this using 7 with i _ j _
      · split_ifs <;> simp
      · split_ifs <;> simp
    · intro i _; split_ifs
      · exact z1 _
      · exact z2 _
  obtain ⟨a, ha⟩ : ∃ a : Fin 7 → ℤ, ∀ i, (#(univ \ w i) : ℤ) = a i := ⟨_, fun _ => rfl⟩
  have ha' : ∀ i, (#(w i) : ℤ) = Fintype.card V - a i := by intro i; rw [← ha, cA]; ring
  simp_rw [ha] at K
  have D := dichotomy (Fintype.card V) a (by intro i; have := ha' i; have : (0 : ℤ) ≤ #(w i) := Int.natCast_nonneg _
                                             linarith)
    (by have := K ![false, false, true, false, true, false, true]
        simp [Fin.sum_univ_succ, tau] at this; linarith)
    (by have := K ![true, false, false, true, false, true, false]
        simp [Fin.sum_univ_succ, tau] at this; linarith)
    (by have := K ![false, true, false, false, true, false, true]
        simp [Fin.sum_univ_succ, tau] at this; linarith)
    (by have := K ![true, false, true, false, false, true, false]
        simp [Fin.sum_univ_succ, tau] at this; linarith)
    (by have := K ![false, true, false, true, false, false, true]
        simp [Fin.sum_univ_succ, tau] at this; linarith)
    (by have := K ![true, false, true, false, true, false, false]
        simp [Fin.sum_univ_succ, tau] at this; linarith)
    (by have := K ![false, true, false, true, false, true, false]
        simp [Fin.sum_univ_succ, tau] at this; linarith)
  rcases D with D | D
  · -- the same number is deleted from every class
    have c1 : ∀ i, #(w i) = #(w 0) := by
      intro i; have h1 := ha' i; have h2 := ha' 0; rw [D i] at h1; omega
    have c2 : #W = 7 * #(w 0) := by
      have : (#W : ℤ) = 7 * #(w 0) := by
        rw [cW, Finset.sum_congr rfl fun i _ => by rw [c1 i]]; simp
      omega
    have c3 : (w 0).Nonempty := by
      rw [← Finset.card_pos]; have := hW.card_pos; omega
    have := h (w 0) c3 ((smax_induce_iff G _).2 fun U hU => ?_)
    · omega
    · have := H ![U, ∅, univ \ w 2, ∅, univ \ w 4, ∅, univ \ w 6] (by
        intro i; fin_cases i <;> simp
        simpa using hU)
      simp only [ha] at this
      simp [Fin.sum_univ_succ, tau, z1, z2, ha, D 1, D 2, D 3, D 4, D 5, D 6] at this
      linarith
  · simp_rw [← ha'] at D
    rw [← cW] at D; omega

omit [Fintype V] in
lemma cut_map {W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (e : G ≃g H) (A U : Finset V) :
    cut H (A.map e.toEquiv.toEmbedding) (U.map e.toEquiv.toEmbedding) = cut G A U := by
  have : A.map e.toEquiv.toEmbedding \ U.map e.toEquiv.toEmbedding = (A \ U).map e.toEquiv.toEmbedding := by
    ext x; simp [Finset.mem_map_equiv]
  rw [cut_eq, this, Finset.sum_map]; simp_rw [Finset.sum_map]
  unfold cut
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr (by ext; simp) fun v _ => ?_
  have h1 : (e u = e v) = (u = v) := propext e.injective.eq_iff
  have h2 : H.Adj (e u) (e v) = G.Adj u v := propext e.map_adj_iff
  change sg H (e u) (e v) = _
  unfold sg; rw [h1, h2]

/-- **Many deletions.** For every `k` there is an s-maximal graph with `7 ^ k` vertices from which one has to delete
at least `2 / 49` of the vertices before an s-maximal graph remains. -/
theorem many_deletions (k : ℕ) : ∃ G : SimpleGraph (Fin (7 ^ k)), SMaximal G ∧
    ∀ W : Set (Fin (7 ^ k)), W.Nonempty → SMaximal (G.induce Wᶜ) → 2 * 7 ^ k ≤ 49 * W.ncard := by
  obtain ⟨V, _, G, hc, hG, h⟩ : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), Fintype.card V = 7 ^ k ∧ SMaximal G ∧
      ∀ W : Finset V, W.Nonempty → SMaximal (G.induce ((univ \ W : Finset V) : Set V)) → 2 * Fintype.card V ≤ 49 * #W := by
    induction k with
    | zero =>
      refine ⟨Unit, inferInstance, ⊥, rfl, (smax_iff _).2 fun U => ?_, fun W hW _ => ?_⟩
      · unfold cut; exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by simp [sg]
      · have := hW.card_pos; simp; omega
    | succ k ih =>
      obtain ⟨V, _, G, hc, hG, h⟩ := ih
      have : Nonempty V := Fintype.card_pos_iff.1 (by rw [hc]; positivity)
      refine ⟨Fin 7 × V, inferInstance, lex G, ?_, smax_lex G hG, fun W hW hs => ?_⟩
      · rw [Fintype.card_prod, hc, Fintype.card_fin]; ring
      · rw [Fintype.card_prod, Fintype.card_fin]; exact step G h W hW (by convert hs)
  let e : V ≃ Fin (7 ^ k) := Fintype.equivFinOfCardEq hc
  let H : SimpleGraph (Fin (7 ^ k)) := G.comap e.symm
  let f : G ≃g H := ⟨e, by intro a b; simp [H]⟩
  have hu : ∀ U : Finset (Fin (7 ^ k)), U = (U.map e.symm.toEmbedding).map f.toEquiv.toEmbedding := by
    intro U; ext x; simp [Finset.mem_map_equiv, f]
  refine ⟨H, (smax_iff H).2 fun U => ?_, fun W hW hs => ?_⟩
  · have e1 : (univ : Finset (Fin (7 ^ k))) = univ.map f.toEquiv.toEmbedding := by simp
    rw [hu U, e1, cut_map]; exact (smax_iff G).1 hG _
  · have h1 : Wᶜ = ((univ \ W.toFinset : Finset _) : Set (Fin (7 ^ k))) := by ext; simp
    rw [h1, smax_induce_iff] at hs
    have := h (W.toFinset.map e.symm.toEmbedding) (by simpa using hW) ((smax_induce_iff G _).2 fun U hU => ?_)
    · rw [hc, Finset.card_map, ← Set.ncard_eq_toFinset_card'] at this; exact this
    · rw [← cut_map G H f]
      have e2 : (univ \ W.toFinset.map e.symm.toEmbedding).map f.toEquiv.toEmbedding = univ \ W.toFinset := by
        ext x; simp [Finset.mem_map_equiv, f]
      rw [e2]; apply hs
      rw [← e2]; exact Finset.map_subset_map.2 hU
end Many

end SwitchingMaximal

#print axioms SwitchingMaximal.orders
#print axioms SwitchingMaximal.seven
#print axioms SwitchingMaximal.many_deletions
