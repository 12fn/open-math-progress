import Mathlib

/-!
# 2-connected multigraphs whose Jacobian has small exponent

This file belongs to the paper "Finite abelian groups that are not critical groups of non-separable
maps". It contains Section 6 of the paper (graphs). Nothing about maps is proved here.

Graphs are finite, without loops, parallel edges allowed. The Jacobian (critical group, sandpile
group) of `G` is the group of integer functions on the vertices with sum 0, modulo the functions
`L f`, where `L f v = ∑ (f v - f u)` over all edges `vu` at `v`.

## Whose results
Most of the results formalised here were known before.
* The lists for the exponents 1, 2, 3: L. Gaudet, D. Jensen, D. Ranganathan, N. Wawrykow, T. Weisman,
  arXiv 1410.5144, and H. Lheem, D. Li, C. J. Quines, J. Zhang, arXiv 1910.06442.
* The lists for the exponents 4 and 5: contained in the classification of the connected regular
  matroids of Jacobian exponent at most five, announced in the abstract of A. Nifa,
  doi:10.5281/zenodo.23548043 (October 2026).
* The two counterexamples (exponent 8 for all paths with doubled vertices, and the group `(Z/8)^r` for
  every `r`): A. Nifa, doi:10.5281/zenodo.22859833 (20 September 2026). The proofs in this file are
  our own and were found later than those of Nifa. The results are Nifa's.

Only the abstracts of the two papers of Nifa have been read. They do not mention the group
`(Z/3)^r + Z/2` of `jac_three_two`.

## Main theorems
* `exponent_four_iff`: `G` is 2-connected with exponent 4 iff `G` is `C_4`, `B_4` or `K_4`.
* `exponent_five_iff`: `G` is 2-connected with exponent 5 iff `G` is `C_5`, `B_5`, the triangle with
  one doubled edge, or `K_5`. (`exponent_one_iff`, `exponent_two_iff`, `exponent_three_iff`: the
  smaller exponents.)
* `finiteConjecture_of_le_five`: for `k ≤ 5` only finitely many biconnected graphs have a Jacobian of
  exponent at most `k`. This is Conjecture 1.1 of arXiv 1910.06442 (made by M. Baker and
  F. Shokrieh) for these `k`.
* `jacExp_doubledPath`, `not_finiteConjecture`: Nifa's counterexample to that conjecture, for every
  `k ≥ 8`. The path with `n` vertices, each vertex doubled (`doubledPath n`), is simple and
  2-connected and has exponent 8 for all `n ≥ 3`. The cases `k = 6` and `k = 7` are not in this file.
* `jac_doubledPathPlus`, `not_rankConjecture_eight`: Nifa's counterexample to Conjecture 36 of
  arXiv 1410.5144, for `n = 8`. With one more edge inside the first pair the Jacobian is
  `(Z/8)^(n-1)`. (That this is the graph of Nifa is our reading: the numbers of vertices and edges
  agree with the abstract.)
* `jac_three_two`: if the Jacobian of a 2-connected graph is `(Z/3)^r + Z/2`, then `r ≤ 1` and `G` is
  `B_2`, `B_6` or `C_6`.

## Conventions
* `TwoConnected`: at least two vertices, connected, and connected after the removal of any one vertex.
  So two vertices with `n ≥ 1` parallel edges are 2-connected (one vertex remains, it is connected).
* `Biconnected`: connected, and the removal of any vertex does not disconnect. It differs from
  `TwoConnected` only for the graph with one vertex, which is biconnected but not 2-connected
  (`twoConnected_iff`). The two arXiv papers count this graph as biconnected.
* The empty graph is not connected.
* `jacExp` is `AddMonoid.exponent`, which is 0 if no positive number kills the group. For connected
  graphs this does not happen (`jacExp_ne_zero`).
* The names `lemma1_...` and `lemma2_...` come from an older numbering. They are Lemma 7 and Lemma 8 of
  the paper.
-/

open Finset

namespace JacobianExponent

universe u w

/-- A multigraph without loops on the vertex set `V`: `m u v` is the number of edges between `u`
and `v`. (Finiteness of `V` is assumed where it is needed.) -/
structure Multigraph (V : Type u) where
  m : V → V → ℕ
  symm : ∀ u v, m u v = m v u
  loopless : ∀ v, m v v = 0

namespace Multigraph

variable {V : Type u} {W : Type w}

/-- The underlying simple graph: `u`, `v` are adjacent if there is at least one edge. -/
def toSimple (G : Multigraph V) : SimpleGraph V where
  Adj u v := G.m u v ≠ 0
  symm := ⟨fun u v h => by rw [G.symm v u]; exact h⟩
  loopless := ⟨fun v h => h (G.loopless v)⟩

/-- Connected (and with at least one vertex). -/
def Connected (G : Multigraph V) : Prop := G.toSimple.Connected

/-- 2-connected: at least two vertices, connected, and still connected when any one vertex is
removed. -/
def TwoConnected [Fintype V] (G : Multigraph V) : Prop :=
  2 ≤ Fintype.card V ∧ G.Connected ∧ ∀ x : V, (G.toSimple.induce {x}ᶜ).Connected

/-- Biconnected: as `TwoConnected`, but the graph with one vertex is allowed. -/
def Biconnected (G : Multigraph V) : Prop :=
  G.Connected ∧ ∀ x : V, (G.toSimple.induce {x}ᶜ).Preconnected

/-- `G` and `H` are isomorphic: a bijection of the vertices that keeps all multiplicities. -/
def IsoTo (G : Multigraph V) (H : Multigraph W) : Prop :=
  ∃ σ : V ≃ W, ∀ u v, H.m (σ u) (σ v) = G.m u v

/-- The Laplacian: `L f v` is the sum of `f v - f u` over all edges `vu` at `v`. -/
def lap [Fintype V] (G : Multigraph V) : (V → ℤ) →+ (V → ℤ) where
  toFun f v := ∑ u, (G.m v u : ℤ) * (f v - f u)
  map_zero' := by ext v; simp
  map_add' f g := by
    ext v; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring

/-- The integer functions with sum 0. -/
def degZero (V : Type u) [Fintype V] : AddSubgroup (V → ℤ) where
  carrier := {D | ∑ v, D v = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at *
    omega
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, Pi.neg_apply, Finset.sum_neg_distrib] at *
    omega

/-- The Jacobian: functions with sum 0, modulo the image of the Laplacian. -/
abbrev Jac [Fintype V] (G : Multigraph V) : Type u :=
  degZero V ⧸ (G.lap.range.addSubgroupOf (degZero V))

/-- The exponent of the Jacobian. -/
noncomputable def jacExp [Fintype V] (G : Multigraph V) : ℕ := AddMonoid.exponent G.Jac

/-! ### The graphs in the theorems -/

/-- The degree: number of edges at `v`. -/
def deg [Fintype V] (G : Multigraph V) (v : V) : ℕ := ∑ u, G.m v u

/-- The number of edges: half the sum of the degrees (`two_mul_numEdges`). -/
def numEdges [Fintype V] (G : Multigraph V) : ℕ := (∑ v, G.deg v) / 2

/-- `B_n`: two vertices, `n` parallel edges. -/
def banana (n : ℕ) : Multigraph (Fin 2) where
  m i j := if i = j then 0 else n
  symm i j := by simp [eq_comm]
  loopless := by simp

/-- The cycle with `n` vertices (`n ≥ 2`; `cycle 2` is two parallel edges). -/
def cycle (n : ℕ) : Multigraph (Fin n) where
  m i j := if i = j then 0 else
    (if (i.val + 1) % n = j.val then 1 else 0) + (if (j.val + 1) % n = i.val then 1 else 0)
  symm i j := by simp only [eq_comm (a := i), add_comm]
  loopless := by simp

/-- The complete graph `K_n`. -/
def complete (n : ℕ) : Multigraph (Fin n) where
  m i j := if i = j then 0 else 1
  symm i j := by simp [eq_comm]
  loopless := by simp

/-- The triangle with one doubled edge. -/
def trianglePlus : Multigraph (Fin 3) where
  m := ![![0, 2, 1], ![2, 0, 1], ![1, 1, 0]]
  symm := by decide
  loopless := by decide

/-- The path with `n` vertices, every vertex doubled: `P_n[2K_1]`. -/
def doubledPath (n : ℕ) : Multigraph (Fin n × Fin 2) where
  m x y := if x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val then 1 else 0
  symm x y := by simp only [or_comm]
  loopless x := by simp

/-- `P_n[2K_1]` with one additional edge inside the first pair, between `(0,0)` and `(0,1)`. -/
def doubledPathPlus (n : ℕ) : Multigraph (Fin n × Fin 2) where
  m x y := (doubledPath n).m x y + if x.1.val = 0 ∧ y.1.val = 0 ∧ x.2 ≠ y.2 then 1 else 0
  symm x y := by rw [(doubledPath n).symm]; congr 2; simp only [eq_iff_iff, ne_comm (a := x.2)]; tauto
  loopless x := by simp [(doubledPath n).loopless]

/-! ### The conjectures -/

/-- Conjecture 1.1 of arXiv 1910.06442 for `k`: there is a finite set of graphs such that every
biconnected graph whose Jacobian has exponent at most `k` (and not 0) is isomorphic to one of
them. -/
def FiniteConjecture (k : ℕ) : Prop :=
  ∃ S : Set (Σ n : ℕ, Multigraph (Fin n)), S.Finite ∧
    ∀ (V : Type) [Fintype V] (G : Multigraph V),
      G.Biconnected → G.jacExp ≠ 0 → G.jacExp ≤ k → ∃ p ∈ S, G.IsoTo p.2

/-- The conjecture for `k`, as a bound on the number of vertices: there is an `N` such that every
2-connected graph whose Jacobian has exponent at most `k` (and not 0) has at most `N` vertices. -/
def BoundedConjecture (k : ℕ) : Prop :=
  ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : Multigraph V),
    G.TwoConnected → G.jacExp ≠ 0 → G.jacExp ≤ k → Fintype.card V ≤ N

/-- Conjecture 36 of arXiv 1410.5144 for `n`: there is a `K` such that for `k > K` no biconnected
graph has a Jacobian isomorphic to `(Z/n)^k`. -/
def RankConjecture (n : ℕ) : Prop :=
  ∃ K : ℕ, ∀ k, K < k → ¬ ∃ (V : Type) (_ : Fintype V) (G : Multigraph V),
    G.Biconnected ∧ Nonempty (G.Jac ≃+ (Fin k → ZMod n))

/-! ## Proofs -/

variable [Fintype V] {G : Multigraph V}

theorem lap_apply (f : V → ℤ) (v : V) : G.lap f v = ∑ u, (G.m v u : ℤ) * (f v - f u) := rfl

theorem pair_lap (f g : V → ℤ) : ∑ v, g v * G.lap f v = ∑ v, G.lap g v * f v := by
  have h : ∀ f g : V → ℤ, ∑ v, g v * G.lap f v
      = ∑ v, ∑ u, (G.m v u : ℤ) * (g v * f v) - ∑ v, ∑ u, (G.m v u : ℤ) * (g v * f u) := by
    intro f g
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [lap_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  have e : ∑ v, G.lap g v * f v = ∑ v, f v * G.lap g v :=
    Finset.sum_congr rfl fun v _ => mul_comm _ _
  rw [e, h, h]
  congr 1
  · exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by
      rw [G.symm]; ring

theorem sum_lap (f : V → ℤ) : ∑ v, G.lap f v = 0 := by
  have := pair_lap (G := G) f 1
  simp only [Pi.one_apply, one_mul] at this
  rw [this]
  simp [lap_apply]

theorem lap_mem (f : V → ℤ) : G.lap f ∈ degZero V := sum_lap f

/-- The class of a function with sum 0. -/
def cls (G : Multigraph V) (D : V → ℤ) (h : ∑ v, D v = 0) : G.Jac :=
  QuotientAddGroup.mk ⟨D, h⟩

theorem cls_surj (x : G.Jac) : ∃ D h, x = G.cls D h := by
  obtain ⟨⟨D, h⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨D, h, rfl⟩

theorem cls_eq_zero {D : V → ℤ} {h : ∑ v, D v = 0} : G.cls D h = 0 ↔ ∃ f, G.lap f = D := by
  unfold cls
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  exact Iff.rfl

theorem nsmul_cls (d : ℕ) {D : V → ℤ} {h : ∑ v, D v = 0} :
    d • G.cls D h = 0 ↔ ∃ f, G.lap f = fun v => (d : ℤ) * D v := by
  have h' : ∑ v, (d : ℤ) * D v = 0 := by rw [← Finset.mul_sum, h, mul_zero]
  have : d • G.cls D h = G.cls (fun v => (d : ℤ) * D v) h' := by
    unfold cls
    rw [← QuotientAddGroup.mk_nsmul]
    congr 1
  rw [this, cls_eq_zero]

/-- `d` kills the Jacobian. Equivalent to: the exponent divides `d` (`kills_iff_dvd`). -/
def Kills (G : Multigraph V) (d : ℕ) : Prop := ∀ x : G.Jac, d • x = 0

theorem kills_iff {d : ℕ} :
    G.Kills d ↔ ∀ D : V → ℤ, ∑ v, D v = 0 → ∃ f, G.lap f = fun v => (d : ℤ) * D v := by
  constructor
  · intro h D hD
    exact (nsmul_cls d (h := hD)).1 (h _)
  · intro h x
    obtain ⟨D, hD, rfl⟩ := cls_surj x
    exact (nsmul_cls d).2 (h D hD)

theorem kills_iff_dvd {d : ℕ} : G.Kills d ↔ G.jacExp ∣ d :=
  AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.symm

/-! connectivity as closed sets -/

omit [Fintype V] in
theorem Connected.closed (h : G.Connected) (S : Set V)
    (hS : ∀ u ∈ S, ∀ v, G.m u v ≠ 0 → v ∈ S) {s : V} (hs : s ∈ S) (y : V) : y ∈ S := by
  by_contra hy
  obtain ⟨p⟩ := h.preconnected s y
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart S hs hy
  exact h2 (hS _ h1 _ d.adj)

omit [Fintype V] in
theorem Biconnected.cut (h : G.Biconnected) (x : V) (S : Set V) (hx : x ∉ S)
    (hS : ∀ u ∈ S, ∀ v, G.m u v ≠ 0 → v ∈ S ∨ v = x) {s : V} (hs : s ∈ S) {y : V}
    (hy : y ∉ S) : y = x := by
  by_contra hne
  have hsx : s ≠ x := fun e => hx (e ▸ hs)
  obtain ⟨p⟩ := h.2 x ⟨s, hsx⟩ ⟨y, hne⟩
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart {z | (z : V) ∈ S} hs hy
  rcases hS _ h1 _ d.adj with h3 | h3
  · exact h2 h3
  · exact d.snd.2 h3

theorem TwoConnected.biconnected (h : G.TwoConnected) : G.Biconnected :=
  ⟨h.2.1, fun x => (h.2.2 x).preconnected⟩

/-! potentials -/
variable [DecidableEq V]

/-- `φ` is the potential for `d` units of current that enter at `a` and leave at `b`:
`Lφ = d[a] - d[b]` and `φ b = 0`. -/
structure IsPotential (G : Multigraph V) (d : ℕ) (a b : V) (φ : V → ℤ) : Prop where
  lap_eq : ∀ v, G.lap φ v = (if v = a then (d : ℤ) else 0) - (if v = b then (d : ℤ) else 0)
  base : φ b = 0

theorem Kills.exists_potential {d : ℕ} (h : G.Kills d) (a b : V) : ∃ φ, G.IsPotential d a b φ := by
  obtain ⟨f, hf⟩ := kills_iff.1 h (fun v => (if v = a then 1 else 0) - (if v = b then 1 else 0))
    (by simp)
  refine ⟨fun v => f v - f b, ⟨fun v => ?_, by simp⟩⟩
  have := congrFun hf v
  simp only [lap_apply] at this ⊢
  simp only [sub_sub_sub_cancel_right]
  rw [this]
  split_ifs <;> simp

variable {d : ℕ} {a b : V} {φ : V → ℤ}

/-- The potential of the reversed edge. -/
theorem IsPotential.symm (h : G.IsPotential d a b φ) :
    G.IsPotential d b a (fun v => φ a - φ v) := by
  refine ⟨fun v => ?_, by simp⟩
  have := h.lap_eq v
  rw [lap_apply] at this ⊢
  have e : ∑ u, (G.m v u : ℤ) * (φ a - φ v - (φ a - φ u)) = - ∑ u, (G.m v u : ℤ) * (φ v - φ u) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
  rw [e, this]; ring

/-- Lemma 7 (i), one half -/
theorem IsPotential.lt_top (hG : G.Biconnected) (hd : 0 < d) (hab : a ≠ b)
    (h : G.IsPotential d a b φ) : ∀ v, v ≠ a → φ v < φ a := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  obtain ⟨t, -, ht⟩ := Finset.exists_max_image Finset.univ φ ⟨a, Finset.mem_univ a⟩
  have ht' : ∀ v, φ v ≤ φ t := fun v => ht v (Finset.mem_univ v)
  have key : ∀ v, φ v = φ t → v ≠ a → v ≠ b ∧ ∀ u, G.m v u ≠ 0 → φ u = φ t := by
    intro v hv hva
    have h0 := h.lap_eq v
    rw [lap_apply, if_neg hva] at h0
    have hn : ∀ u ∈ Finset.univ, 0 ≤ (G.m v u : ℤ) * (φ v - φ u) := fun u _ =>
      mul_nonneg (by positivity) (by linarith [ht' u])
    have h1 := Finset.sum_nonneg hn
    have hvb : v ≠ b := by
      intro e; rw [if_pos e] at h0; linarith
    refine ⟨hvb, fun u hu => ?_⟩
    rw [if_neg hvb, sub_zero] at h0
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg hn).1 h0 u (Finset.mem_univ u)
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd (by exact_mod_cast h3) hu
    · linarith
  by_cases hex : ∃ s, φ s = φ t ∧ s ≠ a
  · obtain ⟨s, hs, hsa⟩ := hex
    exfalso
    have hb : b ∉ {v | φ v = φ t ∧ v ≠ a} := fun hb => (key b hb.1 hb.2).1 rfl
    refine hab (hG.cut a {v | φ v = φ t ∧ v ≠ a} (fun h => h.2 rfl) ?_ (s := s) ⟨hs, hsa⟩ hb).symm
    intro u hu v huv
    by_cases hva : v = a
    · exact Or.inr hva
    · exact Or.inl ⟨(key u hu.1 hu.2).2 v huv, hva⟩
  · push Not at hex
    have hta := hex t rfl
    intro v hv
    refine lt_of_le_of_ne (hta ▸ ht' v) fun e => hv (hex v (by rw [e, hta]))

theorem IsPotential.pos_bot (hG : G.Biconnected) (hd : 0 < d) (hab : a ≠ b)
    (h : G.IsPotential d a b φ) : ∀ v, v ≠ b → 0 < φ v := by
  intro v hv
  have := h.symm.lt_top hG hd hab.symm v hv
  simp only [h.base] at this
  linarith

theorem IsPotential.nonneg (hG : G.Biconnected) (hd : 0 < d) (hab : a ≠ b)
    (h : G.IsPotential d a b φ) (v : V) : 0 ≤ φ v := by
  by_cases hv : v = b
  · rw [hv, h.base]
  · exact (h.pos_bot hG hd hab v hv).le

theorem IsPotential.le_top (hG : G.Biconnected) (hd : 0 < d) (hab : a ≠ b)
    (h : G.IsPotential d a b φ) (v : V) : φ v ≤ φ a := by
  by_cases hv : v = a
  · rw [hv]
  · exact (h.lt_top hG hd hab v hv).le

/-- current leaving a set -/
theorem sum_lap_cut (f : V → ℤ) (S : Finset V) :
    ∑ v ∈ S, G.lap f v = ∑ v ∈ S, ∑ u ∈ Sᶜ, (G.m v u : ℤ) * (f v - f u) := by
  have h : ∑ v ∈ S, ∑ u ∈ S, (G.m v u : ℤ) * (f v - f u) = 0 := by
    have h1 : ∑ v ∈ S, ∑ u ∈ S, (G.m v u : ℤ) * (f v - f u)
        = - ∑ v ∈ S, ∑ u ∈ S, (G.m v u : ℤ) * (f v - f u) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun u _ => by rw [G.symm u v]; ring
    omega
  have h2 : ∀ v ∈ S, G.lap f v = ∑ u ∈ S, (G.m v u : ℤ) * (f v - f u)
      + ∑ u ∈ Sᶜ, (G.m v u : ℤ) * (f v - f u) := fun v _ => by
    rw [lap_apply, Finset.sum_add_sum_compl]
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, h, zero_add]

/-- Lemma 7 (ii) -/
theorem IsPotential.level_sum (h : G.IsPotential d a b φ) {j : ℤ} (h0 : 0 < j) (h1 : j ≤ φ a) :
    ∑ v with j ≤ φ v, ∑ u with φ u < j, (G.m v u : ℤ) * (φ v - φ u) = d := by
  have hc : (Finset.univ.filter fun v => j ≤ φ v)ᶜ = Finset.univ.filter fun u => φ u < j := by
    ext v; simp
  rw [← hc, ← sum_lap_cut, Finset.sum_congr rfl fun v _ => h.lap_eq v, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (by simpa using h1),
    if_neg (by simp [h.base, h0]), sub_zero]

/-- Lemma 7 (iii) -/
theorem IsPotential.reciprocity (hd : 0 < d) (h : G.IsPotential d a b φ) {a' b' : V} {ψ : V → ℤ}
    (h' : G.IsPotential d a' b' ψ) : ψ a - ψ b = φ a' - φ b' := by
  have h1 := pair_lap (G := G) φ ψ
  simp only [h.lap_eq, h'.lap_eq, mul_sub, sub_mul, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  apply mul_left_cancel₀ hd'
  linarith

/-- Lemma 7 (iv), Foster -/
theorem foster (hd : 0 < d) [Nonempty V] (φ : V → V → V → ℤ)
    (h : ∀ a b, G.IsPotential d a b (φ a b)) :
    ∑ a, ∑ b, (G.m a b : ℤ) * φ a b a = 2 * (d * (Fintype.card V - 1)) := by
  obtain ⟨r⟩ := ‹Nonempty V›
  have hw : ∀ a b, φ a b a = (φ a r a - φ a r b) + (φ b r b - φ b r a) := by
    intro a b
    have h1 := (h a b).reciprocity hd (h a r)
    have h2 := (h a b).reciprocity hd (h b r)
    have h3 := (h a b).base
    linarith
  have hs : ∑ a, ∑ b, (G.m a b : ℤ) * (φ a r a - φ a r b) = d * (Fintype.card V - 1) := by
    have : ∀ a, ∑ b, (G.m a b : ℤ) * (φ a r a - φ a r b) = d - if a = r then (d : ℤ) else 0 := by
      intro a
      have := (h a r).lap_eq a
      rwa [lap_apply, if_pos rfl] at this
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp; ring
  have hs' : ∑ a, ∑ b, (G.m a b : ℤ) * (φ b r b - φ b r a) = d * (Fintype.card V - 1) := by
    rw [Finset.sum_comm, ← hs]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [G.symm]
  rw [two_mul]
  nth_rewrite 1 [← hs]
  rw [← hs', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by rw [hw a b]; ring

/-- Lemma 7 (v) -/
theorem IsPotential.level_unique (hG : G.Biconnected) (h : G.IsPotential d a b φ) {j : ℤ}
    (h0 : 0 < j) (h1 : j < φ a) (x : V)
    (hx : ∀ v u, φ v = j → G.m v u ≠ 0 → φ u ≠ j → v = x) : ∀ v, φ v = j → v = x := by
  intro v hv
  by_contra hvx
  have cut := fun y => hG.cut x {z | φ z = j ∧ z ≠ x} (fun h => h.2 rfl) (by
    intro u hu z huz
    by_cases hzx : z = x
    · exact Or.inr hzx
    · refine Or.inl ⟨?_, hzx⟩
      by_contra hz
      exact hu.2 (hx u z hu.1 huz hz)) (s := v) ⟨hv, hvx⟩ (y := y)
  have ha := cut a (fun h => by have := h.1; omega)
  have hb := cut b (fun hh => by have := hh.1; rw [h.base] at this; omega)
  have := h.base
  rw [hb, ← ha] at this
  omega

theorem IsPotential.level_empty (hG : G.Biconnected) (h : G.IsPotential d a b φ) {j : ℤ}
    (h0 : 0 < j) (h1 : j < φ a)
    (hx : ∀ v u, φ v = j → G.m v u ≠ 0 → φ u = j) : ∀ v, φ v ≠ j := by
  intro v hv
  have := h.level_unique hG h0 h1 a (fun v u h1 h2 h3 => absurd (hx v u h1 h2) h3) v hv
  rw [this] at hv
  omega

/-! ### Lemma 8 -/

/-- current sum at `a`. -/
theorem IsPotential.sum_top (hab : a ≠ b) (h : G.IsPotential d a b φ) :
    ∑ u, (G.m a u : ℤ) * (φ a - φ u) = d := by
  have := h.lap_eq a
  rwa [lap_apply, if_pos rfl, if_neg hab, sub_zero] at this

theorem IsPotential.sum_bot (hab : a ≠ b) (h : G.IsPotential d a b φ) :
    ∑ u, (G.m b u : ℤ) * φ u = d := by
  have := h.symm.sum_top hab.symm
  simpa [h.base] using this

theorem IsPotential.sum_mid (h : G.IsPotential d a b φ) {v : V} (ha : v ≠ a) (hb : v ≠ b) :
    ∑ u, (G.m v u : ℤ) * (φ v - φ u) = 0 := by
  have := h.lap_eq v
  rwa [lap_apply, if_neg ha, if_neg hb, sub_zero] at this

omit [Fintype V] [DecidableEq V] in
theorem ne_of_edge (hab : G.m a b ≠ 0) : a ≠ b := fun e => hab (by rw [e, G.loopless])

theorem IsPotential.pos (hG : G.Biconnected) (hd : 0 < d) (hab : a ≠ b)
    (h : G.IsPotential d a b φ) : 0 < φ a := h.pos_bot hG hd hab a hab

/-- Lemma 8 (b) first half -/
theorem IsPotential.deg_le (hG : G.Biconnected) (hd : 0 < d) (hab : G.m a b ≠ 0)
    (h : G.IsPotential d a b φ) : (G.deg a : ℤ) + φ a ≤ d + 1 := by
  have hne := ne_of_edge hab
  have h1 := h.sum_top hne
  have h2 : ∑ u, ((G.m a u : ℤ) + if u = b then φ a - 1 else 0)
      ≤ ∑ u, (G.m a u : ℤ) * (φ a - φ u) := by
    refine Finset.sum_le_sum fun u _ => ?_
    have hm : (0 : ℤ) ≤ G.m a u := by positivity
    split_ifs with hu
    · subst hu
      have : (1 : ℤ) ≤ G.m a u := by exact_mod_cast Nat.pos_of_ne_zero hab
      rw [h.base]
      nlinarith [h.pos hG hd hne]
    · by_cases hua : u = a
      · subst hua; simp [G.loopless]
      · nlinarith [h.lt_top hG hd hne u hua]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), h1] at h2
  have : (G.deg a : ℤ) = ∑ u, (G.m a u : ℤ) := by simp [deg]
  linarith

/-- the current of the edges between a and b themselves -/
theorem IsPotential.mul_le (hG : G.Biconnected) (hd : 0 < d) (hab : a ≠ b)
    (h : G.IsPotential d a b φ) (T : Finset V) :
    ∑ u ∈ T, (G.m a u : ℤ) * (φ a - φ u) ≤ d := by
  rw [← h.sum_top hab]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ =>
    mul_nonneg (by positivity) (by linarith [h.le_top hG hd hab u])

/-- all neighbours of `a` in a set `T` if the currents to `T` already sum to `d`. -/
theorem IsPotential.nbr_of_sum (hG : G.Biconnected) (hd : 0 < d) (hab : a ≠ b)
    (h : G.IsPotential d a b φ) (T : Finset V)
    (hT : ∑ u ∈ T, (G.m a u : ℤ) * (φ a - φ u) = d) {u : V} (hu : G.m a u ≠ 0) : u ∈ T := by
  by_contra hn
  have h1 := h.mul_le hG hd hab (insert u T)
  rw [Finset.sum_insert hn, hT] at h1
  have h2 : (1 : ℤ) ≤ G.m a u := by exact_mod_cast Nat.pos_of_ne_zero hu
  have h3 := h.lt_top hG hd hab u (ne_of_edge hu).symm
  nlinarith

omit [Fintype V] in
theorem two_of_nbr (hG : G.Biconnected) (hab : a ≠ b) (h : ∀ v, G.m a v ≠ 0 → v = b) (v : V) :
    v = a ∨ v = b := by
  by_cases hv : v = a
  · exact Or.inl hv
  · exact Or.inr (hG.cut b {a} (by simpa using hab.symm)
      (fun u hu z hz => Or.inr (h z (by rw [Set.mem_singleton_iff.1 hu] at hz; exact hz)))
      (s := a) rfl (y := v) (by simpa using hv))

/-! ### the graphs -/

omit [Fintype V] in
theorem isoTo_banana (hab : a ≠ b) (hV : ∀ v, v = a ∨ v = b) : G.IsoTo (banana (G.m a b)) := by
  refine ⟨Equiv.ofBijective (fun v => if v = a then (0 : Fin 2) else 1) ⟨?_, ?_⟩, ?_⟩
  · intro u v huv
    rcases hV u with rfl | rfl <;> rcases hV v with rfl | rfl <;> simp_all
  · intro i
    fin_cases i
    · exact ⟨a, by simp⟩
    · exact ⟨b, by simp [hab.symm]⟩
  · intro u v
    rcases hV u with rfl | rfl <;> rcases hV v with rfl | rfl <;>
      simp_all [banana, G.loopless, G.symm]

/-- Lemma 8 (b) second half -/
theorem IsPotential.banana_of_one (hG : G.Biconnected) (hd : 0 < d) (hab : G.m a b ≠ 0)
    (h : G.IsPotential d a b φ) (h1 : φ a = 1) : G.IsoTo (banana d) := by
  have hne := ne_of_edge hab
  have hV : ∀ v, v = a ∨ v = b := by
    intro v
    by_contra hv
    push Not at hv
    have := h.lt_top hG hd hne v hv.1
    have := h.pos_bot hG hd hne v hv.2
    omega
  have hm : G.m a b = d := by
    have h2 := h.sum_top hne
    rw [Finset.sum_eq_single b] at h2
    · rw [h.base, h1] at h2; simpa using h2
    · intro u _ hu
      rcases hV u with rfl | rfl <;> simp_all
    · simp
  rw [← hm]
  exact isoTo_banana hne hV

/-- Lemma 8 (c) first half -/
theorem IsPotential.banana_of_top (hG : G.Biconnected) (hd : 0 < d) (hab : G.m a b ≠ 0)
    (h : G.IsPotential d a b φ) (h1 : φ a = d) : G.IsoTo (banana 1) := by
  have hne := ne_of_edge hab
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have h2 := h.mul_le hG hd hne {b}
  rw [Finset.sum_singleton, h.base, h1, sub_zero] at h2
  have hm : G.m a b = 1 := by
    have : (1 : ℤ) ≤ G.m a b := by exact_mod_cast Nat.pos_of_ne_zero hab
    have : (G.m a b : ℤ) = 1 := by nlinarith
    exact_mod_cast this
  have := isoTo_banana (G := G) hne (two_of_nbr hG hne fun v hv => by
    have := h.nbr_of_sum hG hd hne {b} (by simp [h.base, h1, hm]) hv
    simpa using this)
  rwa [hm] at this

/-! ### cycle -/

theorem exists_of_sum_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∑ i ∈ s, f i = 1) :
    ∃ i ∈ s, f i = 1 ∧ ∀ k ∈ s, k ≠ i → f k = 0 := by
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := s) (f := f) (by rw [h1]; simp)
  have hpos : 1 ≤ f i := by have := h0 i hi; omega
  rw [← Finset.add_sum_erase s f hi] at h1
  have hr : 0 ≤ ∑ k ∈ s.erase i, f k :=
    Finset.sum_nonneg fun k hk => h0 k (Finset.mem_of_mem_erase hk)
  have hr0 : ∑ k ∈ s.erase i, f k = 0 := by omega
  refine ⟨i, hi, by omega, fun k hk hki => ?_⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k hk => h0 k (Finset.mem_of_mem_erase hk)).1 hr0 k
    (Finset.mem_erase.2 ⟨hki, hk⟩)

theorem IsPotential.crossing (hab : G.m a b = 1)
    (h : G.IsPotential d a b φ) (h1 : φ a = d - 1) {j : ℤ} (hj : 0 < j) (hj' : j ≤ φ a) :
    ∃ p q, φ p = j ∧ φ q = j - 1 ∧ G.m p q = 1 ∧
      ∀ v u, j ≤ φ v → φ u < j → G.m v u ≠ 0 → (v = a ∧ u = b) ∨ (v = p ∧ u = q) := by
  have hs := h.level_sum hj hj'
  rw [← Finset.sum_product'] at hs
  have hmem : (a, b) ∈ (Finset.univ.filter fun v => j ≤ φ v) ×ˢ
      (Finset.univ.filter fun u => φ u < j) := by simp [hj', h.base, hj]
  rw [← Finset.add_sum_erase _ _ hmem] at hs
  simp only [hab, h.base, h1] at hs
  have hs2 := eq_sub_of_add_eq' hs
  rw [show (d : ℤ) - ((1 : ℕ) : ℤ) * (d - 1 - 0) = 1 by push_cast; ring] at hs2
  have hex := fun h0 => exists_of_sum_one _ _ h0 hs2
  obtain ⟨⟨p, q⟩, hpq, hone, hz⟩ := hex (fun i hi => by
    have hi := Finset.mem_of_mem_erase hi
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact mul_nonneg (by positivity) (by linarith [hi.1, hi.2]))
  have hpq := Finset.mem_of_mem_erase hpq
  simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hpq hone
  have hm : G.m p q = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hone with h | h
    · exact_mod_cast h
    · omega
  rw [hm] at hone
  refine ⟨p, q, by push_cast at hone; omega, by push_cast at hone; omega, hm, ?_⟩
  intro v u hv hu hvu
  by_contra hcon
  push Not at hcon
  have := hz (v, u) (by simp [hv, hu]; exact hcon.1) (fun e => by
    simp only [Prod.mk.injEq] at e; exact hcon.2 e.1 e.2)
  rcases mul_eq_zero.1 this with h | h
  · exact hvu (by exact_mod_cast h)
  · simp only at h; omega

/-- Lemma 8 (c) second half -/
theorem IsPotential.cycle_of_top (hG : G.Biconnected) (hd : 0 < d) (hab : G.m a b ≠ 0)
    (h : G.IsPotential d a b φ) (h1 : φ a = d - 1) : G.IsoTo (cycle d) := by
  have hne := ne_of_edge hab
  have hpos := h.pos hG hd hne
  obtain hd2 | hd3 : d = 2 ∨ 3 ≤ d := by omega
  · subst hd2
    obtain ⟨σ, hσ⟩ := h.banana_of_one hG hd hab (by simpa using h1)
    refine ⟨σ, fun u v => ?_⟩
    rw [← hσ]
    generalize σ u = i
    generalize σ v = k
    revert i k
    decide
  have hm : G.m a b = 1 := by
    have h2 := h.mul_le hG hd hne {b}
    rw [Finset.sum_singleton, h.base, h1, sub_zero] at h2
    have h3 : (1 : ℤ) ≤ G.m a b := by exact_mod_cast Nat.pos_of_ne_zero hab
    have : (G.m a b : ℤ) ≤ 1 := by nlinarith
    omega
  have hcr := fun (j : ℤ) => h.crossing hm h1 (j := j)
  -- one vertex on each level
  have hinj : ∀ u v, φ u = φ v → u = v := by
    have hb : ∀ v, φ v = 0 → v = b := fun v hv => by
      by_contra hvb; exact (h.pos_bot hG hd hne v hvb).ne' hv
    have ha : ∀ v, φ v = φ a → v = a := fun v hv => by
      by_contra hvb; exact (h.lt_top hG hd hne v hvb).ne hv
    intro u v huv
    by_cases hv0 : φ v = 0
    · rw [hb u (huv.trans hv0), hb v hv0]
    by_cases hva : φ v = φ a
    · rw [ha u (huv.trans hva), ha v hva]
    have hj0 : 0 < φ v := lt_of_le_of_ne (h.nonneg hG hd hne v) (Ne.symm hv0)
    have hja : φ v < φ a := lt_of_le_of_ne (h.le_top hG hd hne v) hva
    obtain ⟨p, q, hp, hq, hpq, hun⟩ := hcr (φ v) hj0 hja.le
    obtain ⟨p', q', hp', hq', hpq', hun'⟩ := hcr (φ v + 1) (by omega) (by omega)
    have hq'j : φ q' = φ v := by omega
    -- the vertex that receives current also sends current
    have hq'p : q' = p := by
      have hs := h.sum_mid (v := q') (fun e => by rw [e] at hq'j; omega)
        (fun e => by rw [e, h.base] at hq'j; omega)
      by_contra hcon
      have hle : ∀ x ∈ Finset.univ, (G.m q' x : ℤ) * (φ q' - φ x) ≤ 0 := by
        intro x _
        by_cases hx : G.m q' x = 0
        · simp [hx]
        · have : φ q' ≤ φ x := by
            by_contra hlt
            rcases hun q' x (by omega) (by omega) hx with e | e
            · rw [e.1] at hq'j; omega
            · exact hcon e.1
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
      have := (Finset.sum_eq_zero_iff_of_nonpos hle).1 hs p' (Finset.mem_univ _)
      rw [G.symm, hpq', hp', hq'j] at this
      norm_num at this
    have hU := h.level_unique hG hj0 hja p (by
      intro z x hz hzx hx
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · rcases hun z x (by omega) (by omega) hzx with e | e
        · rw [e.1] at hz; omega
        · exact e.1
      · rcases hun' x z (by omega) (by omega) (by rwa [G.symm]) with e | e
        · rw [e.2, h.base] at hz; omega
        · rw [e.2, hq'p])
    rw [hU u huv, hU v rfl]
  -- multiplicities
  have hdown : ∀ u v, φ v < φ u →
      G.m u v = if φ v + 1 = φ u ∨ (φ v = 0 ∧ φ u = φ a) then 1 else 0 := by
    intro u v huv
    obtain ⟨p, q, hp, hq, hpq, hun⟩ := hcr (φ u) (by have := h.nonneg hG hd hne v; omega)
      (h.le_top hG hd hne u)
    split_ifs with hc
    · rcases hc with hc | ⟨hc, hc'⟩
      · rw [hinj u p hp.symm, hinj v q (by omega), hpq]
      · rw [hinj u a hc', hinj v b (by rw [hc, h.base]), hm]
    · by_contra hz
      push Not at hc
      rcases hun u v le_rfl huv hz with e | e
      · exact hc.2 (by rw [e.2, h.base]) (by rw [e.1])
      · exact hc.1 (by rw [e.2]; omega)
  have hbd : ∀ v, (φ v).toNat < d := fun v => by
    have := h.le_top hG hd hne v; have := h.nonneg hG hd hne v; omega
  refine ⟨Equiv.ofBijective (fun v => (⟨(φ v).toNat, hbd v⟩ : Fin d)) ⟨?_, ?_⟩, ?_⟩
  · intro u v huv
    simp only [Fin.mk.injEq] at huv
    apply hinj
    have := h.nonneg hG hd hne v; have := h.nonneg hG hd hne u; omega
  · rintro ⟨j, hj⟩
    by_cases hj0 : j = 0
    · exact ⟨b, by simp [h.base, hj0]⟩
    · obtain ⟨p, -, hp, -⟩ := hcr j (by omega) (by omega)
      exact ⟨p, by simp [hp]⟩
  · have main : ∀ u v, φ v < φ u →
        (cycle d).m ⟨(φ u).toNat, hbd u⟩ ⟨(φ v).toNat, hbd v⟩ = G.m u v := by
      intro u v huv
      have h2 := h.nonneg hG hd hne v
      have h3 := h.le_top hG hd hne u
      have hne' : (φ u).toNat ≠ (φ v).toNat := by omega
      rw [hdown u v huv]
      simp only [cycle, Fin.mk.injEq, if_neg hne']
      have hvd : ((φ v).toNat + 1) % d = (φ v).toNat + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hvd]
      by_cases hu : φ u = φ a
      · have : (φ u).toNat + 1 = d := by omega
        rw [this, Nat.mod_self]
        split_ifs <;> omega
      · rw [Nat.mod_eq_of_lt (a := (φ u).toNat + 1) (by omega)]
        split_ifs <;> omega
    intro u v
    change (cycle d).m ⟨(φ u).toNat, hbd u⟩ ⟨(φ v).toNat, hbd v⟩ = G.m u v
    rcases lt_trichotomy (φ u) (φ v) with hlt | heq | hgt
    · rw [(cycle d).symm, main v u hlt, G.symm]
    · rw [hinj u v heq, G.loopless, (cycle d).loopless]
    · exact main u v hgt

/-! ### classification -/

omit [Fintype V] [DecidableEq V] in
theorem edge_pos {u v : V} (h : G.m u v ≠ 0) : (1 : ℤ) ≤ G.m u v := by
  exact_mod_cast Nat.pos_of_ne_zero h

omit [DecidableEq V] in
theorem deg_cast (v : V) : (G.deg v : ℤ) = ∑ u, (G.m v u : ℤ) := by simp [deg]

omit [DecidableEq V] in
theorem TwoConnected.exists_edge (h : G.TwoConnected) : ∃ a b, G.m a b ≠ 0 := by
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (α := V) (by have := h.1; omega)
  by_contra hcon
  push Not at hcon
  have := h.2.1.closed {a} (fun u _ v huv => absurd (hcon u v) huv) (s := a) rfl b
  exact hab this.symm

theorem isoTo_complete (hG : G.Connected) (hs : ∀ u v, G.m u v ≤ 1)
    (ht : ∀ a b, G.m a b ≠ 0 → ∀ u, u ≠ a → u ≠ b → G.m a u = G.m b u) (n : ℕ) (r : V)
    (hr : G.deg r + 1 = n) : G.IsoTo (complete n) := by
  have hall : ∀ r v, v ≠ r → G.m r v = 1 := by
    intro r v hv
    have := hG.closed {v | v = r ∨ G.m r v ≠ 0} (by
      rintro u (rfl | hu) z huz
      · exact Or.inr huz
      · by_cases hz : z = r
        · exact Or.inl hz
        · refine Or.inr ?_
          rw [ht r u hu z hz (ne_of_edge huz).symm]
          exact huz) (s := r) (Or.inl rfl) v
    rcases this with h | h
    · exact absurd h hv
    · have := hs r v; omega
  have hc : Fintype.card V = n := by
    have : G.deg r = Fintype.card V - 1 := by
      unfold deg
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), G.loopless, zero_add,
        Finset.sum_congr rfl fun v hv => hall r v (Finset.ne_of_mem_erase hv)]
      simp [Finset.card_erase_of_mem]
    have := Fintype.card_pos_iff.2 ⟨r⟩
    omega
  subst hc
  refine ⟨Fintype.equivFin V, fun u v => ?_⟩
  by_cases h : u = v
  · simp [h, complete, G.loopless]
  · simp [h, complete, hall u v (Ne.symm h)]

/-- potential 2: the third vertices are joined equally to both ends -/
theorem IsPotential.two (hG : G.Biconnected) (hd : 0 < d) (hab : a ≠ b)
    (h : G.IsPotential d a b φ) (h2 : φ a = 2) :
    (∀ x, x ≠ a → x ≠ b → φ x = 1 ∧ G.m a x = G.m b x) ∧ G.deg a + G.m a b = d := by
  have h1 : ∀ x, x ≠ a → x ≠ b → φ x = 1 := fun x hxa hxb => by
    have := h.lt_top hG hd hab x hxa
    have := h.pos_bot hG hd hab x hxb
    omega
  constructor
  · intro x hxa hxb
    refine ⟨h1 x hxa hxb, ?_⟩
    have hs := h.sum_mid hxa hxb
    have : ∑ u, (G.m x u : ℤ) * (φ x - φ u)
        = ∑ u, ((if u = b then (G.m x b : ℤ) else 0) - if u = a then (G.m x a : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hua : u = a
      · subst hua; simp [hab, h1 x hxa hxb, h2]
      · by_cases hub : u = b
        · subst hub; simp [hua, h1 x hxa hxb, h.base]
        · simp [hua, hub, h1 x hxa hxb, h1 u hua hub]
    rw [this] at hs
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hs
    rw [G.symm a, G.symm b]
    omega
  · have hs := h.sum_top hab
    have : ∑ u, (G.m a u : ℤ) * (φ a - φ u)
        = ∑ u, ((G.m a u : ℤ) + if u = b then (G.m a b : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hua : u = a
      · subst hua; simp [hab, G.loopless]
      · by_cases hub : u = b
        · subst hub; simp [h2, h.base]; ring
        · simp [hub, h1 u hua hub, h2]
    rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
      ← deg_cast] at hs
    exact_mod_cast hs

omit [DecidableEq V] in
theorem m_le_deg (a b : V) : G.m a b ≤ G.deg a :=
  Finset.single_le_sum (f := fun u => G.m a u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)

theorem m_add_m_le_deg {a b c : V} (h : b ≠ c) : G.m a b + G.m a c ≤ G.deg a := by
  have := Finset.sum_le_sum_of_subset (f := fun u => G.m a u) (Finset.subset_univ {b, c})
  rwa [Finset.sum_pair h] at this

/-- multiplicity times potential -/
theorem IsPotential.mul_le' (hG : G.Biconnected) (hd : 0 < d) (hab : a ≠ b)
    (h : G.IsPotential d a b φ) : (G.m a b : ℤ) * φ a ≤ d := by
  have := h.mul_le hG hd hab {b}
  rwa [Finset.sum_singleton, h.base, sub_zero] at this

theorem kills_one_classification (hG : G.TwoConnected) (hk : G.Kills 1) :
    G.IsoTo (banana 1) := by
  obtain ⟨a, b, hab⟩ := hG.exists_edge
  obtain ⟨φ, h⟩ := hk.exists_potential a b
  have hB := hG.biconnected
  have h1 := h.mul_le' hB one_pos (ne_of_edge hab)
  have h2 := h.pos hB one_pos (ne_of_edge hab)
  have h3 := edge_pos hab
  exact h.banana_of_one hB one_pos hab (by push_cast at h1; nlinarith)

theorem kills_two_classification (hG : G.TwoConnected) (hk : G.Kills 2) :
    G.IsoTo (banana 1) ∨ G.IsoTo (banana 2) := by
  obtain ⟨a, b, hab⟩ := hG.exists_edge
  obtain ⟨φ, h⟩ := hk.exists_potential a b
  have hB := hG.biconnected
  have h1 := h.mul_le' hB two_pos (ne_of_edge hab)
  have h2 := h.pos hB two_pos (ne_of_edge hab)
  have h3 := edge_pos hab
  obtain h4 | h4 : φ a = 1 ∨ φ a = 2 := by
    have : φ a ≤ 2 := by push_cast at h1; nlinarith
    omega
  · exact Or.inr (h.banana_of_one hB two_pos hab h4)
  · exact Or.inl (h.banana_of_top hB two_pos hab (by simpa using h4))

theorem kills_three_classification (hG : G.TwoConnected) (hk : G.Kills 3) :
    G.IsoTo (banana 1) ∨ G.IsoTo (banana 3) ∨ G.IsoTo (cycle 3) := by
  obtain ⟨a, b, hab⟩ := hG.exists_edge
  obtain ⟨φ, h⟩ := hk.exists_potential a b
  have hB := hG.biconnected
  have hd : 0 < 3 := by norm_num
  have h1 := h.mul_le' hB hd (ne_of_edge hab)
  have h2 := h.pos hB hd (ne_of_edge hab)
  have h3 := edge_pos hab
  obtain h4 | h4 | h4 : φ a = 1 ∨ φ a = 2 ∨ φ a = 3 := by
    have : φ a ≤ 3 := by push_cast at h1; nlinarith
    omega
  · exact Or.inr (Or.inl (h.banana_of_one hB hd hab h4))
  · exact Or.inr (Or.inr (h.cycle_of_top hB hd hab (by simpa using h4)))
  · exact Or.inl (h.banana_of_top hB hd hab (by simpa using h4))

theorem kills_four_classification (hG : G.TwoConnected) (hk : G.Kills 4) :
    G.IsoTo (banana 1) ∨ G.IsoTo (banana 2) ∨
      G.IsoTo (cycle 4) ∨ G.IsoTo (banana 4) ∨ G.IsoTo (complete 4) := by
  have hB := hG.biconnected
  have hd : 0 < 4 := by norm_num
  choose φ h using fun a b => hk.exists_potential a b
  by_cases hw : ∀ a b, G.m a b ≠ 0 → φ a b a = 2
  · by_cases hm : ∃ a b, 2 ≤ G.m a b
    · obtain ⟨a, b, hm⟩ := hm
      have hab : G.m a b ≠ 0 := by omega
      have hne := ne_of_edge hab
      have h1 := ((h a b).two hB hd hne (hw a b hab)).2
      have h2 := m_le_deg (G := G) a b
      have h3 : G.m a b = 2 := by omega
      refine Or.inr (Or.inl ?_)
      have hi := isoTo_banana (G := G) hne (two_of_nbr hB hne fun v hv => by
        by_contra hvb
        have := m_add_m_le_deg (G := G) (a := a) hvb
        omega)
      rwa [h3] at hi
    · push Not at hm
      obtain ⟨a, b, hab⟩ := hG.exists_edge
      refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
      refine isoTo_complete hG.2.1 (fun u v => by have := hm u v; omega) ?_ 4 a ?_
      · intro a b hab u hua hub
        exact (((h a b).two hB hd (ne_of_edge hab) (hw a b hab)).1 u hua hub).2
      · have := ((h a b).two hB hd (ne_of_edge hab) (hw a b hab)).2
        have := hm a b
        omega
  · push Not at hw
    obtain ⟨a, b, hab, hw⟩ := hw
    have h1 := (h a b).mul_le' hB hd (ne_of_edge hab)
    have h2 := (h a b).pos hB hd (ne_of_edge hab)
    have h3 := edge_pos hab
    obtain h4 | h4 | h4 : φ a b a = 1 ∨ φ a b a = 3 ∨ φ a b a = 4 := by
      have : φ a b a ≤ 4 := by push_cast at h1; nlinarith
      omega
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((h a b).banana_of_one hB hd hab h4))))
    · exact Or.inr (Or.inr (Or.inl ((h a b).cycle_of_top hB hd hab (by simpa using h4))))
    · exact Or.inl ((h a b).banana_of_top hB hd hab (by simpa using h4))

/-! ### exponent 5 -/

/-- a doubled edge of potential 2 for d = 5 gives the triangle with one doubled edge -/
theorem IsPotential.trianglePlus_of_double (hG : G.Biconnected) (hab : G.m a b = 2)
    (h : G.IsPotential 5 a b φ) (h2 : φ a = 2) : G.IsoTo trianglePlus := by
  have hd : 0 < 5 := by norm_num
  have hne : a ≠ b := ne_of_edge (by omega : G.m a b ≠ 0)
  obtain ⟨ht, hdeg⟩ := h.two hG hd hne h2
  have hx : ∃ x, x ≠ b ∧ G.m a x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : G.deg a = G.m a b := Finset.sum_eq_single b (fun u _ hu => hcon u hu) (by simp)
    omega
  obtain ⟨x, hxb, hax⟩ := hx
  have hxa : x ≠ a := (ne_of_edge hax).symm
  have hax1 : G.m a x = 1 := by
    have := m_add_m_le_deg (G := G) (a := a) hxb.symm
    omega
  have hbx1 : G.m b x = 1 := by rw [← (ht x hxa hxb).2, hax1]
  have hrest : ∀ u, u ≠ b → u ≠ x → G.m a u = 0 := by
    intro u hub hux
    have h1 := Finset.sum_le_sum_of_subset (f := fun u => G.m a u) (Finset.subset_univ {b, x, u})
    rw [Finset.sum_insert (by simp [hxb.symm, hub.symm]), Finset.sum_pair hux.symm] at h1
    change _ ≤ G.deg a at h1
    omega
  have hV : ∀ v, v = a ∨ v = b ∨ v = x := by
    intro v
    by_contra hcon
    push Not at hcon
    refine hcon.2.2 (hG.cut x {a, b} (by simp [hxa, hxb]) ?_ (s := a) (by simp) (y := v)
      (by simp [hcon.1, hcon.2.1]))
    intro u hu z huz
    by_cases hza : z = a
    · simp [hza]
    by_cases hzb : z = b
    · simp [hzb]
    by_contra hz
    push Not at hz
    have h0 := hrest z hzb hz.2
    rcases hu with rfl | hu
    · exact huz h0
    · rw [Set.mem_singleton_iff.1 hu, ← (ht z hza hzb).2] at huz
      exact huz h0
  have hba : G.m b a = 2 := by rw [G.symm, hab]
  have hxa1 : G.m x a = 1 := by rw [G.symm, hax1]
  have hxb1 : G.m x b = 1 := by rw [G.symm, hbx1]
  obtain ⟨g, ga, gb, gx⟩ : ∃ g : V → Fin 3, g a = 0 ∧ g b = 1 ∧ g x = 2 :=
    ⟨fun v => if v = a then 0 else if v = b then 1 else 2, by simp, by simp [hne.symm],
      by simp [hxa, hxb]⟩
  refine ⟨Equiv.ofBijective g ⟨?_, ?_⟩, ?_⟩
  · intro u v huv
    rcases hV u with e | e | e <;> rcases hV v with e' | e' | e' <;> rw [e, e'] at huv ⊢ <;>
      simp [ga, gb, gx] at huv
  · intro i
    fin_cases i
    · exact ⟨a, ga⟩
    · exact ⟨b, gb⟩
    · exact ⟨x, gx⟩
  · intro u v
    change trianglePlus.m (g u) (g v) = _
    rcases hV u with e | e | e <;> rcases hV v with e' | e' | e' <;> rw [e, e'] <;>
      simp only [ga, gb, gx, G.loopless, hab, hba, hax1, hbx1, hxa1, hxb1] <;> rfl

/-- an edge of potential 3 in a graph without parallel edges, d = 5 -/
theorem IsPotential.three (hG : G.Biconnected) (hs : ∀ u v, G.m u v ≤ 1) (hab : G.m a b ≠ 0)
    (h : G.IsPotential 5 a b φ) (h3 : φ a = 3) :
    (∀ x, x ≠ b → G.m a x ≠ 0 → φ x = 2) ∧ G.deg a = 3 := by
  have hd : 0 < 5 := by norm_num
  have hne := ne_of_edge hab
  have hm1 : ∀ {u v}, G.m u v ≠ 0 → G.m u v = 1 := fun {u v} h => by have := hs u v; omega
  have hlt := h.lt_top hG hd hne
  have hpos := h.pos_bot hG hd hne
  have key : ∀ x, x ≠ b → G.m a x ≠ 0 → φ x = 2 := by
    intro x hxb hax
    have hxa := (ne_of_edge hax).symm
    by_contra hx2
    have hx1 : φ x = 1 := by have := hlt x hxa; have := hpos x hxb; omega
    have hN : ∀ {u}, G.m a u ≠ 0 → u = b ∨ u = x := fun {u} hu => by
      have := h.nbr_of_sum hG hd hne {b, x} (by
        rw [Finset.sum_pair hxb.symm, h3, h.base, hx1, hm1 hab, hm1 hax]; norm_num) hu
      simpa using this
    have hempty := h.level_empty hG (j := 2) (by norm_num) (by omega) (by
      intro v u hv hvu
      have hva : v ≠ a := fun e => by rw [e] at hv; omega
      have hvb : v ≠ b := fun e => by rw [e, h.base] at hv; omega
      have hsum := h.sum_mid hva hvb
      have hnn : ∀ u ∈ Finset.univ, 0 ≤ (G.m v u : ℤ) * (φ v - φ u) := by
        intro u _
        by_cases hu : G.m v u = 0
        · simp [hu]
        · have hua : u ≠ a := fun e => by
            rw [e, G.symm] at hu
            rcases hN hu with e | e
            · exact hvb e
            · rw [e] at hv; omega
          have := hlt u hua
          exact mul_nonneg (by positivity) (by omega)
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum u (Finset.mem_univ _)
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (by exact_mod_cast h) hvu
      · omega)
    have hsum := h.sum_mid hxa hxb
    have : ∑ u, (G.m x u : ℤ) * (φ x - φ u)
        = ∑ u, ((if u = b then (G.m x b : ℤ) else 0) - if u = a then 2 else 0) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hua : u = a
      · subst hua; rw [G.symm, hm1 hax]; simp [hne, hx1, h3]
      · by_cases hub : u = b
        · subst hub; simp [hua, hx1, h.base]
        · have h1 := hlt u hua
          have h2 := hpos u hub
          have h4 := hempty u
          have : φ u = 1 := by omega
          simp [hua, hub, hx1, this]
    rw [this] at hsum
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hsum
    have := hs x b
    omega
  refine ⟨key, ?_⟩
  have hsum := h.sum_top hne
  have : ∑ u, (G.m a u : ℤ) * (φ a - φ u) = ∑ u, ((G.m a u : ℤ) + if u = b then 2 else 0) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hub : u = b
    · subst hub; simp [h.base, h3, hm1 hab]
    · by_cases hu : G.m a u = 0
      · simp [hu, hub]
      · simp [hub, key u hub hu, h3]
  rw [this, Finset.sum_add_distrib, ← deg_cast] at hsum
  simp at hsum
  omega

/-- Step 5: not all edges have potential 3. -/
theorem not_all_three (hG : G.Biconnected) (hs : ∀ u v, G.m u v ≤ 1) (hab : G.m a b ≠ 0)
    (φ : V → V → V → ℤ) (h : ∀ a b, G.IsPotential 5 a b (φ a b))
    (h3 : ∀ a b, G.m a b ≠ 0 → φ a b a = 3) : False := by
  have hd : 0 < 5 := by norm_num
  have hsym : ∀ {u v}, G.m u v ≠ 0 → G.m v u ≠ 0 := fun {u v} h => by rwa [G.symm]
  have hm1 : ∀ {u v}, G.m u v ≠ 0 → G.m u v = 1 := fun {u v} h => by have := hs u v; omega
  have hA : ∀ {a b x}, G.m a b ≠ 0 → x ≠ b → G.m a x ≠ 0 → φ a b x = 2 :=
    fun {a b x} hab hx hax => ((h a b).three hG hs hab (h3 a b hab)).1 x hx hax
  have hB : ∀ {a b x}, G.m a b ≠ 0 → x ≠ a → G.m b x ≠ 0 → φ a b x = 1 :=
    fun {a b x} hab hx hbx => by
      have := ((h a b).symm.three hG hs (hsym hab) (by
        simp only [(h a b).base, h3 a b hab, sub_zero])).1 x hx hbx
      simp only [h3 a b hab] at this
      omega
  have hdeg : ∀ {a b}, G.m a b ≠ 0 → G.deg a = 3 :=
    fun {a b} hab => ((h a b).three hG hs hab (h3 a b hab)).2
  -- no triangles
  have htri : ∀ {a b c}, G.m a b ≠ 0 → G.m b c ≠ 0 → G.m a c ≠ 0 → False := by
    intro a b c hab hbc hac
    have h1 := hA hab (ne_of_edge hbc).symm hac
    have h2 := hB hab (ne_of_edge hac).symm hbc
    omega
  -- the neighbours of a vertex
  have hN : ∀ {a b}, G.m a b ≠ 0 → ∃ c c', c ≠ b ∧ c' ≠ b ∧ c ≠ c' ∧
      G.m a c ≠ 0 ∧ G.m a c' ≠ 0 ∧ ∀ u, G.m a u ≠ 0 → u = b ∨ u = c ∨ u = c' := by
    intro a b hab
    have hcard : (Finset.univ.filter fun u => G.m a u ≠ 0).card = 3 := by
      rw [← hdeg hab, Finset.card_filter]
      exact Finset.sum_congr rfl fun u _ => by have := hs a u; split_ifs <;> omega
    have hbm : b ∈ Finset.univ.filter fun u => G.m a u ≠ 0 := by simpa using hab
    have hc2 := Finset.card_erase_of_mem hbm
    rw [hcard] at hc2
    obtain ⟨c, c', hcc, he⟩ := Finset.card_eq_two.1 hc2
    have hiff : ∀ u, (u ≠ b ∧ G.m a u ≠ 0) ↔ (u = c ∨ u = c') := by
      intro u
      have := Finset.ext_iff.1 he u
      simpa using this
    refine ⟨c, c', ((hiff c).2 (Or.inl rfl)).1, ((hiff c').2 (Or.inr rfl)).1, hcc,
      ((hiff c).2 (Or.inl rfl)).2, ((hiff c').2 (Or.inr rfl)).2, fun u hu => ?_⟩
    by_cases hub : u = b
    · exact Or.inl hub
    · exact Or.inr ((hiff u).1 ⟨hub, hu⟩)
  have hne := ne_of_edge hab
  have hlt := (h a b).lt_top hG hd hne
  have hpos := (h a b).pos_bot hG hd hne
  have haa := h3 a b hab
  -- a neighbour c of a: one more neighbour on level 2
  have hC : ∀ c, c ≠ b → G.m a c ≠ 0 → ∃ z, G.m c z ≠ 0 ∧ φ a b z = 2 ∧
      ∀ u, G.m c u ≠ 0 → φ a b u = 2 → u = z := by
    intro c hcb hac
    have hc2 := hA hab hcb hac
    have hca := (ne_of_edge hac).symm
    obtain ⟨y, z, hya, hza, hyz, hcy, hcz, hall⟩ := hN (hsym hac)
    have hsum := (h a b).sum_mid hca hcb
    rw [← Finset.sum_subset (Finset.subset_univ {a, y, z}) (by
      intro u _ hu
      by_cases hcu : G.m c u = 0
      · simp [hcu]
      · exact absurd (hall u hcu) (by simpa using hu)),
      Finset.sum_insert (by simp [hya.symm, hza.symm]), Finset.sum_pair hyz,
      hm1 (hsym hac), hm1 hcy, hm1 hcz, haa, hc2] at hsum
    have hnb : ∀ u, G.m c u ≠ 0 → u ≠ b := fun u hu e =>
      htri hab (hsym (e ▸ hu)) hac
    have := hlt y hya
    have := hlt z hza
    have := hpos y (hnb y hcy)
    have := hpos z (hnb z hcz)
    push_cast at hsum
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ : (φ a b y = 1 ∧ φ a b z = 2) ∨ (φ a b y = 2 ∧ φ a b z = 1) := by
      omega
    · refine ⟨z, hcz, h2, fun u hu hu2 => ?_⟩
      rcases hall u hu with rfl | rfl | rfl
      · omega
      · omega
      · rfl
    · refine ⟨y, hcy, h1, fun u hu hu2 => ?_⟩
      rcases hall u hu with rfl | rfl | rfl
      · omega
      · rfl
      · omega
  obtain ⟨c₁, c₂, hc₁b, hc₂b, hcc, hac₁, hac₂, hNa⟩ := hN hab
  obtain ⟨z₁, hcz₁, hz₁, hu₁⟩ := hC c₁ hc₁b hac₁
  obtain ⟨z₂, hcz₂, hz₂, hu₂⟩ := hC c₂ hc₂b hac₂
  have hno : G.m c₁ c₂ = 0 := by
    by_contra hcon; exact htri hac₁ hcon hac₂
  have hno' : G.m c₂ c₁ = 0 := by rw [G.symm, hno]
  let R : Finset V := Finset.univ.filter fun v => φ a b v = 2 ∧ v ≠ c₁ ∧ v ≠ c₂
  have hzR₁ : z₁ ∈ R := by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hz₁, (ne_of_edge hcz₁).symm, fun e => hcz₁ (e ▸ hno)⟩
  have hzR₂ : z₂ ∈ R := by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hz₂, fun e => hcz₂ (e ▸ hno'), (ne_of_edge hcz₂).symm⟩
  have hc₁R : c₁ ∉ R := by simp [R]
  have hc₂R : c₂ ∉ R := by simp [R]
  -- the edges that leave R
  have hleave : ∀ v ∈ R, ∀ u ∉ R, G.m v u ≠ 0 → (v = z₁ ∧ u = c₁) ∨ (v = z₂ ∧ u = c₂) := by
    intro v hv u hu hvu
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hv hu
    obtain ⟨hv2, hv₁, hv₂⟩ := hv
    have hva : v ≠ a := fun e => by rw [e] at hv2; omega
    have hvb : v ≠ b := fun e => by rw [e, (h a b).base] at hv2; omega
    have hsum := (h a b).sum_mid hva hvb
    have hnn : ∀ u ∈ Finset.univ, 0 ≤ (G.m v u : ℤ) * (φ a b v - φ a b u) := by
      intro u _
      by_cases hu : G.m v u = 0
      · simp [hu]
      · have hua : u ≠ a := fun e => by
          rcases hNa v (hsym (e ▸ hu)) with e | e | e
          · exact hvb e
          · exact hv₁ e
          · exact hv₂ e
        have := hlt u hua
        exact mul_nonneg (by positivity) (by omega)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum u (Finset.mem_univ _)
    have hu2 : φ a b u = 2 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd (by exact_mod_cast h) hvu
      · omega
    by_cases hu1 : u = c₁
    · subst hu1; exact Or.inl ⟨hu₁ v (hsym hvu) hv2, rfl⟩
    · by_cases hu2' : u = c₂
      · subst hu2'; exact Or.inr ⟨hu₂ v (hsym hvu) hv2, rfl⟩
      · exact absurd ⟨hu2, hu1, hu2'⟩ hu
  -- the potential of the edge z₁ c₁
  have hzc := hsym hcz₁
  have hψ := h z₁ c₁
  have hψ3 := h3 z₁ c₁ hzc
  have hcut := sum_lap_cut (G := G) (φ z₁ c₁) R
  rw [Finset.sum_congr rfl fun v _ => hψ.lap_eq v, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq', if_pos hzR₁, if_neg hc₁R] at hcut
  have hterm : ∀ v ∈ R, ∑ u ∈ Rᶜ, (G.m v u : ℤ) * (φ z₁ c₁ v - φ z₁ c₁ u)
      = (if v = z₁ then 3 else 0) + (if v = z₂ then φ z₁ c₁ z₂ - φ z₁ c₁ c₂ else 0) := by
    intro v hv
    have : ∀ u ∈ Rᶜ, (G.m v u : ℤ) * (φ z₁ c₁ v - φ z₁ c₁ u)
        = (if u = c₁ then (if v = z₁ then 3 else 0) else 0)
          + (if u = c₂ then (if v = z₂ then φ z₁ c₁ z₂ - φ z₁ c₁ c₂ else 0) else 0) := by
      intro u hu
      by_cases hu1 : u = c₁
      · subst hu1
        by_cases hv1 : v = z₁
        · subst hv1; simp [hm1 hzc, hψ3, hψ.base, hcc]
        · have : G.m v u = 0 := by
            by_contra hcon
            rcases hleave v hv u (Finset.mem_compl.1 hu) hcon with e | e
            · exact hv1 e.1
            · exact hcc e.2
          simp [this, hv1, hcc]
      · by_cases hu2 : u = c₂
        · subst hu2
          by_cases hv1 : v = z₂
          · subst hv1; simp [hm1 (hsym hcz₂), hcc.symm]
          · have : G.m v u = 0 := by
              by_contra hcon
              rcases hleave v hv u (Finset.mem_compl.1 hu) hcon with e | e
              · exact hcc e.2.symm
              · exact hv1 e.1
            simp [this, hv1, hcc.symm]
        · have : G.m v u = 0 := by
            by_contra hcon
            rcases hleave v hv u (Finset.mem_compl.1 hu) hcon with e | e
            · exact hu1 e.2
            · exact hu2 e.2
          simp [this, hu1, hu2]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      if_pos (Finset.mem_compl.2 hc₁R), if_pos (Finset.mem_compl.2 hc₂R)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos hzR₁, if_pos hzR₂] at hcut
  have hzcne := ne_of_edge hzc
  have l1 := hψ.pos_bot hG hd hzcne c₂ hcc.symm
  by_cases hzz : z₂ = z₁
  · have := hA hzc hcc.symm (hzz ▸ hsym hcz₂)
    rw [hzz, hψ3, this] at hcut
    norm_num at hcut
  · have l2 := hψ.lt_top hG hd hzcne z₂ hzz
    push_cast at hcut
    omega

theorem kills_five_classification (hG : G.TwoConnected) (hk : G.Kills 5) :
    G.IsoTo (banana 1) ∨ G.IsoTo (cycle 5) ∨ G.IsoTo (banana 5) ∨
      G.IsoTo trianglePlus ∨ G.IsoTo (complete 5) := by
  have hB := hG.biconnected
  have hd : 0 < 5 := by norm_num
  choose φ h using fun a b => hk.exists_potential a b
  have hmul := fun {a b} (hab : G.m a b ≠ 0) => (h a b).mul_le' hB hd (ne_of_edge hab)
  have hpos := fun {a b} (hab : G.m a b ≠ 0) => (h a b).pos hB hd (ne_of_edge hab)
  by_cases hw : ∀ a b, G.m a b ≠ 0 → φ a b a = 2 ∨ φ a b a = 3
  · by_cases hm : ∃ a b, 2 ≤ G.m a b
    · obtain ⟨a, b, hm⟩ := hm
      have hab : G.m a b ≠ 0 := by omega
      have h1 := hmul hab
      have hm' : (2 : ℤ) ≤ G.m a b := by exact_mod_cast hm
      rcases hw a b hab with h2 | h2
      · rw [h2] at h1
        exact Or.inr (Or.inr (Or.inr (Or.inl
          ((h a b).trianglePlus_of_double hB (by push_cast at h1; omega) h2))))
      · rw [h2] at h1; push_cast at h1; omega
    · push Not at hm
      have hs : ∀ u v, G.m u v ≤ 1 := fun u v => by have := hm u v; omega
      by_cases h3 : ∀ a b, G.m a b ≠ 0 → φ a b a = 3
      · obtain ⟨a, b, hab⟩ := hG.exists_edge
        exact (not_all_three hB hs hab φ h h3).elim
      · push Not at h3
        obtain ⟨a, b, hab, h3⟩ := h3
        have h2 : φ a b a = 2 := (hw a b hab).resolve_right h3
        have hdeg4 : ∀ {u v}, G.m u v ≠ 0 → φ u v u = 2 → G.deg u = 4 := fun {u v} huv h2 => by
          have := ((h u v).two hB hd (ne_of_edge huv) h2).2
          have := hs u v
          omega
        have h2' : ∀ u v, G.m u v ≠ 0 → G.deg u = 4 → φ u v u = 2 := fun u v huv hu => by
          rcases hw u v huv with h | h'
          · exact h
          · have := ((h u v).three hB hs huv h').2
            omega
        have hall : ∀ u, G.deg u = 4 := hG.2.1.closed {u | G.deg u = 4} (by
          intro u hu v huv
          have h4 := (h u v).two hB hd (ne_of_edge huv) (h2' u v huv hu)
          have hvu : G.m v u ≠ 0 := by rwa [G.symm]
          rcases hw v u hvu with h5 | h5
          · exact hdeg4 hvu h5
          · have h6 := (h u v).reciprocity hd (h v u)
            have h7 := h2' u v huv hu
            rw [(h u v).base, h7, (h v u).base, h5] at h6
            omega) (hdeg4 hab h2)
        refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
        refine isoTo_complete hG.2.1 hs ?_ 5 a (by rw [hall])
        intro a b hab u hua hub
        exact (((h a b).two hB hd (ne_of_edge hab) (h2' a b hab (hall a))).1 u hua hub).2
  · push Not at hw
    obtain ⟨a, b, hab, hw2, hw3⟩ := hw
    have h1 := hmul hab
    have h2 := hpos hab
    have h3 := edge_pos hab
    obtain h4 | h4 | h4 : φ a b a = 1 ∨ φ a b a = 4 ∨ φ a b a = 5 := by
      have : φ a b a ≤ 5 := by push_cast at h1; nlinarith
      omega
    · exact Or.inr (Or.inr (Or.inl ((h a b).banana_of_one hB hd hab h4)))
    · exact Or.inr (Or.inl ((h a b).cycle_of_top hB hd hab (by simpa using h4)))
    · exact Or.inl ((h a b).banana_of_top hB hd hab (by simpa using h4))

/-! ### isomorphic graphs -/

section Iso
variable {W : Type w} [Fintype W] [DecidableEq W] {H : Multigraph W}

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem IsoTo.symm (h : G.IsoTo H) : H.IsoTo G := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ.symm, fun u v => by rw [← hσ]; simp⟩

omit [DecidableEq V] [DecidableEq W] in
theorem IsoTo.kills (h : G.IsoTo H) (hk : G.Kills d) : H.Kills d := by
  obtain ⟨σ, hσ⟩ := h
  rw [kills_iff] at hk ⊢
  intro D hD
  obtain ⟨f, hf⟩ := hk (fun v => D (σ v)) (by rw [← hD]; exact σ.sum_comp D)
  refine ⟨fun w => f (σ.symm w), funext fun w => ?_⟩
  obtain ⟨v, rfl⟩ := σ.surjective w
  rw [← congrFun hf v, lap_apply, lap_apply, ← σ.sum_comp]
  exact Finset.sum_congr rfl fun u _ => by rw [hσ]; simp

omit [DecidableEq V] [DecidableEq W] in
theorem IsoTo.jacExp_eq (h : G.IsoTo H) : G.jacExp = H.jacExp :=
  Nat.dvd_antisymm (kills_iff_dvd.1 (h.symm.kills (kills_iff_dvd.2 dvd_rfl)))
    (kills_iff_dvd.1 (h.kills (kills_iff_dvd.2 dvd_rfl)))

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem IsoTo.connected (h : G.IsoTo H) (hG : G.Connected) : H.Connected := by
  obtain ⟨σ, hσ⟩ := h
  exact SimpleGraph.Connected.map (G := G.toSimple) (H := H.toSimple)
    ⟨σ, fun {a b} hab => by change H.m _ _ ≠ 0; rw [hσ]; exact hab⟩ σ.surjective hG

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem IsoTo.biconnected (h : G.IsoTo H) (hG : G.Biconnected) : H.Biconnected := by
  refine ⟨h.connected hG.1, ?_⟩
  obtain ⟨σ, hσ⟩ := h
  intro x
  refine SimpleGraph.Preconnected.map (G := G.toSimple.induce {σ.symm x}ᶜ)
    (H := H.toSimple.induce {x}ᶜ)
    ⟨fun v => ⟨σ v, fun e => v.2 (by
      rw [Set.mem_singleton_iff] at e ⊢; exact (σ.symm_apply_eq.2 e.symm).symm)⟩,
      fun {a b} hab => by change H.m (σ a) (σ b) ≠ 0; rw [hσ]; exact hab⟩ ?_ (hG.2 _)
  rintro ⟨w, hw⟩
  refine ⟨⟨σ.symm w, fun e => hw ?_⟩, ?_⟩
  · rw [Set.mem_singleton_iff] at e ⊢; exact σ.symm.injective e
  · apply Subtype.ext; exact σ.apply_symm_apply w

omit [DecidableEq V] in
theorem twoConnected_iff : G.TwoConnected ↔ 2 ≤ Fintype.card V ∧ G.Biconnected := by
  constructor
  · exact fun h => ⟨h.1, h.biconnected⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x => ?_⟩
    obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) x
    have : Nonempty ({x}ᶜ : Set V) := ⟨⟨y, hy⟩⟩
    exact ⟨h3 x⟩

omit [DecidableEq V] [DecidableEq W] in
theorem IsoTo.twoConnected (h : G.IsoTo H) (hG : G.TwoConnected) : H.TwoConnected := by
  rw [twoConnected_iff] at hG ⊢
  refine ⟨?_, h.biconnected hG.2⟩
  obtain ⟨σ, -⟩ := h
  rw [← Fintype.card_congr σ]; exact hG.1

end Iso

/-! ### certificates -/

theorem kills_of_cert (Q : V → V → ℤ) (c : V → ℤ)
    (hQ : ∀ i j, ∑ u, (G.m i u : ℤ) * (Q i j - Q u j) = (if i = j then (d : ℤ) else 0) + c i) :
    G.Kills d := by
  rw [kills_iff]
  intro D hD
  refine ⟨fun i => ∑ j, Q i j * D j, funext fun i => ?_⟩
  have : ∀ u, (G.m i u : ℤ) * (∑ j, Q i j * D j - ∑ j, Q u j * D j)
      = ∑ j, (G.m i u : ℤ) * (Q i j - Q u j) * D j := fun u => by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [lap_apply, Finset.sum_congr rfl fun u _ => this u, Finset.sum_comm,
    Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm,
    Finset.sum_congr rfl fun j _ => by rw [hQ i j, add_mul], Finset.sum_add_distrib,
    ← Finset.mul_sum, hD]
  simp

theorem dvd_of_cert (h : V → ℤ) (p q : V) (hpq : h p - h q = 1)
    (hl : ∀ v, (d : ℤ) ∣ G.lap h v) {k : ℕ} (hk : G.Kills k) : d ∣ k := by
  obtain ⟨f, hf⟩ := hk.exists_potential p q
  have h1 := pair_lap (G := G) f h
  simp only [hf.lap_eq, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h1
  rw [← sub_mul, hpq, one_mul] at h1
  have : (d : ℤ) ∣ k := by
    rw [h1]; exact Finset.dvd_sum fun v _ => Dvd.dvd.mul_right (hl v) _
  exact_mod_cast this

theorem jacExp_of_certs (Q : V → V → ℤ) (c : V → ℤ)
    (hQ : ∀ i j, ∑ u, (G.m i u : ℤ) * (Q i j - Q u j) = (if i = j then (d : ℤ) else 0) + c i)
    (h : V → ℤ) (p q : V) (hpq : h p - h q = 1)
    (hl : ∀ v, (d : ℤ) ∣ ∑ u, (G.m v u : ℤ) * (h v - h u)) : G.jacExp = d :=
  Nat.dvd_antisymm (kills_iff_dvd.1 (kills_of_cert Q c hQ))
    (dvd_of_cert h p q hpq hl (kills_iff_dvd.2 dvd_rfl))

open scoped Fin.NatCast Fin.CommRing in
/-- A graph on `Fin (k+2)` that contains the cycle `0, 1, ..., k+1, 0` is 2-connected. -/
theorem twoConnected_of_hamiltonian {k : ℕ} (H : Multigraph (Fin (k + 2)))
    (h : ∀ i, H.m i (i + 1) ≠ 0) : H.TwoConnected := by
  rw [twoConnected_iff]
  refine ⟨by simp, ⟨?_⟩, ?_⟩
  · have : ∀ t : ℕ, H.toSimple.Reachable 0 (t : Fin (k + 2)) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        refine ih.trans (SimpleGraph.Adj.reachable ?_)
        change H.m _ _ ≠ 0
        rw [Nat.cast_succ]; exact h _
    have h0 : ∀ v, H.toSimple.Reachable 0 v := fun v => by simpa using this v.val
    exact fun u v => (h0 u).symm.trans (h0 v)
  · intro x
    have hne : ∀ t : ℕ, t ≤ k → x + 1 + (t : Fin (k + 2)) ≠ x := by
      intro t ht e
      have h1 : ((t + 1 : ℕ) : Fin (k + 2)) = 0 := by
        push_cast
        have : x + ((t : Fin (k + 2)) + 1) = x + 0 := by rw [add_zero, add_comm _ 1, ← add_assoc, e]
        exact add_left_cancel this
      have h2 := congrArg Fin.val h1
      rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)] at h2
      simp at h2
    have hr : ∀ t : ℕ, ∀ ht : t ≤ k, (H.toSimple.induce {x}ᶜ).Reachable
        ⟨x + 1 + ((0 : ℕ) : Fin (k + 2)), hne 0 (Nat.zero_le _)⟩ ⟨x + 1 + (t : Fin (k + 2)), hne t ht⟩ := by
      intro t
      induction t with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ t ih =>
        intro ht
        refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
        change H.m _ _ ≠ 0
        have := h (x + 1 + (t : Fin (k + 2)))
        rwa [add_assoc _ _ (1 : Fin (k + 2)), ← Nat.cast_succ] at this
    have hall : ∀ v : ({x}ᶜ : Set (Fin (k + 2))), (H.toSimple.induce {x}ᶜ).Reachable
        ⟨x + 1 + ((0 : ℕ) : Fin (k + 2)), hne 0 (Nat.zero_le _)⟩ v := by
      rintro ⟨v, hv⟩
      have hval : (v - x - 1).val ≤ k := by
        by_contra hcon
        have h1 := (v - x - 1).isLt
        have h2 : (v - x - 1).val = k + 1 := by omega
        have h3 : v - x - 1 + 1 = 0 := by
          apply Fin.ext
          rw [Fin.val_add, h2]
          simp
        apply hv
        rw [Set.mem_singleton_iff, ← sub_eq_zero, ← h3]
        ring
      have := hr _ hval
      have e : (⟨x + 1 + (((v - x - 1).val : ℕ) : Fin (k + 2)), hne _ hval⟩ :
          ({x}ᶜ : Set (Fin (k + 2)))) = ⟨v, hv⟩ :=
        Subtype.ext (by change x + 1 + (((v - x - 1).val : ℕ) : Fin (k + 2)) = v
                        rw [Fin.cast_val_eq_self]; ring)
      rwa [e] at this
    exact fun u v => (hall u).symm.trans (hall v)

/-! ### the listed graphs -/

theorem banana_twoConnected {n : ℕ} (hn : 1 ≤ n) : (banana n).TwoConnected :=
  twoConnected_of_hamiltonian (k := 0) _ fun i => by fin_cases i <;> simp [banana] <;> omega

theorem jacExp_banana (n : ℕ) : (banana n).jacExp = n :=
  jacExp_of_certs (fun i j => if i = 0 ∧ j = 0 then 1 else 0) (fun i => if i = 0 then 0 else -n)
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [banana, Fin.sum_univ_two])
    (fun i => if i = 0 then 1 else 0) 0 1 (by simp)
    (by intro i; fin_cases i <;> simp [banana, Fin.sum_univ_two])

theorem complete_twoConnected {n : ℕ} (hn : 2 ≤ n) : (complete n).TwoConnected := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact twoConnected_of_hamiltonian _ fun i => by simp [complete]

theorem cycle_twoConnected {n : ℕ} (hn : 2 ≤ n) : (cycle n).TwoConnected := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact twoConnected_of_hamiltonian _ fun i => by simp [cycle, Fin.val_add]

theorem trianglePlus_twoConnected : trianglePlus.TwoConnected :=
  twoConnected_of_hamiltonian _ (by decide)

theorem jacExp_cycle_three : (cycle 3).jacExp = 3 :=
  jacExp_of_certs ![![0, 0, 0], ![0, 2, 1], ![0, 1, 2]] ![-3, 0, 0] (by decide)
    ![0, 1, 2] 1 0 (by decide) (by decide)

theorem jacExp_cycle_four : (cycle 4).jacExp = 4 :=
  jacExp_of_certs ![![0, 0, 0, 0], ![0, 3, 2, 1], ![0, 2, 4, 2], ![0, 1, 2, 3]] ![-4, 0, 0, 0]
    (by decide) ![0, 1, 2, 3] 1 0 (by decide) (by decide)

theorem jacExp_cycle_five : (cycle 5).jacExp = 5 :=
  jacExp_of_certs ![![0, 0, 0, 0, 0], ![0, 4, 3, 2, 1], ![0, 3, 6, 4, 2], ![0, 2, 4, 6, 3],
    ![0, 1, 2, 3, 4]] ![-5, 0, 0, 0, 0] (by decide) ![0, 1, 2, 3, 4] 1 0 (by decide) (by decide)

theorem jacExp_trianglePlus : trianglePlus.jacExp = 5 :=
  jacExp_of_certs ![![0, 0, 0], ![0, 2, 1], ![0, 1, 3]] ![-5, 0, 0] (by decide)
    ![0, 1, 3] 1 0 (by decide) (by decide)

theorem jacExp_complete_four : (complete 4).jacExp = 4 :=
  jacExp_of_certs (fun i j => if i = j then 1 else 0) (fun _ => -1) (by decide)
    ![1, 0, 3, 0] 0 1 (by decide) (by decide)

theorem jacExp_complete_five : (complete 5).jacExp = 5 :=
  jacExp_of_certs (fun i j => if i = j then 1 else 0) (fun _ => -1) (by decide)
    ![1, 0, 4, 0, 0] 0 1 (by decide) (by decide)

/-! ### main theorems -/

omit [DecidableEq V] in
theorem kills_of_jacExp {k : ℕ} (h : G.jacExp = k) : G.Kills k := kills_iff_dvd.2 h.dvd

omit [DecidableEq V] in
/-- **A graph is 2-connected with a Jacobian of exponent 1 if and only if it is a single edge.** -/
theorem exponent_one_iff : (G.TwoConnected ∧ G.jacExp = 1) ↔ G.IsoTo (banana 1) := by
  classical
  constructor
  · rintro ⟨hG, h⟩; exact kills_one_classification hG (kills_of_jacExp h)
  · intro h
    exact ⟨h.symm.twoConnected (banana_twoConnected le_rfl), by rw [h.jacExp_eq, jacExp_banana]⟩

omit [DecidableEq V] in
/-- **A graph is 2-connected with a Jacobian of exponent 2 if and only if it is `B_2`.** -/
theorem exponent_two_iff : (G.TwoConnected ∧ G.jacExp = 2) ↔ G.IsoTo (banana 2) := by
  classical
  constructor
  · rintro ⟨hG, h⟩
    rcases kills_two_classification hG (kills_of_jacExp h) with e | e
    · rw [e.jacExp_eq, jacExp_banana] at h; omega
    · exact e
  · intro h
    exact ⟨h.symm.twoConnected (banana_twoConnected (by norm_num)),
      by rw [h.jacExp_eq, jacExp_banana]⟩

omit [DecidableEq V] in
/-- **A graph is 2-connected with a Jacobian of exponent 3 if and only if it is `B_3` or `C_3`.** -/
theorem exponent_three_iff : (G.TwoConnected ∧ G.jacExp = 3) ↔
    G.IsoTo (banana 3) ∨ G.IsoTo (cycle 3) := by
  classical
  constructor
  · rintro ⟨hG, h⟩
    rcases kills_three_classification hG (kills_of_jacExp h) with e | e
    · rw [e.jacExp_eq, jacExp_banana] at h; omega
    · exact e
  · rintro (h | h)
    · exact ⟨h.symm.twoConnected (banana_twoConnected (by norm_num)),
        by rw [h.jacExp_eq, jacExp_banana]⟩
    · exact ⟨h.symm.twoConnected (cycle_twoConnected (by norm_num)),
        by rw [h.jacExp_eq, jacExp_cycle_three]⟩

omit [DecidableEq V] in
/-- **A graph is 2-connected with a Jacobian of exponent 4 if and only if it is `C_4`, `B_4` or `K_4`.** -/
theorem exponent_four_iff : (G.TwoConnected ∧ G.jacExp = 4) ↔
    G.IsoTo (cycle 4) ∨ G.IsoTo (banana 4) ∨ G.IsoTo (complete 4) := by
  classical
  constructor
  · rintro ⟨hG, h⟩
    rcases kills_four_classification hG (kills_of_jacExp h) with e | e | e
    · rw [e.jacExp_eq, jacExp_banana] at h; omega
    · rw [e.jacExp_eq, jacExp_banana] at h; omega
    · exact e
  · rintro (h | h | h)
    · exact ⟨h.symm.twoConnected (cycle_twoConnected (by norm_num)),
        by rw [h.jacExp_eq, jacExp_cycle_four]⟩
    · exact ⟨h.symm.twoConnected (banana_twoConnected (by norm_num)),
        by rw [h.jacExp_eq, jacExp_banana]⟩
    · exact ⟨h.symm.twoConnected (complete_twoConnected (by norm_num)),
        by rw [h.jacExp_eq, jacExp_complete_four]⟩

omit [DecidableEq V] in
/-- **A graph is 2-connected with a Jacobian of exponent 5 if and only if it is `C_5`, `B_5`,
the triangle with one doubled edge, or `K_5`.** -/
theorem exponent_five_iff : (G.TwoConnected ∧ G.jacExp = 5) ↔
    G.IsoTo (cycle 5) ∨ G.IsoTo (banana 5) ∨ G.IsoTo trianglePlus ∨ G.IsoTo (complete 5) := by
  classical
  constructor
  · rintro ⟨hG, h⟩
    rcases kills_five_classification hG (kills_of_jacExp h) with e | e
    · rw [e.jacExp_eq, jacExp_banana] at h; omega
    · exact e
  · rintro (h | h | h | h)
    · exact ⟨h.symm.twoConnected (cycle_twoConnected (by norm_num)),
        by rw [h.jacExp_eq, jacExp_cycle_five]⟩
    · exact ⟨h.symm.twoConnected (banana_twoConnected (by norm_num)),
        by rw [h.jacExp_eq, jacExp_banana]⟩
    · exact ⟨h.symm.twoConnected trianglePlus_twoConnected,
        by rw [h.jacExp_eq, jacExp_trianglePlus]⟩
    · exact ⟨h.symm.twoConnected (complete_twoConnected (by norm_num)),
        by rw [h.jacExp_eq, jacExp_complete_five]⟩

/-! ### The graphs of Nifa with exponent 8 (doi:10.5281/zenodo.22859833) -/

theorem path_sum {n : ℕ} (F : ℕ → ℤ) (i : Fin n) :
    ∑ j : Fin n, (if i.val + 1 = j.val ∨ j.val + 1 = i.val then F j.val else 0)
      = (if i.val + 1 < n then F (i.val + 1) else 0) + (if 0 < i.val then F (i.val - 1) else 0) := by
  have hi := i.isLt
  rw [Fin.sum_univ_eq_sum_range
    (fun j => if i.val + 1 = j ∨ j + 1 = i.val then F j else 0) n]
  have : ∀ j ∈ Finset.range n, (if i.val + 1 = j ∨ j + 1 = i.val then F j else 0)
      = (if j = i.val + 1 then F j else 0)
        + (if j = i.val - 1 then (if 0 < i.val then F j else 0) else 0) := by
    intro j _
    split_ifs <;> omega
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_range]
  rw [if_pos (by omega : i.val - 1 < n)]

/-- Laplacian of a function `H i + e i`, `H i - e i` on pair `i` -/
theorem doubledPath_lap {n : ℕ} (H e : ℕ → ℤ) (i : Fin n) (a : Fin 2) :
    (doubledPath n).lap (fun x => H x.1.val + (if x.2 = 0 then e x.1.val else - e x.1.val)) (i, a)
      = 2 * (((if i.val + 1 < n then
          H i.val + (if a = 0 then e i.val else - e i.val) - H (i.val + 1) else 0)
        + (if 0 < i.val then
          H i.val + (if a = 0 then e i.val else - e i.val) - H (i.val - 1) else 0))) := by
  rw [lap_apply, Fintype.sum_prod_type,
    ← path_sum (fun j => H i.val + (if a = 0 then e i.val else - e i.val) - H j) i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_two]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [doubledPath, h10, if_true, if_false]
  split_ifs <;> push_cast <;> ring

/-- 8 kills the Jacobian of `P_n[2K_1]` for all `n ≥ 2`. -/
theorem doubledPath_kills {n : ℕ} (hn : 2 ≤ n) : (doubledPath n).Kills 8 := by
  rw [kills_iff]
  intro D hD
  let s : ℕ → ℤ := fun k => if h : k < n then D (⟨k, h⟩, 0) + D (⟨k, h⟩, 1) else 0
  let t : ℕ → ℤ := fun k => if h : k < n then D (⟨k, h⟩, 0) - D (⟨k, h⟩, 1) else 0
  let S : ℕ → ℤ := fun k => ∑ l ∈ Finset.range k, s l
  let H : ℕ → ℤ := fun k => -2 * ∑ j ∈ Finset.range k, S (j + 1)
  let e : ℕ → ℤ := fun k => if k + 1 < n ∧ 0 < k then t k else 2 * t k
  have hSn : S n = 0 := by
    rw [← hD, Fintype.sum_prod_type]
    change ∑ l ∈ Finset.range n, s l = _
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by simp [s, Fin.sum_univ_two]
  have hH : ∀ k, H (k + 1) = H k - 2 * S (k + 1) := fun k => by
    simp only [H, Finset.sum_range_succ]; ring
  refine ⟨fun x => H x.1.val + (if x.2 = 0 then e x.1.val else - e x.1.val), funext ?_⟩
  rintro ⟨i, a⟩
  rw [doubledPath_lap]
  have hi := i.isLt
  have hS : S (i.val + 1) = S i.val + s i.val := Finset.sum_range_succ _ _
  have hs : s i.val = D (i, 0) + D (i, 1) := by simp [s]
  have ht : t i.val = D (i, 0) - D (i, 1) := by simp [t]
  have hR : i.val + 1 < n ∨ ¬ i.val + 1 < n ∧ S (i.val + 1) = 0 := by
    by_cases h : i.val + 1 < n
    · exact Or.inl h
    · right; exact ⟨h, by rw [show i.val + 1 = n by omega, hSn]⟩
  have hL : 0 < i.val ∧ H i.val = H (i.val - 1) - 2 * S i.val ∨ ¬ 0 < i.val ∧ S i.val = 0 := by
    by_cases h : 0 < i.val
    · left
      have := hH (i.val - 1)
      rw [Nat.sub_add_cancel h] at this
      exact ⟨h, this⟩
    · right
      exact ⟨h, by rw [show i.val = 0 by omega]; simp [S]⟩
  have hHi := hH i.val
  have he : e i.val = if i.val + 1 < n ∧ 0 < i.val then t i.val else 2 * t i.val := rfl
  have ha : a = 0 ∨ a = 1 := by omega
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  clear_value S s t H e
  rcases hR with h1 | ⟨h1, hR⟩ <;> rcases hL with ⟨h2, hL⟩ | ⟨h2, hL⟩
  case inr.inr => omega
  all_goals
    simp only [h1, h2, and_self, and_true, true_and, if_true, if_false] at he
    rcases ha with rfl | rfl <;>
      simp only [h1, h2, h10, if_true, if_false, Nat.cast_ofNat] <;> linarith

theorem doubledPath_biconnected {n : ℕ} (hn : 2 ≤ n) : (doubledPath n).Biconnected := by
  have hadj : ∀ {x y : Fin n × Fin 2}, (x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val) →
      (doubledPath n).m x y ≠ 0 := fun {x y} h => by simp [doubledPath, h]
  have hpre : ∀ x, ((doubledPath n).toSimple.induce {x}ᶜ).Preconnected := by
    intro x
    -- a path that avoids x
    let c : Fin n → Fin n × Fin 2 := fun i => (i, if x.2 = 0 then 1 else 0)
    have hc : ∀ i, c i ∈ ({x}ᶜ : Set _) := by
      intro i e
      have := congrArg Prod.snd (Set.mem_singleton_iff.1 e)
      simp only [c] at this
      split_ifs at this with h
      · rw [h] at this; simp at this
      · exact h this.symm
    have h0 : 0 < n := by omega
    have hr : ∀ t : ℕ, ∀ ht : t < n, ((doubledPath n).toSimple.induce {x}ᶜ).Reachable
        ⟨c ⟨0, h0⟩, hc _⟩ ⟨c ⟨t, ht⟩, hc _⟩ := by
      intro t
      induction t with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ t ih =>
        intro ht
        refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
        exact hadj (x := c ⟨t, by omega⟩) (y := c ⟨t + 1, ht⟩) (Or.inl rfl)
    have hall : ∀ v : ({x}ᶜ : Set (Fin n × Fin 2)),
        ((doubledPath n).toSimple.induce {x}ᶜ).Reachable ⟨c ⟨0, h0⟩, hc _⟩ v := by
      rintro ⟨⟨i, a⟩, hv⟩
      have hi := i.isLt
      by_cases h : i.val + 1 < n
      · exact (hr _ h).trans (SimpleGraph.Adj.reachable
          (hadj (x := c ⟨i.val + 1, h⟩) (y := (i, a)) (Or.inr rfl)))
      · have h' : i.val - 1 < n := by omega
        exact (hr _ h').trans (SimpleGraph.Adj.reachable
          (hadj (x := c ⟨i.val - 1, h'⟩) (y := (i, a)) (Or.inl (by simp only [c]; omega))))
    exact fun u v => (hall u).symm.trans (hall v)
  have : Nonempty (Fin n × Fin 2) := ⟨(⟨0, by omega⟩, 0)⟩
  refine ⟨⟨fun u v => ?_⟩, hpre⟩
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {u, v})
    (t := (Finset.univ : Finset (Fin n × Fin 2)))
    (lt_of_le_of_lt Finset.card_le_two (by simp; omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  have := (hpre x ⟨u, fun e => hx.1 (Set.mem_singleton_iff.1 e).symm⟩
    ⟨v, fun e => hx.2 (Set.mem_singleton_iff.1 e).symm⟩).map
      (SimpleGraph.Embedding.induce _).toHom
  exact this

/-- `P_n[2K_1]` is 2-connected for all `n ≥ 2`. -/
theorem doubledPath_twoConnected {n : ℕ} (hn : 2 ≤ n) : (doubledPath n).TwoConnected :=
  twoConnected_iff.2 ⟨by simp; omega, doubledPath_biconnected hn⟩

/-- `P_n[2K_1]` has no parallel edges. -/
theorem doubledPath_simple (n : ℕ) (x y) : (doubledPath n).m x y ≤ 1 := by
  simp only [doubledPath]; split_ifs <;> omega

/-- The exponent is exactly 8 for all `n ≥ 3` (for `n = 2` the graph is `C_4`, exponent 4). -/
theorem jacExp_doubledPath {n : ℕ} (hn : 3 ≤ n) : (doubledPath n).jacExp = 8 := by
  refine Nat.dvd_antisymm (kills_iff_dvd.1 (doubledPath_kills (by omega))) ?_
  let H : ℕ → ℤ := fun k => if k ≤ 1 then 0 else 2
  let e : ℕ → ℤ := fun k => if k = 1 then 1 else if k = 2 then (if n = 3 then 2 else 1) else 0
  refine dvd_of_cert (d := 8)
    (fun x : Fin n × Fin 2 => H x.1.val + (if x.2 = 0 then e x.1.val else - e x.1.val))
    (⟨1, by omega⟩, 0) (⟨0, by omega⟩, 0) (by simp [H, e]) ?_ (kills_iff_dvd.2 dvd_rfl)
  rintro ⟨i, a⟩
  rw [doubledPath_lap]
  have hi := i.isLt
  have ha : a = 0 ∨ a = 1 := by omega
  have hH : ∀ k, (k ≤ 1 ∧ H k = 0) ∨ (2 ≤ k ∧ H k = 2) := fun k => by
    by_cases h : k ≤ 1
    · exact Or.inl ⟨h, if_pos h⟩
    · exact Or.inr ⟨by omega, if_neg h⟩
  have he : ∀ k, (k = 1 ∧ e k = 1) ∨ (k = 2 ∧ n = 3 ∧ e k = 2) ∨ (k = 2 ∧ n ≠ 3 ∧ e k = 1) ∨
      (k ≠ 1 ∧ k ≠ 2 ∧ e k = 0) := fun k => by
    simp only [e]; split_ifs <;> omega
  have h1 := hH i.val
  have h2 := hH (i.val + 1)
  have h3 := hH (i.val - 1)
  have h4 := he i.val
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  clear_value H e
  clear hH he
  rcases ha with rfl | rfl <;> simp only [h10, if_true, if_false, Nat.cast_ofNat] <;>
    split_ifs <;> omega

/-! ### the conjecture -/

theorem bounded_of_finite {k : ℕ} (h : FiniteConjecture k) : BoundedConjecture k := by
  obtain ⟨S, hS, h⟩ := h
  obtain ⟨N, hN⟩ := (hS.image Sigma.fst).bddAbove
  refine ⟨N, fun V _ G hG h0 hk => ?_⟩
  obtain ⟨p, hp, σ, -⟩ := h V G hG.biconnected h0 hk
  rw [Fintype.card_congr σ, Fintype.card_fin]
  exact hN ⟨p, hp, rfl⟩

/-- For `k ≥ 8` there are 2-connected graphs of exponent at most `k` with arbitrarily many
vertices. -/
theorem not_boundedConjecture {k : ℕ} (hk : 8 ≤ k) : ¬ BoundedConjecture k := by
  rintro ⟨N, h⟩
  have := h _ (doubledPath (N + 3)) (doubledPath_twoConnected (by omega))
    (by rw [jacExp_doubledPath (by omega)]; norm_num)
    (by rw [jacExp_doubledPath (by omega)]; exact hk)
  simp at this
  omega

/-- Conjecture 1.1 is false for every `k ≥ 8`. This is a result of A. Nifa. -/
theorem not_finiteConjecture {k : ℕ} (hk : 8 ≤ k) : ¬ FiniteConjecture k :=
  fun h => not_boundedConjecture hk (bounded_of_finite h)

/-- Conjecture 1.1 of arXiv 1910.06442 (for every positive integer `k`) is false. This is a result
of A. Nifa. -/
theorem conjecture_false : ¬ ∀ k : ℕ, 1 ≤ k → FiniteConjecture k :=
  fun h => not_finiteConjecture le_rfl (h 8 (by norm_num))

/-! ### the exponent is never 0 -/

theorem kills_of_dipoles (r : V)
    (h : ∀ v, ∃ f, G.lap f = fun x => (d : ℤ) * ((if x = v then 1 else 0) - if x = r then 1 else 0)) :
    G.Kills d := by
  choose f hf using h
  rw [kills_iff]
  intro D hD
  refine ⟨∑ v, D v • f v, ?_⟩
  rw [map_sum]
  funext x
  simp only [map_zsmul, Finset.sum_apply, Pi.smul_apply, hf, smul_eq_mul]
  have : ∀ v ∈ Finset.univ, D v * ((d : ℤ) * ((if x = v then 1 else 0) - if x = r then 1 else 0))
      = (if x = v then d * D v else 0) - D v * (d * if x = r then 1 else 0) := fun v _ => by
    split_ifs <;> ring
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.sum_mul, hD]
  simp

omit [DecidableEq V] in
/-- Some positive number kills the Jacobian of a connected graph. -/
theorem jacExp_ne_zero (hG : G.Connected) : G.jacExp ≠ 0 := by
  classical
  have := hG.nonempty
  obtain ⟨r⟩ := this
  let L : (V → ℚ) →ₗ[ℚ] (V → ℚ) :=
    { toFun := fun f v => ∑ u, (G.m v u : ℚ) * (f v - f u)
      map_add' := fun f g => by
        ext v; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => by ring
      map_smul' := fun c f => by
        ext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by ring }
  let s : (V → ℚ) →ₗ[ℚ] ℚ := ∑ v, LinearMap.proj v
  have hsa : ∀ f, s f = ∑ v, f v := fun f => by simp [s]
  have hker : L.ker ≤ Submodule.span ℚ {(1 : V → ℚ)} := by
    intro f hf
    have hf' : ∀ v, ∑ u, (G.m v u : ℚ) * (f v - f u) = 0 := fun v => congrFun hf v
    obtain ⟨t, -, ht⟩ := Finset.exists_max_image Finset.univ f ⟨r, Finset.mem_univ r⟩
    have hc := hG.closed {v | f v = f t} (by
      intro v hv u hvu
      have hv' : f v = f t := hv
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => mul_nonneg (Nat.cast_nonneg _)
        (by rw [hv']; linarith [ht u (Finset.mem_univ u)]))).1 (hf' v) u (Finset.mem_univ u)
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (by exact_mod_cast h) hvu
      · change f u = f t; linarith) (s := t) rfl
    rw [Submodule.mem_span_singleton]
    exact ⟨f t, funext fun v => by simpa using (hc v).symm⟩
  have hle : L.range ≤ s.ker := by
    rintro _ ⟨f, rfl⟩
    rw [LinearMap.mem_ker, hsa]
    have h1 : ∑ v, L f v = - ∑ v, L f v := by
      conv_lhs => change ∑ v, ∑ u, (G.m v u : ℚ) * (f v - f u); rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      change _ = - ∑ u, (G.m v u : ℚ) * (f v - f u)
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun u _ => by rw [G.symm u v]; ring
    linarith
  have hrange : L.range = s.ker := by
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    have h1 := L.finrank_range_add_finrank_ker
    have h2 := s.finrank_range_add_finrank_ker
    have h3 : Module.finrank ℚ L.ker ≤ 1 :=
      (Submodule.finrank_mono hker).trans ((finrank_span_le_card _).trans (by simp))
    have h4 : s.range = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro q
      exact ⟨Pi.single r q, by rw [hsa]; simp⟩
    rw [h4, finrank_top, Module.finrank_self] at h2
    omega
  have hdip : ∀ v, ∃ N : ℕ, N ≠ 0 ∧ ∃ f, G.lap f =
      fun x => (N : ℤ) * ((if x = v then 1 else 0) - if x = r then 1 else 0) := by
    intro v
    have hmem : (fun x => (if x = v then 1 else 0) - if x = r then 1 else 0 : V → ℚ) ∈ L.range := by
      rw [hrange, LinearMap.mem_ker, hsa]; simp
    obtain ⟨f, hf⟩ := hmem
    refine ⟨∏ x, (f x).den, Finset.prod_ne_zero_iff.2 fun x _ => (f x).den_nz, ?_⟩
    have hg : ∀ x, ∃ g : ℤ, (g : ℚ) = ((∏ x, (f x).den : ℕ) : ℚ) * f x := fun x => by
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun x => (f x).den) (Finset.mem_univ x)
      refine ⟨c * (f x).num, ?_⟩
      rw [hc]; push_cast
      have := Rat.den_mul_eq_num (f x)
      rw [← this]; ring
    choose g hg using hg
    refine ⟨g, funext fun x => ?_⟩
    have h1 := congrFun hf x
    change ∑ u, (G.m x u : ℚ) * (f x - f u) = _ at h1
    have : ((G.lap g x : ℤ) : ℚ) = ((∏ x, (f x).den : ℕ) : ℚ) *
        ((if x = v then 1 else 0) - if x = r then 1 else 0) := by
      rw [← h1, lap_apply, Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hg, hg]; push_cast; ring
    exact_mod_cast this
  choose N hN f hf using hdip
  have hk : G.Kills (∏ v, N v) := kills_of_dipoles r fun v => by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem N (Finset.mem_univ v)
    refine ⟨(c : ℤ) • f v, ?_⟩
    rw [map_zsmul, hf, hc]
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  intro h0
  have := kills_iff_dvd.1 hk
  rw [h0, zero_dvd_iff] at this
  exact Finset.prod_ne_zero_iff.2 (fun v _ => hN v) this

/-! ### k at most 5 -/

omit [DecidableEq V] in
theorem IsoTo.numEdges_eq {W : Type w} [Fintype W] {H : Multigraph W} (h : G.IsoTo H) :
    G.numEdges = H.numEdges := by
  obtain ⟨σ, hσ⟩ := h
  unfold numEdges deg
  rw [← σ.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← σ.sum_comp]
  exact Finset.sum_congr rfl fun u _ => (hσ v u).symm

omit [DecidableEq V] in
/-- the sum of the degrees is even, so `numEdges` is exact -/
theorem two_mul_numEdges : 2 * G.numEdges = ∑ v, G.deg v := by
  classical
  refine Nat.mul_div_cancel' ((ZMod.natCast_eq_zero_iff _ 2).1 ?_)
  unfold deg
  push_cast
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ (by simp) (by simp)
  · rintro ⟨u, v⟩ -
    simp only [G.symm v u]
    exact CharTwo.add_self_eq_zero _
  · rintro ⟨u, v⟩ - h e
    simp only [Prod.mk.injEq] at e
    simp [e.1, G.loopless] at h

omit [DecidableEq V] in
/-- The 2-connected graphs with exponent at most 5. -/
theorem exponent_le_five_list (hG : G.TwoConnected) (h : G.jacExp ≤ 5) :
    G.IsoTo (banana 1) ∨ G.IsoTo (banana 2) ∨ G.IsoTo (banana 3) ∨ G.IsoTo (cycle 3) ∨
    G.IsoTo (cycle 4) ∨ G.IsoTo (banana 4) ∨ G.IsoTo (complete 4) ∨
    G.IsoTo (cycle 5) ∨ G.IsoTo (banana 5) ∨ G.IsoTo trianglePlus ∨ G.IsoTo (complete 5) := by
  have h0 := jacExp_ne_zero hG.2.1
  obtain h | h | h | h | h : G.jacExp = 1 ∨ G.jacExp = 2 ∨ G.jacExp = 3 ∨ G.jacExp = 4 ∨
    G.jacExp = 5 := by omega
  · have := exponent_one_iff.1 ⟨hG, h⟩; tauto
  · have := exponent_two_iff.1 ⟨hG, h⟩; tauto
  · have := exponent_three_iff.1 ⟨hG, h⟩; tauto
  · have := exponent_four_iff.1 ⟨hG, h⟩; tauto
  · have := exponent_five_iff.1 ⟨hG, h⟩; tauto

omit [DecidableEq V] in
/-- At most 5 vertices and at most 10 edges. -/
theorem exponent_le_five_bounds (hG : G.TwoConnected) (h : G.jacExp ≤ 5) :
    Fintype.card V ≤ 5 ∧ G.numEdges ≤ 10 := by
  have key : ∀ {n : ℕ} {H : Multigraph (Fin n)}, G.IsoTo H → n ≤ 5 → H.numEdges ≤ 10 →
      Fintype.card V ≤ 5 ∧ G.numEdges ≤ 10 := by
    intro n H hi hn hm
    rw [hi.numEdges_eq]
    obtain ⟨σ, -⟩ := hi
    rw [Fintype.card_congr σ, Fintype.card_fin]
    exact ⟨hn, hm⟩
  rcases exponent_le_five_list hG h with h | h | h | h | h | h | h | h | h | h | h <;>
    exact key h (by norm_num) (by decide)

/-- The conjecture for `k ≤ 5`; the one-vertex graph (`complete 1`) counts as biconnected here. -/
theorem finiteConjecture_of_le_five {k : ℕ} (hk : k ≤ 5) : FiniteConjecture k := by
  refine ⟨{⟨1, complete 1⟩, ⟨2, banana 1⟩, ⟨2, banana 2⟩, ⟨2, banana 3⟩, ⟨3, cycle 3⟩, ⟨4, cycle 4⟩,
    ⟨2, banana 4⟩, ⟨4, complete 4⟩, ⟨5, cycle 5⟩, ⟨2, banana 5⟩, ⟨3, trianglePlus⟩,
    ⟨5, complete 5⟩}, Set.toFinite _, ?_⟩
  intro V _ G hG _ h
  by_cases hc : 2 ≤ Fintype.card V
  · have := exponent_le_five_list (twoConnected_iff.2 ⟨hc, hG⟩) (h.trans hk)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
    tauto
  · have hne : Nonempty V := hG.1.nonempty
    have h1 : Fintype.card V = 1 := by have := Fintype.card_pos (α := V); omega
    refine ⟨⟨1, complete 1⟩, by simp, Fintype.equivFinOfCardEq h1, fun u v => ?_⟩
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 h1.le
    rw [Subsingleton.elim u v, G.loopless, (complete 1).loopless]

theorem boundedConjecture_of_le_five {k : ℕ} (hk : k ≤ 5) : BoundedConjecture k :=
  bounded_of_finite (finiteConjecture_of_le_five hk)

/-! ### the groups -/

section Groups
variable {W : Type w} [Fintype W]

/-- transport of functions with sum 0 -/
def degZeroMap (σ : V ≃ W) : degZero V →+ degZero W where
  toFun D := ⟨fun w => D.1 (σ.symm w), by
    have := D.2
    change ∑ w, D.1 (σ.symm w) = 0
    rw [σ.symm.sum_comp D.1]; exact this⟩
  map_zero' := rfl
  map_add' _ _ := rfl

omit [DecidableEq V] in
theorem lap_transport {H : Multigraph W} (σ : V ≃ W) (hσ : ∀ u v, H.m (σ u) (σ v) = G.m u v)
    (f : V → ℤ) : H.lap (fun w => f (σ.symm w)) = fun w => G.lap f (σ.symm w) := by
  funext w
  obtain ⟨v, rfl⟩ := σ.surjective w
  rw [lap_apply, ← σ.sum_comp, σ.symm_apply_apply, lap_apply]
  exact Finset.sum_congr rfl fun u _ => by rw [hσ]; simp

def jacMap (G : Multigraph V) (H : Multigraph W) (σ : V ≃ W)
    (hσ : ∀ u v, H.m (σ u) (σ v) = G.m u v) : G.Jac →+ H.Jac :=
  QuotientAddGroup.map _ _ (degZeroMap σ) (by
    rintro ⟨D, hD⟩ ⟨f, hf⟩
    refine ⟨fun w => f (σ.symm w), ?_⟩
    rw [lap_transport σ hσ, hf]; rfl)

omit [DecidableEq V] in
/-- isomorphic graphs have isomorphic Jacobians -/
theorem IsoTo.jac {H : Multigraph W} (h : G.IsoTo H) : Nonempty (G.Jac ≃+ H.Jac) := by
  obtain ⟨σ, hσ⟩ := h
  have hσ' : ∀ u v, G.m (σ.symm u) (σ.symm v) = H.m u v := fun u v => by rw [← hσ]; simp
  refine ⟨{ jacMap G H σ hσ with
    invFun := jacMap H G σ.symm hσ'
    left_inv := ?_
    right_inv := ?_ }⟩
  · intro x
    obtain ⟨⟨D, hD⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine congrArg (QuotientAddGroup.mk (s := G.lap.range.addSubgroupOf (degZero V))) ?_
    apply Subtype.ext; funext v
    exact congrArg D (σ.symm_apply_apply v)
  · intro x
    obtain ⟨⟨D, hD⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine congrArg (QuotientAddGroup.mk (s := H.lap.range.addSubgroupOf (degZero W))) ?_
    apply Subtype.ext; funext v
    exact congrArg D (σ.apply_symm_apply v)

end Groups

theorem isAddCyclic_of_cert (P : V → V → ℤ) (s : V → ℤ) (p q : V)
    (hP : ∀ i j, ∑ u, (G.m i u : ℤ) * (P i j - P u j)
      = ((if i = j then 1 else 0) - if i = q then 1 else 0)
        - s j * ((if i = p then 1 else 0) - if i = q then 1 else 0)) :
    IsAddCyclic G.Jac := by
  have hg : ∑ v : V, ((if v = p then 1 else 0) - if v = q then 1 else 0 : ℤ) = 0 := by simp
  refine ⟨G.cls _ hg, fun x => ?_⟩
  obtain ⟨D, hD, rfl⟩ := cls_surj x
  refine ⟨∑ j, s j * D j, ?_⟩
  have h2 : ∑ v, (D v - (∑ j, s j * D j) * ((if v = p then 1 else 0) - if v = q then 1 else 0)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hg, hD]; ring
  have h3 : G.cls _ h2 = 0 := by
    rw [cls_eq_zero]
    refine ⟨∑ j, D j • fun i => P i j, ?_⟩
    rw [map_sum]
    funext i
    simp only [map_zsmul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have : ∀ j ∈ Finset.univ, D j * G.lap (fun i => P i j) i
        = ((if i = j then D j else 0) - D j * if i = q then 1 else 0)
          - s j * D j * ((if i = p then 1 else 0) - if i = q then 1 else 0) := fun j _ => by
      rw [lap_apply, hP]; split_ifs <;> ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, hD]
    simp
  symm
  rw [← sub_eq_zero, ← h3]
  change G.cls D hD - (∑ j, s j * D j) • G.cls _ hg = _
  unfold cls
  rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_sub]
  refine congrArg _ (Subtype.ext (funext fun v => ?_))
  simp

omit [DecidableEq V] in
theorem equiv_zmod {n : ℕ} (hc : IsAddCyclic G.Jac) (h : G.jacExp = n) :
    Nonempty (G.Jac ≃+ ZMod n) := by
  have h1 : Nat.card G.Jac = n := by rw [← IsAddCyclic.exponent_eq_card]; exact h
  subst h1
  exact ⟨(zmodAddCyclicAddEquiv hc).symm⟩

theorem jac_banana (n : ℕ) : Nonempty ((banana n).Jac ≃+ ZMod n) :=
  equiv_zmod (isAddCyclic_of_cert (fun _ _ => 0) (fun i => if i = 0 then 1 else 0) 0 1
    (by intro i j; fin_cases i <;> fin_cases j <;> simp)) (jacExp_banana n)

theorem jac_cycle_three : Nonempty ((cycle 3).Jac ≃+ ZMod 3) :=
  equiv_zmod (isAddCyclic_of_cert ![![0, 0, 0], ![0, 0, -1], ![0, 0, 0]] ![0, 1, 2] 1 0
    (by decide)) jacExp_cycle_three

theorem jac_cycle_four : Nonempty ((cycle 4).Jac ≃+ ZMod 4) :=
  equiv_zmod (isAddCyclic_of_cert ![![0, 0, 0, 0], ![0, 0, -1, -2], ![0, 0, 0, -1], ![0, 0, 0, 0]]
    ![0, 1, 2, 3] 1 0 (by decide)) jacExp_cycle_four

theorem jac_cycle_five : Nonempty ((cycle 5).Jac ≃+ ZMod 5) :=
  equiv_zmod (isAddCyclic_of_cert ![![0, 0, 0, 0, 0], ![0, 0, -1, -2, -3], ![0, 0, 0, -1, -2],
    ![0, 0, 0, 0, -1], ![0, 0, 0, 0, 0]] ![0, 1, 2, 3, 4] 1 0 (by decide)) jacExp_cycle_five

theorem jac_trianglePlus : Nonempty (trianglePlus.Jac ≃+ ZMod 5) :=
  equiv_zmod (isAddCyclic_of_cert ![![0, 0, 0], ![0, 0, -1], ![0, 0, 0]] ![0, 1, 3] 1 0
    (by decide)) jacExp_trianglePlus

theorem jacExp_cycle_six : (cycle 6).jacExp = 6 :=
  jacExp_of_certs ![![0, 0, 0, 0, 0, 0], ![0, 5, 4, 3, 2, 1], ![0, 4, 8, 6, 4, 2],
    ![0, 3, 6, 9, 6, 3], ![0, 2, 4, 6, 8, 4], ![0, 1, 2, 3, 4, 5]] ![-6, 0, 0, 0, 0, 0] (by decide)
    ![0, 1, 2, 3, 4, 5] 1 0 (by decide) (by decide)

theorem jac_cycle_six : Nonempty ((cycle 6).Jac ≃+ ZMod 6) :=
  equiv_zmod (isAddCyclic_of_cert ![![0, 0, 0, 0, 0, 0], ![0, 0, -1, -2, -3, -4],
    ![0, 0, 0, -1, -2, -3], ![0, 0, 0, 0, -1, -2], ![0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0]]
    ![0, 1, 2, 3, 4, 5] 1 0 (by decide)) jacExp_cycle_six

theorem complete_lap {n : ℕ} (f : Fin n → ℤ) (i : Fin n) :
    (complete n).lap f i = n * f i - ∑ j, f j := by
  have : ∀ u ∈ Finset.univ, ((complete n).m i u : ℤ) * (f i - f u) = f i - f u := fun u _ => by
    by_cases h : i = u <;> simp [complete, h]
  rw [lap_apply, Finset.sum_congr rfl this, Finset.sum_sub_distrib]
  simp

/-- `Jac(K_n) = (Z/n)^(n-2)`, with `n = k + 2` -/
theorem jac_complete (k : ℕ) :
    Nonempty ((complete (k + 2)).Jac ≃+ (Fin k → ZMod (k + 2))) := by
  let Φ : degZero (Fin (k + 2)) →+ (Fin k → ZMod (k + 2)) :=
    { toFun := fun D i => ((D.1 i.castSucc.castSucc - D.1 (Fin.last _) : ℤ) : ZMod (k + 2))
      map_zero' := by ext; simp
      map_add' := fun D D' => by ext i; simp; ring }
  have hsurj : Function.Surjective Φ := by
    intro x
    choose y hy using fun i => ZMod.intCast_surjective (x i)
    refine ⟨⟨Fin.snoc (Fin.snoc y (-∑ i, y i)) 0, ?_⟩, ?_⟩
    · change ∑ v, _ = 0
      simp [Fin.sum_univ_castSucc]
    · funext i
      simp [Φ, hy]
  have hker : Φ.ker = (complete (k + 2)).lap.range.addSubgroupOf (degZero _) := by
    ext ⟨D, hD⟩
    have hD' : ∑ v, D v = 0 := hD
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
    constructor
    · intro h
      have h1 : ∀ i : Fin k, ((k + 2 : ℕ) : ℤ) ∣ D i.castSucc.castSucc - D (Fin.last _) := fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun h i)
      have h2 : ∀ i : Fin (k + 2), ((k + 2 : ℕ) : ℤ) ∣ D i - D (Fin.last _) := by
        intro i
        induction i using Fin.lastCases with
        | last => simp
        | cast i =>
          induction i using Fin.lastCases with
          | cast i => exact h1 i
          | last =>
            have h3 : D (Fin.last k).castSucc - D (Fin.last _)
                = -(∑ i : Fin k, (D i.castSucc.castSucc - D (Fin.last _)))
                  - ((k + 2 : ℕ) : ℤ) * D (Fin.last _) := by
              rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hD'
              rw [Finset.sum_sub_distrib]
              simp
              linarith
            rw [h3]
            exact dvd_sub (dvd_neg.2 (Finset.dvd_sum fun i _ => h1 i)) (dvd_mul_right _ _)
      choose g hg using h2
      refine ⟨g, funext fun i => ?_⟩
      rw [complete_lap]
      have h4 : ((k + 2 : ℕ) : ℤ) * (∑ i, g i + D (Fin.last _)) = 0 := by
        rw [mul_add, Finset.mul_sum, ← Finset.sum_congr rfl fun i _ => hg i,
          Finset.sum_sub_distrib, hD']
        simp
      have h5 := (mul_eq_zero.1 h4).resolve_left (by positivity)
      have h6 := hg i
      change _ = D i
      linarith
    · rintro ⟨f, hf⟩
      funext i
      change ((D _ - D _ : ℤ) : ZMod (k + 2)) = 0
      have hf' : (complete (k + 2)).lap f = D := hf
      rw [← hf', complete_lap, complete_lap]
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ (k + 2)).2 ⟨f i.castSucc.castSucc - f (Fin.last _), ?_⟩
      ring
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective Φ hsurj)⟩

/-! ### `P_n[2K_1]` with one more edge: the groups `(Z/8)^(n-1)` -/

/-- The Laplacian of the function with values `p i` at `(i,0)` and `q i` at `(i,1)`. -/
theorem doubledPathPlus_lap {n : ℕ} (p q : ℕ → ℤ) (i : Fin n) (a : Fin 2) :
    (doubledPathPlus n).lap (fun x => if x.2 = 0 then p x.1.val else q x.1.val) (i, a)
      = (if i.val + 1 < n then 2 * (if a = 0 then p i.val else q i.val)
            - (p (i.val + 1) + q (i.val + 1)) else 0)
        + (if 0 < i.val then 2 * (if a = 0 then p i.val else q i.val)
            - (p (i.val - 1) + q (i.val - 1)) else 0)
        + (if i.val = 0 then (if a = 0 then p i.val - q i.val else q i.val - p i.val) else 0) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hi := i.isLt
  have h2 : ∑ j : Fin n, (if i.val = 0 ∧ j.val = 0 then
      (if a = 0 then p i.val - q i.val else q i.val - p i.val) else 0)
      = (if i.val = 0 then (if a = 0 then p i.val - q i.val else q i.val - p i.val) else 0) := by
    by_cases h0 : i.val = 0
    · rw [Finset.sum_eq_single i]
      · simp [h0]
      · intro j _ hj
        rw [if_neg]
        rintro ⟨-, hj0⟩
        exact hj (Fin.ext (by omega))
      · simp
    · simp [h0]
  rw [lap_apply, Fintype.sum_prod_type, ← h2,
    ← path_sum (fun j => 2 * (if a = 0 then p i.val else q i.val) - (p j + q j)) i,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_two]
  have ha : a = 0 ∨ a = 1 := by omega
  by_cases hc : i.val + 1 = j.val ∨ j.val + 1 = i.val
  · have h0 : ¬ (i.val = 0 ∧ j.val = 0) := by omega
    have h0' : ∀ P : Prop, ¬ (i.val = 0 ∧ j.val = 0 ∧ P) := fun P h => h0 ⟨h.1, h.2.1⟩
    simp only [doubledPathPlus, doubledPath, hc, h0, h0', h10, if_true, if_false]
    push_cast; ring
  · by_cases h0 : i.val = 0 ∧ j.val = 0
    · have hij : j.val = i.val := by omega
      rcases ha with rfl | rfl <;>
        simp [doubledPathPlus, doubledPath, h0.1, h0.2]
    · have h0' : ∀ P : Prop, ¬ (i.val = 0 ∧ j.val = 0 ∧ P) := fun P h => h0 ⟨h.1, h.2.1⟩
      simp only [doubledPathPlus, doubledPath, hc, h0, h0', h10, if_true, if_false]
      push_cast; ring

/-- Adding edges keeps a graph biconnected. -/
theorem Biconnected.mono {V : Type u} {G H : Multigraph V} (h : ∀ u v, G.m u v ≠ 0 → H.m u v ≠ 0)
    (hG : G.Biconnected) : H.Biconnected := by
  have hle : G.toSimple ≤ H.toSimple := fun u v huv => h u v huv
  exact ⟨SimpleGraph.Connected.mono hle hG.1, fun x =>
    SimpleGraph.Preconnected.mono (SimpleGraph.comap_monotone _ hle) (hG.2 x)⟩

/-- 2-connected for all `n ≥ 2`. -/
theorem doubledPathPlus_twoConnected {n : ℕ} (hn : 2 ≤ n) : (doubledPathPlus n).TwoConnected :=
  twoConnected_iff.2 ⟨by simp; omega, (doubledPath_biconnected hn).mono fun u v h => by
    simp only [doubledPathPlus]; omega⟩

/-- No parallel edges. -/
theorem doubledPathPlus_simple (n : ℕ) (x y) : (doubledPathPlus n).m x y ≤ 1 := by
  simp only [doubledPathPlus, doubledPath]; split_ifs <;> omega

/-- `c i` at `(i+1, 0)`, minus the sum of all `c i` at `(0,0)`, and 0 at all `(i,1)`. -/
def spread {k : ℕ} (c : Fin k → ℤ) : Fin (k + 1) × Fin 2 → ℤ := fun x =>
  if x.2 = 0 then Fin.cases (- ∑ i, c i) c x.1 else 0

theorem spread_sum {k : ℕ} (c : Fin k → ℤ) : ∑ x, spread c x = 0 := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp [spread]

/-- 8 kills the Jacobian. -/
theorem doubledPathPlus_kills {n : ℕ} (hn : 2 ≤ n) : (doubledPathPlus n).Kills 8 := by
  rw [kills_iff]
  intro D hD
  let s : ℕ → ℤ := fun k => if h : k < n then D (⟨k, h⟩, 0) + D (⟨k, h⟩, 1) else 0
  let t : ℕ → ℤ := fun k => if h : k < n then D (⟨k, h⟩, 0) - D (⟨k, h⟩, 1) else 0
  let S : ℕ → ℤ := fun k => ∑ l ∈ Finset.range k, s l
  let H : ℕ → ℤ := fun k => -2 * ∑ j ∈ Finset.range k, S (j + 1)
  let e : ℕ → ℤ := fun k => if k + 1 < n then t k else 2 * t k
  have hSn : S n = 0 := by
    rw [← hD, Fintype.sum_prod_type]
    change ∑ l ∈ Finset.range n, s l = _
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by simp [s, Fin.sum_univ_two]
  have hH : ∀ k, H (k + 1) = H k - 2 * S (k + 1) := fun k => by
    simp only [H, Finset.sum_range_succ]; ring
  refine ⟨fun x => if x.2 = 0 then H x.1.val + e x.1.val else H x.1.val - e x.1.val, funext ?_⟩
  rintro ⟨i, a⟩
  rw [doubledPathPlus_lap (fun k => H k + e k) (fun k => H k - e k)]
  have hi := i.isLt
  have hS : S (i.val + 1) = S i.val + s i.val := Finset.sum_range_succ _ _
  have hs : s i.val = D (i, 0) + D (i, 1) := by simp [s]
  have ht : t i.val = D (i, 0) - D (i, 1) := by simp [t]
  have hR : i.val + 1 < n ∨ ¬ i.val + 1 < n ∧ S (i.val + 1) = 0 := by
    by_cases h : i.val + 1 < n
    · exact Or.inl h
    · right; exact ⟨h, by rw [show i.val + 1 = n by omega, hSn]⟩
  have hL : (0 < i.val ∧ i.val ≠ 0) ∧ H i.val = H (i.val - 1) - 2 * S i.val ∨
      (¬ 0 < i.val ∧ i.val = 0) ∧ S i.val = 0 := by
    by_cases h : 0 < i.val
    · left
      have := hH (i.val - 1)
      rw [Nat.sub_add_cancel h] at this
      exact ⟨⟨h, by omega⟩, this⟩
    · right
      exact ⟨⟨h, by omega⟩, by rw [show i.val = 0 by omega]; simp [S]⟩
  have hHi := hH i.val
  have he : e i.val = if i.val + 1 < n then t i.val else 2 * t i.val := rfl
  have ha : a = 0 ∨ a = 1 := by omega
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  clear_value S s t H e
  rcases hR with h1 | ⟨h1, hR⟩ <;> rcases hL with ⟨⟨h2, h3⟩, hL⟩ | ⟨⟨h2, h3⟩, hL⟩
  case inr.inr => omega
  all_goals
    simp only [h1, if_true, if_false] at he
    generalize i.val = j at *
    rcases ha with rfl | rfl <;>
      first
        | simp only [h1, h2, if_pos h3, h10, if_true, if_false, Nat.cast_ofNat]; linarith
        | simp only [h1, h2, if_neg h3, h10, if_true, if_false, Nat.cast_ofNat]; linarith

/-- **The Jacobian of `P_n[2K_1]` with one more edge is `(Z/8)^(n-1)`, for all `n = k + 1 ≥ 2`.**
The classes of `[(i,0)] - [(0,0)]`, `i = 1, ..., n - 1`, are a basis. -/
theorem jac_doubledPathPlus {k : ℕ} (hk : 1 ≤ k) :
    Nonempty ((doubledPathPlus (k + 1)).Jac ≃+ (Fin k → ZMod 8)) := by
  let G := doubledPathPlus (k + 1)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let Ψ : (Fin k → ℤ) →+ G.Jac := AddMonoidHom.mk' (fun c => G.cls (spread c) (spread_sum c)) (by
    intro c c'
    change _ = QuotientAddGroup.mk _
    refine congrArg _ (Subtype.ext (funext fun x => ?_))
    change spread (c + c') x = spread c x + spread c' x
    unfold spread
    split_ifs
    · refine Fin.cases ?_ (fun i => ?_) x.1
      · simp [Finset.sum_add_distrib]; ring
      · simp
    · simp)
  -- generators
  have hsurj : Function.Surjective Ψ := by
    intro x
    obtain ⟨D, hD, rfl⟩ := cls_surj x
    let t : ℕ → ℤ := fun j => if h : j < k + 1 then D (⟨j, h⟩, 1) else 0
    -- sums of the pairs
    have hs : ∃ s : ℕ → ℤ, s 0 + s 1 = - t 0 ∧ (∀ j, s (j + 2) + s j = - t (j + 1)) ∧
        (2 : ℤ) ∣ t k + s (k - 1) := by
      let s : ℤ → ℕ → ℤ := fun x j => (Nat.rec (x, - t 0 - x)
        (fun j p => (p.2, - t (j + 1) - p.1)) j : ℤ × ℤ).1
      have h0 : ∀ x, s x 0 = x := fun x => rfl
      have h1 : ∀ x, s x 1 = - t 0 - x := fun x => rfl
      have h2 : ∀ x j, s x (j + 2) = - t (j + 1) - s x j := fun x j => rfl
      have hpar : ∀ j, ((2 : ℤ) ∣ s 1 j - s 0 j - 1) ∧ (2 : ℤ) ∣ s 1 (j + 1) - s 0 (j + 1) - 1 := by
        intro j
        induction j with
        | zero =>
          have a1 := h1 1
          have a0 := h1 0
          have b1 := h0 1
          have b0 := h0 0
          simp only [zero_add]
          constructor <;> omega
        | succ j ih =>
          refine ⟨ih.2, ?_⟩
          rw [h2, h2]
          have := ih.1
          omega
      have := (hpar (k - 1)).1
      by_cases hx : (2 : ℤ) ∣ t k + s 0 (k - 1)
      · exact ⟨s 0, by rw [h0, h1]; ring, fun j => by rw [h2]; ring, hx⟩
      · exact ⟨s 1, by rw [h0, h1]; ring, fun j => by rw [h2]; ring, by omega⟩
    obtain ⟨s, hs0, hs1, c, hc⟩ := hs
    let q : ℕ → ℤ := fun j => if j = k then c else 0
    let f : Fin (k + 1) × Fin 2 → ℤ := fun x => if x.2 = 0 then s x.1.val - q x.1.val else q x.1.val
    have hf : ∀ i, G.lap f (i, 1) = D (i, 1) := by
      intro i
      have hi := i.isLt
      have hti : t i.val = D (i, 1) := dif_pos hi
      rw [← hti]
      change (doubledPathPlus (k + 1)).lap _ _ = _
      rw [doubledPathPlus_lap (fun j => s j - q j) q]
      simp only [h10, if_false, sub_add_cancel, add_lt_add_iff_right]
      have hqi : q i.val = if i.val = k then c else 0 := rfl
      by_cases h0 : i.val = 0
      · rw [h0] at hqi ⊢
        rw [if_neg (by omega)] at hqi
        rw [if_pos (by omega), if_neg (by omega), if_pos rfl, hqi]
        simp only [zero_add]
        linarith
      · have h3 := hs1 (i.val - 1)
        rw [show i.val - 1 + 2 = i.val + 1 by omega, Nat.sub_add_cancel (by omega)] at h3
        by_cases h1 : i.val = k
        · rw [if_pos h1] at hqi
          rw [if_neg (by omega), if_pos (by omega), if_neg h0, hqi, h1]
          linarith
        · rw [if_neg h1] at hqi
          rw [if_pos (by omega), if_pos (by omega), if_neg h0, hqi]
          linarith
    refine ⟨fun i => D (i.succ, 0) - G.lap f (i.succ, 0), ?_⟩
    change G.cls _ _ = _
    have h0 : ∑ x, (D x - G.lap f x) = 0 := by
      rw [Finset.sum_sub_distrib, hD, sum_lap, sub_zero]
    have he : spread (fun i => D (i.succ, 0) - G.lap f (i.succ, 0)) = fun x => D x - G.lap f x := by
      rw [Fintype.sum_prod_type] at h0
      simp only [Fin.sum_univ_two, hf, sub_self, add_zero] at h0
      rw [Fin.sum_univ_succ] at h0
      funext ⟨i, a⟩
      have ha : a = 0 ∨ a = 1 := by omega
      rcases ha with rfl | rfl
      · refine Fin.cases ?_ (fun i => ?_) i
        · simp only [spread, if_true, Fin.cases_zero]; linarith
        · simp [spread]
      · simp [spread, hf]
    have h4 : G.cls _ h0 = G.cls D hD := by
      unfold cls
      rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
      exact ⟨f, funext fun x => by simp⟩
    rw [← h4]
    unfold cls
    exact congrArg _ (Subtype.ext he)
  -- relations
  have hker : ∀ c, Ψ c = 0 ↔ ∀ i, (8 : ℤ) ∣ c i := by
    intro c
    constructor
    · intro h
      obtain ⟨f, hf⟩ := cls_eq_zero.1 h
      let p : ℕ → ℤ := fun j => if h : j < k + 1 then f (⟨j, h⟩, 0) else 0
      let q : ℕ → ℤ := fun j => if h : j < k + 1 then f (⟨j, h⟩, 1) else 0
      have hfe : f = fun x => if x.2 = 0 then p x.1.val else q x.1.val := by
        funext ⟨i, a⟩
        have ha : a = 0 ∨ a = 1 := by omega
        rcases ha with rfl | rfl
        · have hv : p i.val = f (i, 0) := dif_pos i.isLt
          simp only [if_true]; exact hv.symm
        · have hv : q i.val = f (i, 1) := dif_pos i.isLt
          simp only [h10, if_false]; exact hv.symm
      have h0 : ∀ i, (doubledPathPlus (k + 1)).lap f (i, 0) = spread c (i, 0) := fun i =>
        congrFun hf _
      have h1 : ∀ i, (doubledPathPlus (k + 1)).lap f (i, 1) = 0 := fun i => by
        have := congrFun hf (i, 1)
        rw [this]; simp [spread]
      rw [hfe] at h0 h1
      simp only [doubledPathPlus_lap, h10, if_true, if_false, add_lt_add_iff_right] at h0 h1
      clear_value p q
      -- the sums of the pairs
      have e0 : 4 * q 0 = (p 0 + q 0) + (p 1 + q 1) := by
        have := h1 ⟨0, by omega⟩
        simp only [lt_irrefl, if_true, if_false, zero_add] at this
        rw [if_pos (by omega)] at this
        linarith
      have e1 : ∀ j, 0 < j → j < k → 4 * q j = (p (j + 1) + q (j + 1)) + (p (j - 1) + q (j - 1)) := by
        intro j hj hjk
        have := h1 ⟨j, by omega⟩
        simp only [hj, hjk, hj.ne', if_true, if_false] at this
        linarith
      have e2 : 2 * q k = p (k - 1) + q (k - 1) := by
        have := h1 ⟨k, by omega⟩
        simp only [lt_irrefl, if_false] at this
        rw [if_pos (by omega), if_neg (by omega)] at this
        linarith
      -- all sums are congruent up to sign mod 4, and even
      have hsg : ∀ j, j ≤ k → (4 : ℤ) ∣ (p j + q j) - (p 0 + q 0) ∨
          (4 : ℤ) ∣ (p j + q j) + (p 0 + q 0) := by
        intro j
        induction j using Nat.strong_induction_on with
        | _ j ih =>
          intro hj
          match j, ih, hj with
          | 0, _, _ => left; simp
          | 1, _, _ => right; exact ⟨q 0, by linarith⟩
          | j + 2, ih, hj =>
            have h5 := e1 (j + 1) (by omega) (by omega)
            rw [Nat.add_sub_cancel, show j + 1 + 1 = j + 2 from rfl] at h5
            rcases ih j (by omega) (by omega) with h6 | h6
            · right; omega
            · left; omega
      have heven0 : (2 : ℤ) ∣ p 0 + q 0 := by
        rcases hsg (k - 1) (by omega) with h6 | h6 <;> omega
      have hsg' : ∀ j, j ≤ k → (4 : ℤ) ∣ (p j + q j) - (p 0 + q 0) := by
        intro j hj
        rcases hsg j hj with h6 | h6 <;> omega
      intro i
      have hi := i.isLt
      have h7 := h0 i.succ
      have h8 := h1 i.succ
      simp only [spread, if_true, Fin.cases_succ, Fin.val_succ, Nat.succ_ne_zero, if_false,
        Nat.succ_pos, Nat.add_sub_cancel, add_zero] at h7 h8
      have h9 := hsg' (i.val + 1) (by omega)
      by_cases hik : i.val + 1 < k
      · rw [if_pos hik] at h7 h8
        rw [← h7]
        omega
      · rw [if_neg hik] at h7 h8
        have h11 := hsg' i.val (by omega)
        rw [← h7]
        omega
    · intro h
      choose g hg using h
      have : c = 8 • g := by funext i; rw [hg i]; simp
      rw [this, map_nsmul]
      exact doubledPathPlus_kills (by omega) _
  let red : (Fin k → ℤ) →+ (Fin k → ZMod 8) :=
    { toFun := fun c i => ((c i : ℤ) : ZMod 8)
      map_zero' := by ext; simp
      map_add' := fun c c' => by ext i; simp }
  have hred : Function.Surjective red := by
    intro x
    choose y hy using fun i => ZMod.intCast_surjective (x i)
    exact ⟨y, funext hy⟩
  have hkk : Ψ.ker = red.ker := by
    ext c
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, hker]
    constructor
    · intro h; funext i; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).2 (h i)
    · intro h i; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).1 (congrFun h i)
  exact ⟨(QuotientAddGroup.quotientKerEquivOfSurjective Ψ hsurj).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq hkk).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective red hred))⟩

/-- Conjecture 36 of arXiv 1410.5144 is false for `n = 8`: every rank occurs. This is a result of
A. Nifa. -/
theorem not_rankConjecture_eight : ¬ RankConjecture 8 := by
  rintro ⟨K, h⟩
  exact h (K + 1) (by omega) ⟨_, inferInstance, doubledPathPlus (K + 1 + 1),
    (doubledPathPlus_twoConnected (by omega)).biconnected, jac_doubledPathPlus (by omega)⟩

/-- So the conjecture is false also if the degenerate case `n = 1` is left out. -/
theorem rankConjecture_false : ¬ ∀ n : ℕ, 2 ≤ n → RankConjecture n :=
  fun h => not_rankConjecture_eight (h 8 (by norm_num))

/-- For `n = 1` the wording fails for a trivial reason: `(Z/1)^k` is the trivial group for all
`k`, and it is the Jacobian of a single edge. -/
theorem not_rankConjecture_one : ¬ RankConjecture 1 := by
  rintro ⟨K, h⟩
  obtain ⟨e⟩ := jac_banana 1
  have h1 : Unique (Fin (K + 1) → ZMod 1) := inferInstance
  have h2 : Unique (ZMod 1) := inferInstance
  exact h (K + 1) (by omega) ⟨_, inferInstance, banana 1, (banana_twoConnected le_rfl).biconnected,
    ⟨e.trans AddEquiv.ofUnique⟩⟩

/-- Finiteness for exponent at most `n` implies Conjecture 36 for `n ≥ 2`. -/
theorem rankConjecture_of_finite {n : ℕ} (hn : 2 ≤ n) (h : FiniteConjecture n) :
    RankConjecture n := by
  obtain ⟨S, hS, h⟩ := h
  obtain ⟨N, hN⟩ := (hS.image fun p => Nat.card p.2.Jac).bddAbove
  refine ⟨N, fun k hk => ?_⟩
  rintro ⟨V, _, G, hG, ⟨e⟩⟩
  have hkill : G.Kills n := fun x => e.injective (by
    rw [map_nsmul, map_zero]; funext i
    change n • e x i = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])
  obtain ⟨p, hp, hi⟩ := h V G hG (jacExp_ne_zero hG.1)
    (Nat.le_of_dvd (by omega) (kills_iff_dvd.1 hkill))
  obtain ⟨g⟩ := hi.jac
  have h1 : Nat.card p.2.Jac = n ^ k := by
    rw [← Nat.card_congr (g.symm.trans e).symm.toEquiv, Nat.card_fun]; simp
  have h2 : n ^ k ≤ N := by rw [← h1]; exact hN ⟨p, hp, rfl⟩
  have h3 : k < n ^ k := Nat.lt_pow_self (by omega)
  omega

/-- Conjecture 36 holds for `2 ≤ n ≤ 5`. -/
theorem rankConjecture_of_le_five {n : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 5) : RankConjecture n :=
  rankConjecture_of_finite hn (finiteConjecture_of_le_five hn')

/-! ### Proposition 2 of the paper -/

/-- the dipole at `a`, `b` -/
def dip (a b : V) : V → ℤ := fun x => (if x = a then 1 else 0) - if x = b then 1 else 0

theorem dip_sum (a b : V) : ∑ x, dip a b x = 0 := by simp [dip]

theorem sum_mul_dip (f : V → ℤ) (a b : V) : ∑ x, f x * dip a b x = f a - f b := by
  simp [dip, mul_sub, Finset.sum_sub_distrib]

theorem IsPotential.lap_dip (h : G.IsPotential d a b φ) : G.lap φ = fun x => (d : ℤ) * dip a b x := by
  funext x; rw [h.lap_eq, dip]; split_ifs <;> ring

/-- If `Jac = (Z/3)^r + Z/2`: currents are products of the `w` modulo 2, and some `w` is odd. -/
theorem parity (hG : G.Connected) {r : ℕ} (e : G.Jac ≃+ (Fin r → ZMod 3) × ZMod 2)
    (φ : V → V → V → ℤ) (h : ∀ a b, G.IsPotential 6 a b (φ a b)) :
    (∀ a b a' b', (2 : ℤ) ∣ (φ a b a' - φ a b b') - φ a b a * φ a' b' a') ∧
      ∃ a b, G.m a b ≠ 0 ∧ ¬ (2 : ℤ) ∣ φ a b a := by
  have hd : 0 < 6 := by norm_num
  -- a class without component in Z/2 is even
  have hhalf : ∀ x : G.Jac, (e x).2 = 0 → ∃ y : G.Jac, x = 2 • y := by
    intro x hx
    refine ⟨2 • x, e.injective ?_⟩
    rw [← mul_nsmul, map_nsmul]
    ext i
    · change (e x).1 i = (2 * 2) • (e x).1 i
      exact (by decide : ∀ z : ZMod 3, z = (2 * 2) • z) _
    · change (e x).2 = (2 * 2) • (e x).2
      rw [hx]; simp
  have heven : ∀ D (hD : ∑ v, D v = 0), (e (G.cls D hD)).2 = 0 → ∀ u v,
      (2 : ℤ) ∣ ∑ x, φ u v x * D x := by
    intro D hD hz u v
    obtain ⟨y, hy⟩ := hhalf _ hz
    obtain ⟨D', hD', rfl⟩ := cls_surj y
    have h0 : ∑ v, (D v - 2 * D' v) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hD, hD']; ring
    have h1 : G.cls _ h0 = 0 := by
      rw [← sub_eq_zero.2 hy]
      unfold cls
      rw [← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_sub]
      exact congrArg _ (Subtype.ext (funext fun v => by simp))
    obtain ⟨g, hg⟩ := cls_eq_zero.1 h1
    have h2 : ∀ x, D x = 2 * D' x + G.lap g x := fun x => by rw [hg]; ring
    have h3 : ∑ x, φ u v x * D x = 2 * ∑ x, φ u v x * D' x + 6 * (g u - g v) := by
      have := pair_lap (G := G) g (φ u v)
      rw [(h u v).lap_dip] at this
      rw [← sum_mul_dip g u v, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      have h4 : ∑ x, φ u v x * D x = ∑ x, 2 * (φ u v x * D' x) + ∑ x, φ u v x * G.lap g x := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by rw [h2]; ring
      rw [h4, this, Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun x _ => by push_cast; ring
    rw [h3]; omega
  let y : V → V → ZMod 2 := fun a b => (e (G.cls _ (dip_sum a b))).2
  have hc0 : ∀ a b, y a b = 0 → ∀ u v, (2 : ℤ) ∣ φ u v a - φ u v b := fun a b hy u v => by
    rw [← sum_mul_dip]; exact heven _ _ hy u v
  have hc1 : ∀ a b a' b', y a b ≠ 0 → y a' b' ≠ 0 → ∀ u v,
      (2 : ℤ) ∣ (φ u v a - φ u v b) - (φ u v a' - φ u v b') := by
    intro a b a' b' h1 h2 u v
    have h0 : ∑ x, (dip a b x - dip a' b' x) = 0 := by
      rw [Finset.sum_sub_distrib, dip_sum, dip_sum]; rfl
    have h3 : (e (G.cls _ h0)).2 = 0 := by
      have : G.cls _ h0 = G.cls _ (dip_sum a b) - G.cls _ (dip_sum a' b') := by
        unfold cls; rw [← QuotientAddGroup.mk_sub]; rfl
      rw [this, map_sub]
      change y a b - y a' b' = 0
      revert h1 h2
      generalize y a b = z
      generalize y a' b' = z'
      revert z z'; decide
    have h4 := heven _ h0 h3 u v
    simp only [mul_sub, Finset.sum_sub_distrib, sum_mul_dip] at h4
    exact h4
  have hrec := fun a b a' b' => (h a b).reciprocity hd (h a' b')
  have hb := fun a b => (h a b).base
  refine ⟨?_, ?_⟩
  · intro a b a' b'
    by_cases h1 : y a b = 0
    · have h2 := hc0 a b h1 a' b'
      have h3 := hc0 a b h1 a b
      rw [hrec] at h2
      rw [hb, sub_zero] at h3
      exact dvd_sub h2 (Dvd.dvd.mul_right h3 _)
    · by_cases h2 : y a' b' = 0
      · have h3 := hc0 a' b' h2 a b
        have h4 := hc0 a' b' h2 a' b'
        rw [hb, sub_zero] at h4
        exact dvd_sub h3 (Dvd.dvd.mul_left h4 _)
      · have h3 := hc1 a' b' a b h2 h1 a b
        have h4 := hc1 a b a' b' h1 h2 a' b'
        rw [hb, sub_zero] at h3 h4
        rw [hrec] at h4
        obtain ⟨p, hp⟩ := h3
        obtain ⟨q, hq⟩ := h4
        rcases Int.even_or_odd (φ a b a) with ⟨s, hs⟩ | ⟨s, hs⟩
        · have : φ a b a' - φ a b b' = 2 * (p + s) := by linarith
          rw [this, hs]
          exact ⟨p + s - s * φ a' b' a', by ring⟩
        · have h5 : φ a' b' a' = 2 * (p + s - q) + 1 := by linarith
          have h6 : φ a b a' - φ a b b' = 2 * (p + s) + 1 := by linarith
          rw [h6, h5, hs]
          exact ⟨p + s - (2 * s * (p + s - q) + s + (p + s - q)), by ring⟩
  · by_contra hcon
    push Not at hcon
    -- then 3 kills
    have hedge : ∀ a b, G.m a b ≠ 0 → ∃ f, G.lap f = fun x => (3 : ℤ) * dip a b x := by
      intro a b hab
      have hw := hcon a b hab
      have hall : ∀ v, (2 : ℤ) ∣ φ a b v := by
        intro v
        by_cases h1 : y v b = 0
        · have := hc0 v b h1 a b
          rwa [hb, sub_zero] at this
        · by_cases h2 : y a b = 0
          · have := hc0 a b h2 v b
            rwa [hrec, hb, sub_zero] at this
          · have := hc1 v b a b h1 h2 a b
            rw [hb, sub_zero, sub_zero] at this
            exact (dvd_sub_left hw).1 this
      choose χ hχ using hall
      refine ⟨χ, funext fun x => ?_⟩
      have h1 := congrFun (h a b).lap_dip x
      have h2 : G.lap (φ a b) x = 2 * G.lap χ x := by
        rw [lap_apply, lap_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by rw [hχ x, hχ u]; ring
      rw [h2] at h1
      push_cast at h1
      linarith
    obtain ⟨r₀⟩ := hG.nonempty
    have hk : G.Kills 3 := kills_of_dipoles r₀ (hG.closed
      {v | ∃ f, G.lap f = fun x => ((3 : ℕ) : ℤ) * dip v r₀ x} (by
        rintro v ⟨f, hf⟩ u hvu
        obtain ⟨g, hg⟩ := hedge v u hvu
        refine ⟨f - g, ?_⟩
        rw [map_sub, hf, hg]
        funext x
        simp only [Pi.sub_apply, dip]; push_cast; ring) (s := r₀)
        ⟨0, by rw [map_zero]; funext x; simp [dip]⟩)
    have h1 := hk (e.symm (0, 1))
    rw [← map_nsmul, EmbeddingLike.map_eq_zero_iff] at h1
    have h2 : 3 • (1 : ZMod 2) = 0 := congrArg Prod.snd h1
    exact absurd h2 (by decide)

theorem theorem_two_aux (hG : G.TwoConnected) {r : ℕ} (e : G.Jac ≃+ (Fin r → ZMod 3) × ZMod 2) :
    G.IsoTo (banana 2) ∨ G.IsoTo (banana 6) ∨ G.IsoTo (cycle 6) := by
  have hB := hG.biconnected
  have hd : 0 < 6 := by norm_num
  have hk : G.Kills 6 := by
    intro x
    apply e.injective
    rw [map_nsmul, map_zero]
    ext i
    · change 6 • (e x).1 i = 0
      exact (by decide : ∀ z : ZMod 3, 6 • z = 0) _
    · change 6 • (e x).2 = 0
      generalize (e x).2 = z; revert z; decide
  choose φ h using fun a b => hk.exists_potential a b
  obtain ⟨hpar, a₀, b₀, hab₀, hodd⟩ := parity hG.2.1 e φ h
  by_contra hcon
  push Not at hcon
  obtain ⟨hn2, hn6, hnc⟩ := hcon
  have hsym : ∀ {u v}, G.m u v ≠ 0 → G.m v u ≠ 0 := fun {u v} h => by rwa [G.symm]
  have hmul := fun {a b} (hab : G.m a b ≠ 0) => (h a b).mul_le' hB hd (ne_of_edge hab)
  have hpos := fun {a b} (hab : G.m a b ≠ 0) => (h a b).pos hB hd (ne_of_edge hab)
  have hrec := fun a b a' b' => (h a b).reciprocity hd (h a' b')
  have hb := fun a b => (h a b).base
  have hrev : ∀ a b, φ b a b = φ a b a := fun a b => by
    have := hrec a b b a
    rw [hb, hb] at this; linarith
  have hw : ∀ {a b}, G.m a b ≠ 0 → φ a b a = 2 ∨ φ a b a = 3 ∨ φ a b a = 4 := by
    intro a b hab
    have h1 := hmul hab
    have h2 := hpos hab
    have h3 := edge_pos hab
    have h4 : φ a b a ≤ 6 := by push_cast at h1; nlinarith
    have h5 : φ a b a ≠ 1 := fun h' => hn6 ((h a b).banana_of_one hB hd hab h')
    have h6 : φ a b a ≠ 5 := fun h' => hnc ((h a b).cycle_of_top hB hd hab (by rw [h']; norm_num))
    have h7 : φ a b a ≠ 6 := fun h' => by
      have hi := (h a b).banana_of_top hB hd hab (by rw [h']; norm_num)
      have hk1 : G.Kills 1 := kills_of_jacExp (by rw [hi.jacExp_eq, jacExp_banana])
      have := hk1 (e.symm (0, 1))
      rw [one_nsmul, EmbeddingLike.map_eq_zero_iff] at this
      have h2 : (1 : ZMod 2) = 0 := congrArg Prod.snd this
      exact absurd h2 (by decide)
    omega
  -- an edge with potential 3
  have key : ∀ {a b}, G.m a b ≠ 0 → φ a b a = 3 →
      (∀ u, G.m a u ≠ 0 → φ a u a = 3) ∧ G.deg a = 4 := by
    intro a b hab h3
    have hne := ne_of_edge hab
    have hlt := (h a b).lt_top hB hd hne
    have hps := (h a b).pos_bot hB hd hne
    have hm1 : G.m a b = 1 := by
      have h1 := hmul hab
      rw [h3] at h1
      by_contra hm
      have hm2 : G.m a b = 2 := by push_cast at h1; omega
      apply hn2
      have hi := isoTo_banana (G := G) hne (two_of_nbr hB hne fun v hv => by
        have := (h a b).nbr_of_sum hB hd hne {b} (by
          rw [Finset.sum_singleton, hb, h3, hm2]; norm_num) hv
        simpa using this)
      rwa [hm2] at hi
    have hone : ∀ u, u ≠ b → G.m a u ≠ 0 → φ a b u = 2 := by
      intro u hub hau
      have hua := (ne_of_edge hau).symm
      by_contra hu2
      have hu1 : φ a b u = 1 := by have := hlt u hua; have := hps u hub; omega
      have hs := (h a b).sum_top hne
      have hT := (h a b).mul_le hB hd hne {b, u}
      rw [Finset.sum_pair hub.symm, hb, h3, hu1, hm1] at hT
      have hmu : G.m a u = 1 := by have := edge_pos hau; push_cast at hT; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), ← Finset.add_sum_erase _ _
        (Finset.mem_erase.2 ⟨hub, Finset.mem_univ u⟩), hb, h3, hu1, hm1, hmu] at hs
      obtain ⟨x, hx, hx1, -⟩ := exists_of_sum_one ((Finset.univ.erase b).erase u)
        (fun x => (G.m a x : ℤ) * (3 - φ a b x))
        (fun i _ => mul_nonneg (by positivity)
          (by have := (h a b).le_top hB hd hne i; omega)) (by push_cast at hs; linarith)
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
      have hax : G.m a x ≠ 0 := fun h => by rw [h] at hx1; simp at hx1
      have hxa := (ne_of_edge hax).symm
      -- the potential of the edge a u
      have hau' := ne_of_edge hau
      have hT := (h a u).mul_le hB hd hau' {b, u, x}
      rw [Finset.sum_insert (by simp [hub.symm, hx.2.symm]), Finset.sum_pair hx.1.symm, hm1, hmu,
        hb] at hT
      have hwu := hw hau
      have h1 := hrec a b a u
      rw [h3, hu1] at h1
      have h2 := hpar a b a u
      rw [h3, hu1] at h2
      have h4 := hpar a u a x
      have h5 := (h a u).lt_top hB hd hau' x hxa
      have h6 := edge_pos hax
      have h7 : φ a u a = 2 ∨ φ a u a = 4 := by omega
      have h8 : (2 : ℤ) ∣ φ a u a - φ a u x := by
        rcases h7 with h7 | h7 <;> rw [h7] at h4 ⊢ <;> omega
      have h9 : (2 : ℤ) ≤ φ a u a - φ a u x := by omega
      have h10 : (2 : ℤ) ≤ (G.m a x : ℤ) * (φ a u a - φ a u x) := by nlinarith
      have h11 : φ a u b = 0 := by push_cast at hT; omega
      exact ((h a u).pos_bot hB hd hau' b hub.symm).ne' h11
    constructor
    · intro u hau
      by_cases hub : u = b
      · rw [hub, h3]
      · have h1 := hpar a b a u
        rw [h3, hone u hub hau] at h1
        have := hw hau
        omega
    · have hs := (h a b).sum_top hne
      have : ∑ u, (G.m a u : ℤ) * (φ a b a - φ a b u)
          = ∑ u, ((G.m a u : ℤ) + if u = b then 2 else 0) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hub : u = b
        · subst hub; simp [hb, h3, hm1]
        · by_cases hu : G.m a u = 0
          · simp [hu, hub]
          · simp [hub, hone u hub hu, h3]
      rw [this, Finset.sum_add_distrib, ← deg_cast] at hs
      simp at hs
      omega
  have h30 : φ a₀ b₀ a₀ = 3 := by have := hw hab₀; omega
  have hall := hG.2.1.closed {v | (∀ u, G.m v u ≠ 0 → φ v u v = 3) ∧ G.deg v = 4} (by
    intro v hv u hvu
    exact key (hsym hvu) (by rw [hrev]; exact hv.1 u hvu)) (s := a₀) (key hab₀ h30)
  have : Nonempty V := ⟨a₀⟩
  have hF := foster hd φ h
  have hF' : ∀ a ∈ Finset.univ, ∑ b, (G.m a b : ℤ) * φ a b a = 12 := by
    intro a _
    have : ∀ b ∈ Finset.univ, (G.m a b : ℤ) * φ a b a = G.m a b * 3 := fun b _ => by
      by_cases hab : G.m a b = 0
      · simp [hab]
      · rw [(hall a).1 b hab]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, ← deg_cast, (hall a).2]
    norm_num
  rw [Finset.sum_congr rfl hF'] at hF
  simp at hF
  linarith

omit [DecidableEq V] in
/-- Proposition 2 of the paper. -/
theorem jac_three_two (hG : G.TwoConnected) {r : ℕ}
    (e : Nonempty (G.Jac ≃+ (Fin r → ZMod 3) × ZMod 2)) :
    (r = 0 ∧ G.IsoTo (banana 2)) ∨ (r = 1 ∧ (G.IsoTo (banana 6) ∨ G.IsoTo (cycle 6))) := by
  classical
  obtain ⟨e⟩ := e
  have hcard : Nat.card G.Jac = 3 ^ r * 2 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_fun]; simp
  have hc : ∀ {n : ℕ} {m : ℕ} {H : Multigraph (Fin n)}, G.IsoTo H → Nonempty (H.Jac ≃+ ZMod m) →
      3 ^ r * 2 = m := by
    rintro n m H hi ⟨f⟩
    obtain ⟨g⟩ := hi.jac
    rw [← hcard, Nat.card_congr (g.trans f).toEquiv, Nat.card_zmod]
  have h6 : 3 ^ r * 2 = 6 → r = 1 := fun h => by
    have : 3 ^ r = 3 ^ 1 := by omega
    exact Nat.pow_right_injective (by norm_num) this
  rcases theorem_two_aux hG e with hi | hi | hi
  · refine Or.inl ⟨?_, hi⟩
    have h1 := hc hi (jac_banana 2)
    have : 3 ^ r = 3 ^ 0 := by omega
    exact Nat.pow_right_injective (by norm_num) this
  · exact Or.inr ⟨h6 (hc hi (jac_banana 6)), Or.inl hi⟩
  · exact Or.inr ⟨h6 (hc hi jac_cycle_six), Or.inr hi⟩

/-! ## Lemmas 7 and 8 of the paper, collected

`G` is 2-connected, `d ≥ 1`, `ab` is an edge and `φ` is its potential: `Lφ = d[a] - d[b]`, `φ b = 0`.
If `d` kills the Jacobian, the potential exists (`Kills.exists_potential`); the lemmas need only
the potential. The number `w_e` of the paper is `φ a`. Parts (iii) and (iv) of Lemma 7 are
`IsPotential.reciprocity` and `foster`. -/

/-- **Lemma 7 (i).** `w_e ≥ 1`, `0 ≤ φ ≤ w_e`; only `a` has potential `w_e`, only `b` has `0`. -/
theorem lemma1_i (hG : G.TwoConnected) (hd : 0 < d) (hab : G.m a b ≠ 0)
    (h : G.IsPotential d a b φ) :
    1 ≤ φ a ∧ (∀ v, 0 ≤ φ v ∧ φ v ≤ φ a) ∧ (∀ v, φ v = φ a ↔ v = a) ∧ ∀ v, φ v = 0 ↔ v = b := by
  have hB := hG.biconnected
  have hne := ne_of_edge hab
  refine ⟨h.pos hB hd hne, fun v => ⟨h.nonneg hB hd hne v, h.le_top hB hd hne v⟩, fun v => ?_,
    fun v => ?_⟩
  · refine ⟨fun e => ?_, fun e => by rw [e]⟩
    by_contra hv; exact (h.lt_top hB hd hne v hv).ne e
  · refine ⟨fun e => ?_, fun e => by rw [e, h.base]⟩
    by_contra hv; exact (h.pos_bot hB hd hne v hv).ne' e

/-- **Lemma 7 (ii).** For `1 ≤ j ≤ w_e` the currents through the edges between `{φ ≥ j}` and
`{φ < j}` add up to `d`; and an edge `uv` with `φ v ≤ φ u` crosses exactly `φ u - φ v` levels,
the levels `j` with `φ v < j ≤ φ u`. -/
theorem lemma1_ii (h : G.IsPotential d a b φ) :
    (∀ j, 1 ≤ j → j ≤ φ a →
      ∑ v with j ≤ φ v, ∑ u with φ u < j, (G.m v u : ℤ) * (φ v - φ u) = d) ∧
    ∀ u v, φ v ≤ φ u → ((Finset.Ioc (φ v) (φ u)).card : ℤ) = φ u - φ v :=
  ⟨fun _ h0 h1 => h.level_sum (by omega) h1, fun u v huv => by rw [Int.card_Ioc]; omega⟩

/-- **Lemma 7 (v).** Let `0 < j < w_e`. If all edges with positive current that have an end in
`U_j = {φ = j}` have the same vertex `x` of `U_j` as this end, then `U_j = {x}`.
If there is no such edge, `U_j` is empty. -/
theorem lemma1_v (hG : G.TwoConnected) (h : G.IsPotential d a b φ) {j : ℤ}
    (h0 : 0 < j) (h1 : j < φ a) :
    (∀ x, φ x = j → (∀ v u, φ v = j → G.m v u ≠ 0 → φ u ≠ j → v = x) → ∀ v, φ v = j ↔ v = x) ∧
    ((∀ v u, φ v = j → G.m v u ≠ 0 → φ u = j) → ∀ v, φ v ≠ j) :=
  ⟨fun x hx hall v => ⟨h.level_unique hG.biconnected h0 h1 x hall v, fun e => by rw [e]; exact hx⟩,
    h.level_empty hG.biconnected h0 h1⟩

/-- **Lemma 8 (a).** All edges at `a` and at `b` have positive current, with sum `d`. -/
theorem lemma2_a (hG : G.TwoConnected) (hd : 0 < d) (hab : G.m a b ≠ 0)
    (h : G.IsPotential d a b φ) :
    (∀ u, G.m a u ≠ 0 → 0 < φ a - φ u) ∧ ∑ u, (G.m a u : ℤ) * (φ a - φ u) = d ∧
    (∀ u, G.m b u ≠ 0 → 0 < φ u - φ b) ∧ ∑ u, (G.m b u : ℤ) * (φ u - φ b) = d := by
  have hB := hG.biconnected
  have hne := ne_of_edge hab
  refine ⟨fun u hu => ?_, h.sum_top hne, fun u hu => ?_, ?_⟩
  · have := h.lt_top hB hd hne u (ne_of_edge hu).symm; omega
  · have := h.pos_bot hB hd hne u (ne_of_edge hu).symm; rw [h.base]; omega
  · simp only [h.base, sub_zero]; exact h.sum_bot hne

/-- **Lemma 8 (b).** `deg a ≤ d + 1 - w_e ≤ d`, and `w_e = 1` only for `d` parallel edges. -/
theorem lemma2_b (hG : G.TwoConnected) (hd : 0 < d) (hab : G.m a b ≠ 0)
    (h : G.IsPotential d a b φ) :
    (G.deg a : ℤ) ≤ d + 1 - φ a ∧ G.deg a ≤ d ∧ (φ a = 1 → G.IsoTo (banana d)) := by
  have h1 := h.deg_le hG.biconnected hd hab
  have h2 := h.pos hG.biconnected hd (ne_of_edge hab)
  exact ⟨by omega, by omega, h.banana_of_one hG.biconnected hd hab⟩

/-- **Lemma 8 (c).** `w_e = d` only for a single edge, `w_e = d - 1` only for the cycle `C_d`. -/
theorem lemma2_c (hG : G.TwoConnected) (hd : 0 < d) (hab : G.m a b ≠ 0)
    (h : G.IsPotential d a b φ) :
    (φ a = d → G.IsoTo (banana 1)) ∧ (φ a = d - 1 → G.IsoTo (cycle d)) :=
  ⟨h.banana_of_top hG.biconnected hd hab, h.cycle_of_top hG.biconnected hd hab⟩

end Multigraph
end JacobianExponent

open JacobianExponent Multigraph
#print axioms lemma1_i
#print axioms lemma1_ii
#print axioms IsPotential.reciprocity
#print axioms foster
#print axioms lemma1_v
#print axioms lemma2_a
#print axioms lemma2_b
#print axioms lemma2_c
#print axioms exponent_one_iff
#print axioms exponent_two_iff
#print axioms exponent_three_iff
#print axioms exponent_four_iff
#print axioms exponent_five_iff
#print axioms jacExp_ne_zero
#print axioms two_mul_numEdges
#print axioms exponent_le_five_list
#print axioms exponent_le_five_bounds
#print axioms finiteConjecture_of_le_five
#print axioms boundedConjecture_of_le_five
#print axioms doubledPath_kills
#print axioms doubledPath_twoConnected
#print axioms doubledPath_simple
#print axioms jacExp_doubledPath
#print axioms not_boundedConjecture
#print axioms not_finiteConjecture
#print axioms conjecture_false
#print axioms doubledPathPlus_kills
#print axioms doubledPathPlus_twoConnected
#print axioms doubledPathPlus_simple
#print axioms jac_doubledPathPlus
#print axioms not_rankConjecture_eight
#print axioms rankConjecture_false
#print axioms not_rankConjecture_one
#print axioms rankConjecture_of_le_five
#print axioms jac_banana
#print axioms jac_cycle_three
#print axioms jac_cycle_four
#print axioms jac_cycle_five
#print axioms jac_cycle_six
#print axioms jac_trianglePlus
#print axioms jac_complete
#print axioms jac_three_two
