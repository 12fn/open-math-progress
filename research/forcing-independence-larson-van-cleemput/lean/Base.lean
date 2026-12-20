import Mathlib.Combinatorics.SimpleGraph.Clique

/-! Forcing independent sets, in the sense of Larson and Van Cleemput. -/
open Finset SimpleGraph
namespace Forcing

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def Forces (F I : Finset V) : Prop :=
  G.IsMaximumIndepSet I ∧ F ⊆ I ∧ ∀ J, G.IsMaximumIndepSet J → F ⊆ J → J = I

noncomputable def number : ℕ :=
  sInf {n | ∃ F I, Forces G F I ∧ F.card = n}

def EmptyAntiCore : Prop :=
  ∀ x, ∃ I, G.IsMaximumIndepSet I ∧ x ∈ I

def WellCovered : Prop :=
  ∀ S : Finset V, Maximal G.IsIndepSet (S : Set V) → G.IsMaximumIndepSet S

def Counterexample : Prop :=
  EmptyAntiCore G ∧ number G = G.indepNum ∧ ¬ WellCovered G

def Exchange : Prop :=
  ∀ I, G.IsMaximumIndepSet I → ∀ x ∈ I, ∃ J, G.IsMaximumIndepSet J ∧
    (∀ z ∈ I, z ≠ x → z ∈ J) ∧ x ∉ J

variable {G}

lemma maxCard {I : Finset V} (h : G.IsMaximumIndepSet I) :
    I.card = G.indepNum := G.maximumIndepSet_card_eq_indepNum I h

lemma eqMax {I J : Finset V} (hI : G.IsMaximumIndepSet I)
    (hJ : G.IsMaximumIndepSet J) (h : I ⊆ J) : I = J :=
  eq_of_subset_of_card_le h (hI.maximum J hJ.isIndepSet)

lemma selfForces {I : Finset V} (hI : G.IsMaximumIndepSet I) : Forces G I I :=
  ⟨hI, Subset.rfl, fun _ hJ h => (eqMax hI hJ h).symm⟩

lemma achieved (G : SimpleGraph V) :
    ∃ F I, Forces G F I ∧ F.card = number G := by
  obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
  exact Nat.sInf_mem (s := {n | ∃ F I, Forces G F I ∧ F.card = n})
    ⟨I.card, I, I, selfForces hI, rfl⟩

theorem number_eq_iff_exchange : number G = G.indepNum ↔ Exchange G := by
  classical
  constructor
  · intro full I hI x hx
    by_contra no
    have force : Forces G (I.erase x) I := by
      refine ⟨hI, erase_subset _ _, ?_⟩
      intro J hJ sub
      have keep : ∀ z ∈ I, z ≠ x → z ∈ J :=
        fun _ hz ne => sub (mem_erase.mpr ⟨ne, hz⟩)
      have hxJ : x ∈ J := by
        by_contra miss
        exact no ⟨J, hJ, keep, miss⟩
      refine (eqMax hI hJ ?_).symm
      intro z hz
      by_cases eq : z = x
      · exact eq ▸ hxJ
      · exact keep z hz eq
    have le : number G ≤ (I.erase x).card :=
      Nat.sInf_le (s := {n | ∃ F K, Forces G F K ∧ F.card = n})
        ⟨_, _, force, rfl⟩
    rw [full, ← maxCard hI] at le
    exact (not_lt_of_ge le) (card_lt_card (erase_ssubset hx))
  · intro ex
    obtain ⟨F, I, ⟨hI, sub, uniq⟩, size⟩ := achieved G
    have eq : F = I := by
      apply Subset.antisymm sub
      intro x hx
      by_contra miss
      obtain ⟨J, hJ, keep, out⟩ := ex I hI x hx
      have same := uniq J hJ (fun z hz => keep z (sub hz) (by
        rintro rfl
        exact miss hz))
      exact out (same.symm ▸ hx)
    rw [← size, eq, maxCard hI]

omit [Fintype V] in
lemma indepMono {S I : Finset V} (hI : G.IsIndepSet I) (h : S ⊆ I) :
    G.IsIndepSet S :=
  G.isIndepSet_iff.mpr ((G.isIndepSet_iff.mp hI).mono (coe_subset.mpr h))

omit [Fintype V] in
lemma indepInsert [DecidableEq V] {S : Finset V} {x : V}
    (hs : G.IsIndepSet S) (h : ∀ z ∈ S, ¬ G.Adj x z) :
    G.IsIndepSet (↑(insert x S : Finset V) : Set V) := by
  rw [coe_insert, isIndepSet_iff]
  exact (G.isIndepSet_iff.mp hs).insert (fun z hz _ =>
    ⟨h z hz, fun e => h z hz e.symm⟩)

omit [Fintype V] in
lemma noEdge {I : Finset V} (h : G.IsIndepSet I) {x y : V}
    (hx : x ∈ I) (hy : y ∈ I) : ¬ G.Adj x y :=
  fun e => G.isIndepSet_iff.mp h hx hy e.ne e

lemma hasEdge {I : Finset V} (hI : G.IsMaximumIndepSet I) {v : V} (hv : v ∉ I) :
    ∃ w ∈ I, G.Adj v w := by
  classical
  by_contra! h
  have le := hI.maximum _ (indepInsert hI.isIndepSet h)
  rw [card_insert_of_notMem hv] at le
  omega

end Forcing
