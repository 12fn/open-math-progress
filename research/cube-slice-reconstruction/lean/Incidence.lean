import Geometry
import Mathlib.Data.Fintype.Card

/-! Order definitions of vertices, graph and facets, and finite tests for incidence matrices. -/

noncomputable section
namespace Cube

variable {A B D : Type} [PartialOrder A] [PartialOrder B] [PartialOrder D]

def PointFace (a : A) := (¬∀ b, a ≤ b) ∧ ∀ b, b ≤ a → (∀ c, b ≤ c) ∨ b = a
def MaxFace (a : A) := (¬∀ b, b ≤ a) ∧ ∀ b, a ≤ b → (∀ c, c ≤ b) ∨ b = a

abbrev Nodes (A : Type) [PartialOrder A] := {a : A // PointFace a}
abbrev Facets (A : Type) [PartialOrder A] := {a : A // MaxFace a}

def Adj (x y : Nodes A) : Prop :=
  x ≠ y ∧ ∃ a : A, ∀ z : Nodes A, z.val ≤ a ↔ z = x ∨ z = y

def SameGraph (A B : Type) [PartialOrder A] [PartialOrder B] :=
  ∃ e : Nodes A ≃ Nodes B, ∀ x y, Adj x y ↔ Adj (e x) (e y)

theorem SameGraph.trans (ab : SameGraph A B) (bc : SameGraph B D) : SameGraph A D := by
  obtain ⟨e,h⟩ := ab
  obtain ⟨f,k⟩ := bc
  exact ⟨e.trans f, fun x y => (h x y).trans (k _ _)⟩

def nodeMap (e : A ≃o B) : Nodes A ≃ Nodes B :=
  e.toEquiv.subtypeEquiv fun a => by
    change PointFace a ↔ PointFace (e a)
    unfold PointFace
    refine and_congr (not_congr (e.toEquiv.forall_congr fun b => e.le_iff_le.symm)) ?_
    refine e.toEquiv.forall_congr fun b => ?_
    change (b ≤ a → _ ∨ _) ↔ (e b ≤ e a → _ ∨ e b = e a)
    rw [e.le_iff_le, e.injective.eq_iff]
    exact imp_congr_right fun _ => or_congr (e.toEquiv.forall_congr fun c => e.le_iff_le.symm) Iff.rfl

def facetMap (e : A ≃o B) : Facets A ≃ Facets B :=
  e.toEquiv.subtypeEquiv fun a => by
    change MaxFace a ↔ MaxFace (e a)
    unfold MaxFace
    refine and_congr (not_congr (e.toEquiv.forall_congr fun b => e.le_iff_le.symm)) ?_
    refine e.toEquiv.forall_congr fun b => ?_
    change (a ≤ b → _ ∨ _) ↔ (e a ≤ e b → _ ∨ e b = e a)
    rw [e.le_iff_le, e.injective.eq_iff]
    exact imp_congr_right fun _ => or_congr (e.toEquiv.forall_congr fun c => e.le_iff_le.symm) Iff.rfl

theorem sameOfOrder (e : A ≃o B) : SameGraph A B := by
  refine ⟨nodeMap e, fun x y => ?_⟩
  unfold Adj
  refine and_congr (not_congr (nodeMap e).injective.eq_iff.symm) ?_
  refine e.toEquiv.exists_congr fun a => (nodeMap e).forall_congr fun z => ?_
  change (z.val ≤ a ↔ _) ↔ (e z.val ≤ e a ↔ _)
  rw [e.le_iff_le, (nodeMap e).injective.eq_iff, (nodeMap e).injective.eq_iff]

variable {I U J : Type} {R : U → I → Prop}

def Separates (R : U → I → Prop) :=
  (∀ i, ∃ u, ¬ R u i) ∧ ∀ i j, (∀ u, R u i → R u j) → j = i

def PairTest (R : U → I → Prop) (i j : I) :=
  i ≠ j ∧ ∀ k, (∀ u, R u i → R u j → R u k) → k = i ∨ k = j

namespace Separates

variable (h : Separates R)

def emptyCell (h : Separates R) : Cells R :=
  ⟨∅, fun i hi => by
    obtain ⟨u,hu⟩ := h.1 i
    exact (hu (hi u (fun _ hj => False.elim hj))).elim⟩

def single (h : Separates R) (i : I) : Cells R :=
  ⟨{i}, fun j hj => h.2 i j fun u hu => hj u (by simpa using hu)⟩

theorem single_le (i : I) (T : Cells R) : h.single i ≤ T ↔ i ∈ T.val :=
  Set.singleton_subset_iff

def node (h : Separates R) (i : I) : Nodes (Cells R) :=
  ⟨h.single i, by
    refine ⟨fun hall => (h.single_le i h.emptyCell).mp (hall _), ?_⟩
    intro T ht
    by_cases hi : i ∈ T.val
    · exact Or.inr (le_antisymm ht ((h.single_le i _).mpr hi))
    · left
      intro S j hj
      have he : j = i := ht hj
      exact (hi (he ▸ hj)).elim⟩

def index (h : Separates R) : I ≃ Nodes (Cells R) :=
  Equiv.ofBijective h.node (by
    constructor
    · intro i j hij
      have hs : h.single i ≤ h.single j := le_of_eq (congrArg Subtype.val hij)
      exact (h.single_le _ _).mp hs
    · rintro ⟨T,hn,hmin⟩
      have hne : T.val.Nonempty := by
        by_contra he
        exact hn fun S i hi => (he ⟨i,hi⟩).elim
      obtain ⟨i,hi⟩ := hne
      rcases hmin _ ((h.single_le i T).mpr hi) with hem | heq
      · exact ((h.single_le i h.emptyCell).mp (hem _)).elim
      · exact ⟨i, Subtype.ext heq⟩)

theorem adj (i j : I) : Adj (h.index i) (h.index j) ↔ PairTest R i j := by
  unfold Adj PairTest
  refine and_congr (not_congr h.index.injective.eq_iff) ?_
  have key (T : Cells R) (k : I) :
      ((h.index k).val ≤ T ↔ h.index k = h.index i ∨ h.index k = h.index j) ↔
        (k ∈ T.val ↔ k = i ∨ k = j) := by
    rw [h.index.injective.eq_iff, h.index.injective.eq_iff, ← h.single_le]
    rfl
  constructor
  · rintro ⟨T,hT⟩ k hk
    have eqs (l) := (key T l).mp (hT _)
    apply (eqs k).mp
    exact T.property k fun u hu =>
      hk u (hu i ((eqs i).mpr (.inl rfl))) (hu j ((eqs j).mpr (.inr rfl)))
  · intro hp
    let T : Cells R := ⟨{k | k = i ∨ k = j}, by
      intro k hk
      apply hp k
      intro u hui huj
      apply hk u
      rintro l (rfl|rfl)
      · exact hui
      · exact huj⟩
    refine ⟨T, ?_⟩
    intro z
    obtain ⟨k,rfl⟩ := h.index.surjective z
    exact (key T k).mpr Iff.rfl
end Separates

theorem sameCells {W : Type} {R' : W → I → Prop}
    (h : Separates R) (h' : Separates R')
    (eqs : ∀ i j, PairTest R i j ↔ PairTest R' i j) :
    SameGraph (Cells R) (Cells R') := by
  refine ⟨h.index.symm.trans h'.index, ?_⟩
  intro x y
  obtain ⟨i,rfl⟩ := h.index.surjective x
  obtain ⟨j,rfl⟩ := h.index.surjective y
  simpa only [Equiv.trans_apply, Equiv.symm_apply_apply, h.adj, h'.adj] using eqs i j


def row (R : U → I → Prop) (u : U) : Cells R :=
  ⟨{i | R u i}, fun _ hi => hi u fun _ hj => hj⟩

def FacetTest (R : U → I → Prop) (p : J → U) :=
  (∀ j, ∃ i, ¬ R (p j) i) ∧
  (∀ u, ∃ j, ∀ i, R u i → R (p j) i) ∧
  (∀ j k, (∀ i, R (p j) i → R (p k) i) → j = k)

namespace FacetTest

variable {p : J → U} (ht : FacetTest R p)
include ht

theorem major (T : Cells R) (hn : ¬ ∀ b, b ≤ T) : ∃ j, T ≤ row R (p j) := by
  by_contra h
  apply hn
  intro S i _
  apply T.property
  intro u hu
  obtain ⟨j,hj⟩ := ht.2.1 u
  exact (h ⟨j,fun k hk => hj k (hu k hk)⟩).elim

theorem proper (j : J) : ¬ ∀ b, b ≤ row R (p j) := by
  obtain ⟨i,hi⟩ := ht.1 j
  let top : Cells R := ⟨Set.univ, fun _ _ => trivial⟩
  exact fun h => hi (@h top i trivial)

def index (ht : FacetTest R p) : J ≃ Facets (Cells R) :=
  let f : J → Facets (Cells R) := fun j => ⟨row R (p j), ht.proper j, by
    intro T hT
    by_cases h : ∀ b, b ≤ T
    · exact .inl h
    obtain ⟨k,hk⟩ := ht.major T h
    have he := ht.2.2 j k (fun i hi => hk (hT hi))
    subst k
    exact .inr (le_antisymm hk hT)⟩
  Equiv.ofBijective f (by
    constructor
    · intro i j he
      have hs : row R (p i) ≤ row R (p j) := le_of_eq (congrArg Subtype.val he)
      exact ht.2.2 i j fun _ hi => hs hi
    · rintro ⟨T,hn,hm⟩
      obtain ⟨j,hj⟩ := ht.major T hn
      exact ⟨j,Subtype.ext ((hm _ hj).resolve_left (ht.proper j))⟩)

end FacetTest

theorem differentFacets {B' : Type} [PartialOrder B'] {n m : ℕ}
    (f : Fin n ≃ Facets A) (g : Fin m ≃ Facets B') (h : n ≠ m) :
    ¬ Nonempty (A ≃o B') := by
  rintro ⟨e⟩
  apply h
  simpa using Fintype.card_congr (f.trans ((facetMap e).trans g.symm))

end Cube
