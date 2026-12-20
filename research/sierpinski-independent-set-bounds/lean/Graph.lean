import Matching
import Limit
import Mathlib.Combinatorics.SimpleGraph.Clique

open Finset
noncomputable section
namespace Gasket
open scoped Classical

/-- Interior vertices are the new junctions and the disjoint old interiors. -/
def Inside (A : Type) [DecidableEq A] [Fintype A] : ℕ → Type
  | 0 => Empty
  | n+1 => Edge A ⊕ (A × Inside A n)

abbrev V (A : Type) [DecidableEq A] [Fintype A] (n : ℕ) := A ⊕ Inside A n

variable {A : Type} [DecidableEq A] [Fintype A]

instance insideFinite (n : ℕ) : Fintype (Inside A n) := by
  induction n with
  | zero => exact (inferInstance : Fintype Empty)
  | succ n ih =>
    letI := ih
    exact (inferInstance : Fintype (Edge A ⊕ (A × Inside A n)))

lemma vertex_count (n : ℕ) : (Fintype.card (V A n) : ℝ) =
    (Fintype.card A : ℝ) * ((Fintype.card A : ℝ) ^ n + 1) / 2 := by
  induction n with
  | zero =>
    change (Fintype.card (A ⊕ Empty) : ℝ) = _
    simp
    ring
  | succ n ih =>
    change (Fintype.card (A ⊕ (Edge A ⊕ (A × Inside A n))) : ℝ) = _
    simp only [V, Fintype.card_sum, Fintype.card_prod, Nat.cast_add, Nat.cast_mul, card_edge,
      Nat.cast_choose_two, pow_succ] at ih ⊢
    linear_combination (Fintype.card A : ℝ) * ih

def pair (i j : A) (h : j ≠ i) : Edge A :=
  ⟨{i,j}, mem_powersetCard.mpr ⟨subset_univ _, by simp [h.symm]⟩⟩

def copyMap (n : ℕ) (i : A) : V A n → V A (n+1)
  | .inl j => if h : j = i then .inl i else .inr (.inl (pair i j h))
  | .inr x => .inr (.inr (i,x))

lemma copy_inj (n : ℕ) (i : A) : Function.Injective (copyMap n i) := by
  rintro (j|x) (k|y)
  · by_cases hj : j = i <;> by_cases hk : k = i <;> simp [copyMap,hj,hk]
    intro he
    have eq : ({i,j} : Finset A) = {i,k} := congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj he))
    have : j ∈ ({i,k} : Finset A) := eq ▸ (by simp : j ∈ ({i,j} : Finset A))
    simpa [hj] using this
  · by_cases hj : j = i <;> simp [copyMap,hj]
    intro he; cases Sum.inr.inj he
  · by_cases hk : k = i <;> simp [copyMap,hk]
    intro he; cases Sum.inr.inj he
  · simp [copyMap]
    exact fun he => congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj he))

def copy (n : ℕ) (i : A) : V A n ↪ V A (n+1) := ⟨copyMap n i,copy_inj n i⟩

/-- The graph at stage zero is complete. New edges are precisely the union
of the edge sets of the embedded copies. -/
def SG (A : Type) [DecidableEq A] [Fintype A] : (n : ℕ) → SimpleGraph (V A n)
  | 0 => ⊤
  | n+1 => ⨆ i : A, (SG A n).map (copy n i)

lemma indep_step (n : ℕ) (s : Set (V A (n+1))) :
    (SG A (n+1)).IsIndepSet s ↔ ∀ i, (SG A n).IsIndepSet (copy n i ⁻¹' s) := by
  rw [SG]
  constructor
  · intro h i x hx y hy hn hadj
    exact h hx hy ((copy n i).injective.ne hn) (SimpleGraph.iSup_adj.mpr
      ⟨i, (SimpleGraph.map_adj_apply).mpr hadj⟩)
  · intro h x hx y hy _ hadj
    obtain ⟨i, hi⟩ := SimpleGraph.iSup_adj.mp hadj
    obtain ⟨u,v,hu,rfl,rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp hi
    exact h i hx hy hu.ne hu

def join (n : ℕ) : Finset A × Set (Inside A n) ≃ Set (V A n) :=
  (Fintype.finsetEquivSet.prodCongr (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow A (Inside A n) Prop).symm

def fill (n : ℕ) : Finset (Edge A) × (A → Set (Inside A n)) ≃ Set (Inside A (n+1)) :=
  (Fintype.finsetEquivSet.prodCongr (Equiv.curry A (Inside A n) Prop).symm).trans
    (Equiv.sumArrowEquivProdArrow (Edge A) (A × Inside A n) Prop).symm

lemma restrict_copy (n : ℕ) (s : Finset A) (t : Finset (Edge A)) (u : A → Set (Inside A n))
    (i : A) :
    copy n i ⁻¹' (join (n+1) (s,fill n (t,u))) = join n (row i s t,u i) := by
  ext x
  rcases x with j|x
  · rw [Set.mem_preimage]
    change copyMap n i (.inl j) ∈ _ ↔ j ∈ row i s t
    rw [copyMap, mem_row]
    split
    · rfl
    · rename_i h
      change pair i j h ∈ t ↔ ∃ e ∈ t, e.val = {i,j}
      constructor
      · exact fun ht => ⟨_,ht,rfl⟩
      · rintro ⟨e,he,hv⟩
        rwa [← show e = pair i j h from Subtype.ext hv]
  · rfl

end Gasket
