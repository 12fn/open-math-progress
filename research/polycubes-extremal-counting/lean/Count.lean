import Cycle
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Reduction from geometric laws to a finite fixed-point sum. -/
namespace Extremal

variable {C E : Type} [DecidableEq C] [DecidableEq E] [Fintype C] [Fintype E]

/-- Number of remaining edges of one colour. -/
def width (c : E → C) (A : Finset E) (i : C) : ℝ :=
  ((A.filter fun x => c x = i).card : ℝ)

def box (c : E → C) (S : Finset C) (A : Finset E) : ℝ :=
  ∏ i ∈ S, width c A i

/-- Leave x as the only edge of its colour. -/
def single (c : E → C) (A : Finset E) (x : E) : Finset E :=
  A.filter fun y => c y ≠ c x ∨ y = x

omit [Fintype C] [Fintype E] in
private theorem split_box (c : E → C) (S : Finset C) (A : Finset E)
    (x : E) (hx : x ∈ A) :
    box c S A = box c S (A.erase x) +
      if c x ∈ S then box c S (single c A x) else 0 := by
  have other (i : C) (hi : i ≠ c x) : width c (A.erase x) i = width c A i := by
    have eq : (A.erase x).filter (fun y => c y = i) = A.filter (fun y => c y = i) := by
      ext y
      simp only [Finset.mem_filter,Finset.mem_erase]
      exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun he => hi (h.2.symm.trans (congrArg c he)),h.1⟩,h.2⟩⟩
    unfold width
    rw [eq]
  split
  next h =>
    have other' (i : C) (hi : i ≠ c x) : width c (single c A x) i = width c A i := by
      have eq : (single c A x).filter (fun y => c y = i) = A.filter (fun y => c y = i) := by
        ext y
        simp only [single,Finset.mem_filter]
        exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a =>
          ⟨⟨a.1,Or.inl (fun he => hi (a.2.symm.trans he))⟩,a.2⟩⟩
      unfold width
      rw [eq]
    have one : width c (single c A x) (c x) = 1 := by
      have eq : (single c A x).filter (fun y => c y = c x) = {x} := by
        ext y
        simp only [single,Finset.mem_filter,Finset.mem_singleton]
        exact ⟨fun a => a.1.2.resolve_left (not_not.mpr a.2),
          by rintro rfl; exact ⟨⟨hx,Or.inr rfl⟩,rfl⟩⟩
      simp [width,eq]
    have step : width c A (c x) = width c (A.erase x) (c x) + 1 := by
      have eq : A.filter (fun y => c y = c x) =
          insert x ((A.erase x).filter (fun y => c y = c x)) := by
        have e := Finset.filter_insert (fun y => c y = c x) x (A.erase x)
        simpa [Finset.insert_erase hx] using e
      unfold width
      rw [eq,Finset.card_insert_of_notMem (by simp)]
      simp
    unfold box
    rw [← Finset.prod_erase_mul _ (width c A) h,
        ← Finset.prod_erase_mul _ (width c (A.erase x)) h,
        ← Finset.prod_erase_mul _ (width c (single c A x)) h,one,step,mul_add]
    rw [Finset.prod_congr (rfl : S.erase (c x) = S.erase (c x))
          (fun i hi => other i (Finset.mem_erase.mp hi).1),
        Finset.prod_congr (rfl : S.erase (c x) = S.erase (c x))
          (fun i hi => other' i (Finset.mem_erase.mp hi).1)]
  next h =>
    rw [add_zero]
    exact (Finset.prod_congr rfl fun i hi => other i (fun e => h (e ▸ hi))).symm

/-- V S A is the normalized volume in coordinates S, with edges outside A
shrunk to zero. These are hypotheses, supplied in the paper proof. -/
structure Laws (T : Cuts E) (c : E → C) (V : Finset C → Finset E → ℝ) : Prop where
  upper : ∀ S A, V S A ≤ box c S A
  empty : V ∅ Finset.univ = 1
  lower : ∀ S i, i ∈ S → (∀ j ∈ S, ¬ T.Arrow c i j) →
    V (S.erase i) Finset.univ * width c Finset.univ i ≤ V S Finset.univ
  subadd : ∀ S A x, x ∈ A → V S A ≤ V S (A.erase x) +
    if c x ∈ S then V S (single c A x) else 0
  loss : ∀ (S : Finset C) (p : Equiv.Perm S) (e f : S → E),
    S.Nonempty →
    (∀ U, Stuck (T.Arrow c) U → S.card ≤ U.card) →
    (∀ i : S, p i ≠ i ∧ c (e i) = i ∧ c (f i) = i ∧ e i ≠ f i) →
    (∀ i j : S, (T.Sep (e j) (e i) (f i) ↔ p i = j) ∧ ¬T.Sep (f j) (e i) (f i)) →
    let A := Finset.univ.image e ∪ Finset.univ.image f
    V S A < box c S A

def Perfect (c : E → C) (V : Finset C → Finset E → ℝ) : Prop :=
  ∀ S, V S Finset.univ = box c S Finset.univ

namespace Laws
variable {T : Cuts E} {c : E → C} {V : Finset C → Finset E → ℝ}

omit [Fintype C] in
theorem trim (l : Laws T c V) (S : Finset C) (A B : Finset E)
    (sub : B ⊆ A) (eq : V S A = box c S A) : V S B = box c S B := by
  induction A using Finset.strongInductionOn
  · rename_i A ih
    by_cases same : B = A
    · exact same.symm ▸ eq
    have ss : B ⊂ A := ⟨sub,fun h => same (Finset.Subset.antisymm sub h)⟩
    obtain ⟨x,hx,hb⟩ := (Finset.ssubset_iff_of_subset sub).mp ss
    apply ih _ (Finset.erase_ssubset hx) (Finset.subset_erase.mpr ⟨sub,hb⟩)
    apply le_antisymm (l.upper _ _)
    have val := l.subadd S A x hx
    have prod := split_box c S A x hx
    by_cases h : c x ∈ S
    · rw [if_pos h] at val prod
      linarith [l.upper S (single c A x)]
    · rw [if_neg h] at val prod
      linarith

theorem perfect_iff (l : Laws T c V) : Perfect c V ↔ Peelable (T.Arrow c) := by
  classical
  constructor
  · intro full
    by_contra bad
    obtain ⟨S,hs,hm,p,e,f,he,hs'⟩ := T.pattern_of_stuck c bad
    exact (l.loss S p e f hs hm he hs').ne
      (l.trim S _ _ (Finset.subset_univ _) (full S))
  · intro clean S
    induction S using Finset.strongInductionOn
    · rename_i S ih
      apply le_antisymm (l.upper _ _)
      by_cases non : S.Nonempty
      · have sink : ∃ i ∈ S, ∀ j ∈ S, ¬T.Arrow c i j := by
          by_contra! all
          exact clean S ⟨non,all⟩
        obtain ⟨i,hi,h⟩ := sink
        have lower := l.lower S i hi h
        rw [ih _ (Finset.erase_ssubset hi)] at lower
        unfold box at *
        rw [Finset.prod_erase_mul _ _ hi] at lower
        exact lower
      · rw [Finset.not_nonempty_iff_eq_empty.mp non,l.empty]
        simp [box]

end Laws
#print axioms Laws.perfect_iff

/-- Count perfect orbits in a finite family X (for example, all balanced
path partitions of a given tree). An arbitrary naming c x of the colours
is allowed. Only invariance of the *perfect subset* is needed. -/
theorem count {G X : Type} [Group G] [MulAction G X] [Fintype G] [Fintype X]
    (T : Cuts E) (c : X → E → C) (V : X → Finset C → Finset E → ℝ)
    (laws : ∀ x, Laws T (c x) (V x))
    (M : SubMulAction G X) (hm : ∀ x, x ∈ M ↔ Perfect (c x) (V x)) :
    (∑ g : G, Nat.card { x : X // Peelable (T.Arrow (c x)) ∧ g • x = x }) =
      Nat.card (Quotient (MulAction.orbitRel G M)) * Fintype.card G := by
  classical
  let : Fintype M := Fintype.ofFinite _
  let : ∀ g : G, Fintype (MulAction.fixedBy M g) := fun _ => Fintype.ofFinite _
  let : Fintype (Quotient (MulAction.orbitRel G M)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group]
  apply Finset.sum_congr rfl
  intro g _
  rw [← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  have h (x : X) : x ∈ M ↔ Peelable (T.Arrow (c x)) :=
    (hm x).trans (laws x).perfect_iff
  exact {
    toFun := fun x => ⟨⟨x.val,(h x.val).mpr x.property.1⟩,
      MulAction.mem_fixedBy.mpr (Subtype.ext x.property.2)⟩
    invFun := fun y => ⟨y.val.val,(h _).mp y.val.property,
      congrArg Subtype.val (MulAction.mem_fixedBy.mp y.property)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

#print axioms count
end Extremal
