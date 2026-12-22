import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card

/-! Reverse comb on groups in §3.2. The label type is a single agreeing
transversal. At a path, group 0 is its own group and larger indices
are side children attached farther down. The peeling rank is p. -/
namespace Hosts
open Finset
variable {α : Type}

structure PathView (A : Finset α) (p c : α → ℕ) : Prop where
  own : ∀ x ∈ A, ∀ y ∈ A, c x = 0 → c y = 0 → x = y
  rev : ∀ x ∈ A, ∀ y ∈ A, c x < c y → p y < p x
  /- Two labels in the same child against any other child pair
     below the separating fork. -/
  same : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
    x ≠ y → 0 < c x → c x = c y → c x ≠ c z → p z < p x
  /- At three distinct child attachments the highest peels first. -/
  sep : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
    0 < c x → c x < c y → c y < c z → p x < p z

/-- Recursive record of the path information for a transversal. Only
positive nonempty child classes require another path. -/
inductive Trace (p : α → ℕ) : ℕ → Finset α → Prop where
  | stop {A : Finset α} : A.card ≤ 1 → Trace p 0 A
  | step {t A} (c : α → ℕ) : PathView A p c →
      (∀ x ∈ A, 0 < c x → Trace p t (A.filter (fun y => c y = c x))) →
      Trace p (t+1) A

/-- Among the positive child indices, retain all labels at the first
occupied one. There can be at most one label at later children. -/
lemma later {A : Finset α} {p c : α → ℕ} (v : PathView A p c)
    (x : α) (hx : x ∈ A) (pos : 0 < c x) :
    (A.filter (fun y => c x < c y)).card ≤ 1 := by
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨hya,ly⟩ := mem_filter.mp hy
  obtain ⟨hza,lz⟩ := mem_filter.mp hz
  by_contra yz
  rcases lt_trichotomy (c y) (c z) with h|h|h
  · exact (v.sep x hx y hya z hza pos ly h).not_ge (v.rev x hx z hza lz).le
  · exact (v.same y hya z hza x hx yz (pos.trans ly) h ly.ne').not_ge
      (v.rev x hx y hya ly).le
  · exact (v.sep x hx z hza y hya pos lz h).not_ge (v.rev x hx y hya ly).le

theorem reverseBound {p : α → ℕ} {t : ℕ} {A : Finset α} (tr : Trace p t A) :
    A.card ≤ 2*t+1 := by
  classical
  induction tr with
  | stop h => simpa using h
  | @step t A c v _ ih =>
    have own : (A.filter (fun x => c x = 0)).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      exact v.own x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
        (mem_filter.mp hx).2 (mem_filter.mp hy).2
    have count := card_filter_add_card_filter_not (s := A) (fun x => c x = 0)
    let S := A.filter (fun x => ¬ c x = 0)
    suffices S.card ≤ 2*t + 2 by unfold S at *; omega
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨x,hx,least⟩ := exists_min_image S c h
    obtain ⟨ha,hp⟩ := mem_filter.mp hx
    have pos := Nat.pos_of_ne_zero hp
    have sub : S ⊆ (A.filter (fun y => c y = c x)) ∪
        (A.filter (fun y => c x < c y)) := by
      intro y hy
      have ay := (mem_filter.mp hy).1
      rcases (least y hy).eq_or_lt with eq|lt
      · exact mem_union_left _ (mem_filter.mpr ⟨ay,eq.symm⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨ay,lt⟩)
    have combined := Nat.add_le_add (ih x ha pos) (later v x ha pos)
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      combined)

#print axioms Hosts.reverseBound
end Hosts
