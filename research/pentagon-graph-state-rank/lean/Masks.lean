import Rows
/-! Finite support patterns. True means a nonzero amplitude. -/
noncomputable section
namespace Pentagon
open Finset
abbrev Mask := Bool × Bool

def valid (p : Mask) := p.1 || p.2
def hit (p : Mask) (a : Bit) := if a then p.2 else p.1
def fixed (p : Mask) : ℕ := if p.1 && p.2 then 0 else 1

def weight (p q r : Mask) : ℕ := fixed p + 2 * fixed q + fixed r

def ev (p q r : Mask) (j : Pair) : Bool :=
  hit p j.1 && hit q (j.1 != j.2) && hit r j.2

def od (p q r : Mask) (j : Pair) : Bool :=
  hit p (!j.1) && hit q (!(j.1 != j.2)) && hit r (!j.2)

def odds (p q r : Mask) : Finset Pair := univ.filter (fun j => od p q r j)

theorem masks : ∀ p q r : Mask, valid p → valid q → valid r →
    ((odds p q r).card = 0 →
      weight p q r = 4 ∧ ∀ j k, ev p q r j → ev p q r k → j = k) ∧
    ((odds p q r).card ≤ 1 → 2 ≤ weight p q r) ∧
    ((odds p q r).card ≤ 2 → 1 ≤ weight p q r) := by
  decide +kernel

open scoped Classical in
def mark (u : Bit → ℂ) : Mask := (decide (u false ≠ 0), decide (u true ≠ 0))

@[simp] theorem hit_mark (u : Bit → ℂ) (b : Bit) : hit (mark u) b ↔ u b ≠ 0 := by
  cases b <;> simp [hit, mark]

theorem mark_ok {u : Bit → ℂ} (hu : u ≠ 0) : valid (mark u) := by
  simp [valid, mark]
  by_contra! h
  apply hu
  funext b
  cases b
  · exact h.1
  · exact h.2

theorem H_ne (u : Ket) : H u ≠ 0 := by
  intro h
  have e := congrFun h false
  have f := congrFun h true
  simp [H, sign] at e f
  apply u.property
  funext b
  cases b
  · simp only [Pi.zero_apply]; linear_combination e / 2 + f / 2
  · simp only [Pi.zero_apply]; linear_combination e / 2 - f / 2

theorem budget (u : Ket) : fixed (mark u.val) + fixed (mark (H u)) ≤ 1 := by
  have h := mark_ok u.property
  simp [valid, mark] at h
  by_cases a : u.val false = 0
  · have b := h.resolve_left (not_not.mpr a)
    simp [fixed, mark, H, sign, a, b]
  by_cases b : u.val true = 0
  · simp [fixed, mark, H, sign, a, b]
  have h0 : fixed (mark u.val) = 0 := by simp [fixed, mark, a, b]
  rw [h0, zero_add]
  unfold fixed
  split <;> decide

def score (t : Term) := weight (mark t.A.val) (mark (H t.B)) (mark t.C.val)
def active (t : Term) := odds (mark t.A.val) (mark (H t.B)) (mark t.C.val)

theorem active_iff (F : Col → Term) (i : Col) (j : Pair) :
    j ∈ active (F i) ↔ oddR F j i ≠ 0 := by
  simp [active, odds, od, oddR, row, mul_eq_zero, not_or]

theorem local_bounds (F : Col → Term) (i : Col) :
    ((active (F i)).card = 0 → score (F i) = 4 ∧
        ∀ j k, evenR F j i ≠ 0 → evenR F k i ≠ 0 → j = k) ∧
    ((active (F i)).card ≤ 1 → 2 ≤ score (F i)) ∧
    ((active (F i)).card ≤ 2 → 1 ≤ score (F i)) := by
  have h := masks _ _ _ (mark_ok (F i).A.property) (mark_ok (H_ne (F i).B))
    (mark_ok (F i).C.property)
  simpa only [ev, Bool.and_eq_true, hit_mark, evenR, row, ne_eq, mul_eq_zero, not_or,
    score, active] using h

end Pentagon
