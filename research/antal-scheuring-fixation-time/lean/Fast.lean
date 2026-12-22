import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset
namespace Fast
noncomputable section

def tri (m : ℕ) := ((range (m+1)) ×ˢ (range (m+1))).filter fun p => p.1 < p.2

@[simp] lemma mem_tri {m a i : ℕ} : (a,i) ∈ tri m ↔ a < i ∧ i ≤ m := by
  simp [tri]; omega

def matchTo (m k : ℕ) (p : ℕ × ℕ) :=
  let (a,i) := p
  if m < a+k then
    (m-i,a)
  else if m < i+k ∧ a+i < m then (a,m-i)
  else (a,i)

def back (m k : ℕ) (p : ℕ × ℕ) :=
  let (b,j) := p
  if j < k then
    if m < j+k then (j,m-b) else (b,m-j)
  else if m < j+k ∧ b+j < m then (j,m-b)
  else (b,j)

lemma matching {m k a i : ℕ} (h : a < i) (hi : i ≤ m) (hk : k ≤ i) :
    let (b,j) := matchTo m k (a,i)
    b < j ∧ b+k ≤ m ∧ b ≤ a ∧ a ≤ j ∧ j ≤ i ∧
      back m k (b,j) = (a,i) := by
  simp only [matchTo, back]
  split_ifs <;> simp only [Prod.mk.injEq, and_true, true_and] at * <;> omega

lemma layer (m k : ℕ) (X Y : ℕ × ℕ → ℝ)
    (hp : ∀ a i b j, a < i → i ≤ m → b < j → b ≤ a → a ≤ j → j ≤ i →
      -X (a,i) ≤ Y (b,j)) :
    (∑ p ∈ tri m with k ≤ p.2, -X p) ≤ ∑ p ∈ tri m with p.1+k ≤ m, Y p := by
  calc
    _ ≤ ∑ p ∈ tri m with k ≤ p.2, Y (matchTo m k p) := by
      apply sum_le_sum
      rintro ⟨a,i⟩ h
      simp only [mem_filter, mem_tri] at h
      have e := matching h.1.1 h.1.2 h.2
      generalize matchTo m k (a,i) = z at *
      rcases z with ⟨b,j⟩
      exact hp a i b j h.1.1 h.1.2 e.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1
    _ = _ := by
      apply sum_nbij' (matchTo m k) (back m k)
      · rintro ⟨a,i⟩ h
        simp only [mem_filter, mem_tri] at h
        have e := matching h.1.1 h.1.2 h.2
        generalize matchTo m k (a,i) = z at *
        rcases z with ⟨b,j⟩
        simp only [mem_filter, mem_tri]
        exact ⟨⟨e.1, e.2.2.2.2.1.trans h.1.2⟩,e.2.1⟩
      · rintro ⟨b,j⟩ h
        simp only [mem_filter, mem_tri] at h
        simp only [back, mem_filter]
        split_ifs <;> simp only [mem_tri] <;> omega
      · rintro ⟨a,i⟩ h
        simp only [mem_filter, mem_tri] at h
        have e := matching h.1.1 h.1.2 h.2
        generalize matchTo m k (a,i) = z at *
        rcases z with ⟨b,j⟩
        exact e.2.2.2.2.2
      · rintro ⟨b,j⟩ h
        simp only [mem_filter, mem_tri] at h
        simp only [matchTo, back]
        split_ifs <;> simp only [Prod.mk.injEq, and_true, true_and] at * <;> omega
      · intros; rfl
