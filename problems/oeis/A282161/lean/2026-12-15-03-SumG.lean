import Quartic
namespace A282161.Box
open Finset

lemma one_interval {F : ℕ → ℕ} {C d a b : ℕ} (ha : 0<a) (hb : b ≤ 1024*a)
    (hF : ∀ g ∈ Ico a b, F g*g*d ≤ C) :
    (∑ g ∈ Ico a b, F g)*d ≤ 1024*C := by
  apply Nat.le_of_mul_le_mul_right _ ha
  rw [sum_mul,sum_mul]
  calc
    _ ≤ (Ico a b).card • C := by
      apply sum_le_card_nsmul
      intro g hg
      have := (mem_Ico.mp hg).1
      rw [mul_right_comm]
      exact (Nat.mul_le_mul_right d (Nat.mul_le_mul_left _ this)).trans (hF _ hg)
    _ ≤ _ := by
      rw [smul_eq_mul,Nat.card_Ico,show 1024*C*a=1024*a*C by ring]
      exact Nat.mul_le_mul_right C (by omega)

lemma large_divisors (F : ℕ → ℕ) (C M : ℕ)
    (hF : ∀ g < M, ∀ d : ℕ, 0<d → 6*d^10 ≤ g → F g*g*d ≤ C)
    (d : ℕ) (hd : 0<d) : (∑ g ∈ Ico (6*d^10) M, F g)*d ≤ 2048*C := by
  by_cases h : M ≤ 6*d^10
  · simp [Ico_eq_empty_of_le h]
  have he : 6*(2*d)^10 = 1024*(6*d^10) := by ring
  have hd' : 0 < 6*d^10 := by positivity
  let b := min M (6*(2*d)^10)
  have hb : 6*d^10 ≤ b := by unfold b; omega
  have hb' : b ≤ M := min_le_left _ _
  have h₁ : (∑ g ∈ Ico (6*d^10) b, F g)*d ≤ 1024*C := by
    apply one_interval hd' (by unfold b;omega)
    intro g hg
    obtain ⟨hg,hg'⟩ := mem_Ico.mp hg
    exact hF g (hg'.trans_le hb') d hd hg
  rw [← sum_Ico_consecutive F hb hb',add_mul]
  by_cases h₂ : M ≤ 6*(2*d)^10
  · rw [Ico_eq_empty_of_le (by unfold b;omega : M ≤ b),sum_empty]
    omega
  have h₃ := large_divisors F C M hF (2*d) (by omega)
  rw [show b=6*(2*d)^10 from min_eq_right (by omega)] at h₁ ⊢
  rw [mul_left_comm] at h₃
  omega
termination_by M - 6*d^10
decreasing_by omega

lemma total_divisors (F : ℕ → ℕ) (C M : ℕ)
    (hF : ∀ g < M, 0<g → ∀ d : ℕ, 0<d → (6*d^10 ≤ g ∨ d=1) → F g*g*d ≤ C) :
    (∑ g ∈ Ico 1 M, F g) ≤ 2053*C := by
  have h₁ : (∑ g ∈ Ico 1 (min M 6), F g) ≤ 5*C := by
    refine (sum_le_card_nsmul _ _ C ?_).trans ?_
    · intro g hg
      obtain ⟨hg,hg'⟩ := mem_Ico.mp hg
      have := hF g (by omega) hg 1 (by decide) (.inr rfl)
      nlinarith
    · rw [smul_eq_mul,Nat.card_Ico]
      exact Nat.mul_le_mul_right C (by omega)
  by_cases h : M ≤ 6
  · rw [min_eq_left h] at h₁
    omega
  rw [min_eq_right (by omega)] at h₁
  have h₂ := large_divisors F C M (fun g h d hd hg => hF g h
    (lt_of_lt_of_le (by positivity) hg) d hd (.inl hg)) 1 (by decide)
  norm_num at h₂
  rw [← sum_Ico_consecutive F (by decide : 1 ≤ 6) (by omega : 6≤M)]
  omega
end A282161.Box
