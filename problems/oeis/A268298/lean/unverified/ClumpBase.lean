import TuneCard
open Finset OMA.S_oeis_a268298
namespace A268298


noncomputable def radius (R : ℕ) (L : ℝ) := 14*L*(R:ℝ)^13

def clumpEnd (R : ℕ) (L : ℝ) (g h z r s n : ℕ) : Prop :=
  r^2 ≤ R^15 ∧ ∃ t u : ℕ, 3*n=g*h*(r*t)*(s*u) ∧
    z*r ≠ g*u ∧ |(z:ℝ)*r-g*u| * s ≤ radius R L ∧
    |(g:ℝ)*r*t-g*s*u| ≤ (R:ℝ)^11

def clump (R : ℕ) (L : ℝ) (g h n : ℕ) : Prop :=
  ∃ z ∈ (g*h).divisors, ∃ r ∈ Icc 1 (R^15), ∃ s ∈ Icc 1 (R^15), clumpEnd R L g h z r s n

lemma divisor_window {g h : ℕ} (hh : h ≤ 36*g) :
    ((g*h).divisors.card:ℝ) ≤ 12*g := by
  let S := Icc 1 (6*g)
  have hs : (g*h).divisors ⊆ S ∪ S.image (fun i => g*h/i) := by
    intro i hi
    have hi' := Nat.pos_of_mem_divisors hi
    by_cases h : i ≤ 6*g
    · exact mem_union_left _ (mem_Icc.mpr ⟨hi',h⟩)
    obtain ⟨⟨j,hj⟩,hne⟩ := Nat.mem_divisors.mp hi
    have hj0 : 1 ≤ j := by
      by_contra! h
      rw [show j=0 by omega,mul_zero] at hj
      exact hne hj
    have hj' : j ≤ 6*g := by
      by_contra! h'
      nlinarith
    exact mem_union_right _ (mem_image.mpr ⟨j,mem_Icc.mpr ⟨hj0,hj'⟩,by rw [hj,Nat.mul_div_cancel _ hj0]⟩)
  have hc := (card_le_card hs).trans (card_union_le _ _)
  have hu : (S.image (fun i => g*h/i)).card ≤ S.card := card_image_le
  have ht : S.card=6*g := by simp [S]
  exact_mod_cast (by omega : (g*h).divisors.card ≤ 12*g)

lemma clump_scale {R g r : ℕ} (hr : 0 < R) (hg : g ≤ R^2) (hs : r^2 ≤ R^15) :
    g*r ≤ R^11 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [mul_pow]
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left hg 2) hs).trans
    (by rw [← pow_mul,← pow_add,← pow_mul];exact Nat.pow_le_pow_right hr (by decide))

