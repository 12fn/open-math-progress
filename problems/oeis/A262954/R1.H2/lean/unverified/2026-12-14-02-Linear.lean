import Fiber
namespace A262954.LogBound
open Finset Mesh DivSum
open scoped Classical
noncomputable section
variable {m n p k D H Z : ℕ}

theorem linear_form {f : ℕ → ℕ} (hu : ∀ y<H, f y ≤ 2*H)
    (hi : ∀ y z, y<H → z<H → f y=f z → f y ≠ 0 → y=z) :
    ∑ y ∈ range H, tau (f y)^3 ≤ 2*(H:ℝ)*har (2*H)^8 := by
  let T := {y ∈ range H | f y ≠ 0}
  have he : (∑ y ∈ range H, tau (f y)^3) = ∑ y ∈ T, tau (f y)^3 := by
    symm
    apply sum_subset (filter_subset ..)
    intro y hy hn
    have h : f y=0 := by simpa [T,hy] using hn
    simp [h]
  have hf : Set.InjOn f T := by
    intro i hi' j hj e
    obtain ⟨hi',h⟩ := mem_filter.mp hi'
    exact hi _ _ (mem_range.mp hi') (mem_range.mp (mem_filter.mp hj).1) e h
  have hs : T.image f ⊆ Icc 0 (2*H) := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    exact mem_Icc.mpr ⟨Nat.zero_le _,hu _ (mem_range.mp (mem_filter.mp hy).1)⟩
  have h := tau_moment (2*H) (k:=3) (by decide)
  push_cast at h
  rw [he,← sum_image hf (f:=fun u => tau u^3)]
  exact (sum_le_sum_of_subset_of_nonneg hs fun i _ _ => pow_nonneg (tau_pos i) _).trans h

theorem line_sum (H : ℕ) :
    ∑ x ∈ range H, ∑ y ∈ range H, (tau (Nat.dist x y)^3 + tau (x+y)^3) ≤
      6*(H:ℝ)^2*har (2*H)^8 := by
  let A := 2*(H:ℝ)*har (2*H)^8
  have he (x : ℕ) (hx : x ∈ range H) :
      ∑ y ∈ range H, (tau (Nat.dist x y)^3 + tau (x+y)^3) ≤ A+A+A := by
    rw [sum_add_distrib]
    replace hx := mem_range.mp hx
    apply add_le_add _ (linear_form (f:=fun y => x+y) (by intros;omega)
      (by intros;omega))
    have h₁ := linear_form (H:=H) (f:=fun y => x-y) (by intros; omega)
      (by intros; omega)
    have h₂ := linear_form (H:=H) (f:=fun y => y-x) (by intros; omega)
      (by intros; omega)
    apply le_trans _ (add_le_add h₁ h₂)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro y _
    rcases le_total x y with h|h
    · simp [Nat.dist_eq_sub_of_le h,Nat.sub_eq_zero_of_le h]
    · simp [Nat.dist_eq_sub_of_le_right h,Nat.sub_eq_zero_of_le h]
  apply (sum_le_sum he).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  unfold A; apply le_of_eq; ring

theorem tau_triple (i j k : ℕ) :
    tau (8*i*j*k) ≤ 4*(tau i^3+tau j^3+tau k^3) := by
  have h8 : tau 8 = 4 := by
    unfold tau
    exact_mod_cast (show (Nat.divisors 8).card=4 by decide)
  have ht : tau (8*i*j*k) ≤ 4*tau i*tau j*tau k := by
    apply (tau_prod _ _).trans
    apply mul_le_mul_of_nonneg_right _ (tau_pos k)
    apply (tau_prod _ _).trans
    apply mul_le_mul_of_nonneg_right _ (tau_pos j)
    rw [← h8]
    exact tau_prod ..
  have h : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      4*a*b*c ≤ 4*(a^3+b^3+c^3) := by
    intro a b c ha hb hc
    let v := max a (max b c)
    have hv : 0 ≤ v := le_max_of_le_left ha
    have h₁ : a ≤ v := le_max_left ..
    have h₂ : b ≤ v := le_max_of_le_right (le_max_left ..)
    have h₃ : c ≤ v := le_max_of_le_right (le_max_right ..)
    apply le_trans (b:=4*v*v*v)
    · gcongr
    have h₄ : v=a ∨ v=b ∨ v=c := by unfold v; simp only [max_def];split_ifs <;> tauto
    rcases h₄ with h₄|h₄|h₄ <;> rw [h₄] <;>
      linarith only [pow_nonneg ha 3,pow_nonneg hb 3,pow_nonneg hc 3]
  exact ht.trans (h _ _ _ (tau_pos _) (tau_pos _) (tau_pos _))

theorem factor_diff (x y : ℕ) :
    ((8:ℤ)*y^4-8*x^4).natAbs=8*Nat.dist x y*(x+y)*(x^2+y^2) := by
  rcases le_total x y with h|h
  · rw [Nat.dist_eq_sub_of_le h]
    zify [h]
    rw [abs_of_nonneg (by apply sub_nonneg.mpr; gcongr : (0:ℤ) ≤ 8*y^4-8*x^4)]
    ring
  · rw [Nat.dist_eq_sub_of_le_right h]
    zify [h]
    rw [abs_sub_comm,abs_of_nonneg (by apply sub_nonneg.mpr; gcongr : (0:ℤ) ≤ 8*x^4-8*y^4)]
    ring

end
end A262954.LogBound
