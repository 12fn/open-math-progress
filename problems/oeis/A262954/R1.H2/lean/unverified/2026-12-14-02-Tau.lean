import Exact
namespace A262954.LogBound
open Finset Mesh DivSum
open scoped Classical
noncomputable section
variable {m n p k D H Z : ℕ}

def tau (n : ℕ) : ℝ := n.divisors.card

@[simp] theorem tau_zero : tau 0 = 0 := by simp [tau]
theorem tau_pos (n : ℕ) : 0 ≤ tau n := by unfold tau; positivity

theorem tau_prod (m n : ℕ) : tau (m*n) ≤ tau m * tau n := by
  unfold tau
  rw [Nat.divisors_mul,← Nat.cast_mul]
  exact Nat.cast_le.mpr card_mul_le

def av (D k : ℕ) := ∑ n ∈ Icc 1 D, tau n^k/n

theorem av_growth (D k : ℕ) : av D (k+1) ≤ av D k ^ 2 := by
  let T := Icc 1 D
  let P := T ×ˢ T
  let g (x : ℕ × ℕ) := x.1*x.2
  let f (x : ℕ × ℕ) := tau x.1^k/x.1 * (tau x.2^k/x.2)
  have he : av D k ^ 2 = ∑ x ∈ P, f x := by
    rw [sq,av,sum_mul,sum_product]
    exact sum_congr rfl (fun i _ => by rw [mul_sum])
  rw [he]
  have hle : ∑ n ∈ T, ∑ x ∈ P with g x=n, f x ≤ ∑ x ∈ P, f x := by
    rw [sum_fiberwise_eq_sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun x _ _ => ?_
    unfold f tau; positivity
  apply le_trans _ hle
  apply sum_le_sum
  intro n hn
  obtain ⟨hp,hl⟩ := mem_Icc.mp hn
  let W := P.filter fun x => g x=n
  have hc : n.divisors.card ≤ W.card := by
    apply le_trans _ (card_image_le (s:=W) (f:=Prod.fst))
    apply card_le_card
    intro a ha
    obtain ⟨⟨b,hb⟩,_⟩ := Nat.mem_divisors.mp ha
    have hh : 0 < a ∧ 0 < b := by
      have h : a*b ≠ 0 := by omega
      exact ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul h),Nat.pos_of_ne_zero (right_ne_zero_of_mul h)⟩
    have h₁ : a ≤ n := Nat.le_of_dvd hp ⟨b,hb⟩
    have h₂ : b ≤ n := Nat.le_of_dvd hp ⟨a,by rwa [mul_comm]⟩
    exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨hh.1,h₁.trans hl⟩,mem_Icc.mpr ⟨hh.2,h₂.trans hl⟩⟩,hb.symm⟩,rfl⟩
  calc
    tau n^(k+1)/n = tau n * (tau n^k/n) := by rw [pow_succ',mul_div_assoc]
    _ ≤ (W.card:ℝ) * (tau n^k/n) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
      (by unfold tau; positivity)
    _ = ∑ _x ∈ W, tau n^k/n := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      refine sum_le_sum fun x hx => ?_
      have h : x.1*x.2=n := (mem_filter.mp hx).2
      unfold f
      rw [← h,div_mul_div_comm,Nat.cast_mul,← mul_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (tau_pos _) (tau_prod ..) _) (by positivity)

theorem av_le (D k : ℕ) : av D k ≤ har D ^ (2^k) := by
  induction k with
  | zero => simp [av,har_eq]
  | succ k ih =>
    rw [pow_succ, pow_mul]
    exact (av_growth D k).trans (pow_le_pow_left₀
      (sum_nonneg fun i _ => by unfold tau; positivity) ih 2)

theorem tau_moment (D : ℕ) (hk : 0<k) :
    ∑ n ∈ Icc 0 D, tau n^k ≤ D * har D ^ (2^k) := by
  have he : Icc 0 D = insert 0 (Icc 1 D) := by ext; simp; omega
  rw [he,sum_insert (by simp),tau_zero,zero_pow hk.ne',zero_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left (av_le D k) (Nat.cast_nonneg D))
  rw [av,mul_sum]
  apply sum_le_sum
  intro n hn
  obtain ⟨hp,hl⟩ := mem_Icc.mp hn
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (by unfold tau; positivity)

end
end A262954.LogBound
