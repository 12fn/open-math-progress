import PrimeLight
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}

open ArithmeticFunction

theorem rev_log (M : ℕ) :
    ∑ d ∈ M.divisors, Real.log d / d ≤
      (∑ q ∈ M.divisors, Λ q / q) * rev M := by
  let S := M.divisors
  let P := (S ×ˢ S).filter (fun v => v.1 ∣ v.2)
  have he : ∑ d ∈ M.divisors, Real.log d / d =
      ∑ v ∈ P, Λ v.1 / v.2 := by
    rw [sum_filter,sum_product,sum_comm]
    refine sum_congr rfl fun d hd => ?_
    have hv : {q ∈ S | q∣d} = d.divisors := by
      have hd' := Nat.mem_divisors.mp hd
      have hp := Nat.pos_of_dvd_of_pos hd'.1 (Nat.pos_of_ne_zero hd'.2)
      ext q
      simp only [S,mem_filter,Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,hp.ne'⟩,fun h => ⟨⟨dvd_trans h.1 hd'.1,hd'.2⟩,h.1⟩⟩
    simp only [← sum_filter,hv,← sum_div,vonMangoldt_sum]
  rw [he,rev,sum_mul_sum,← sum_product']
  apply MainWeight.majorize (fun w => (w.1,w.1*w.2))
  · intro w hw; exact mul_nonneg (div_nonneg vonMangoldt_nonneg (by positivity)) (by positivity)
  rintro ⟨q,d⟩ h
  obtain ⟨h,⟨j,hj⟩⟩ := mem_filter.mp h
  obtain ⟨hq,hd⟩ := mem_product.mp h
  change d=q*j at hj
  subst d
  have hj : j ∈ M.divisors := by
    obtain ⟨hv,hp⟩ := Nat.mem_divisors.mp hd
    exact Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left ..) hv,hp⟩
  refine ⟨(q,j),mem_product.mpr ⟨hq,hj⟩,rfl,?_⟩
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

theorem divisors_log (hm : 0<M) (hb : 0<b) (hl : Real.log M ≤ b) :
    ∑ q ∈ M.divisors, Λ q / q ≤ Real.log b + 8 := by
  have hh : ∑ q ∈ M.divisors, Λ q / q ≤
      ∑ q ∈ M.divisors, ((if q≤b then Λ q / q else 0) + Λ q / b) := by
    refine sum_le_sum fun q _ => ?_
    split
    · exact le_add_of_nonneg_right (div_nonneg vonMangoldt_nonneg (by positivity))
    rename_i h
    rw [zero_add]
    exact div_le_div_of_nonneg_left vonMangoldt_nonneg (by positivity) (by exact_mod_cast le_of_not_ge h)
  rw [sum_add_distrib,← sum_filter,← sum_div,vonMangoldt_sum] at hh
  have hs : {q ∈ M.divisors | q≤b} ⊆ Icc 1 b := by
    intro q h
    obtain ⟨hq,ht⟩ := mem_filter.mp h
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hq).1 hm,ht⟩
  apply hh.trans
  have h := (sum_le_sum_of_subset_of_nonneg hs (f:=fun q => Λ q/q)
    (fun _ _ _ => div_nonneg vonMangoldt_nonneg (by positivity))).trans (SplitSieve.mertens_le hb)
  linarith only [h,(div_le_one (by positivity : (0:ℝ)<b)).mpr hl]

theorem rev_core (hm : 0<M) (hb : 0<b) (hl : Real.log M ≤ b)
    (hk : 2*(Real.log b+8) ≤ Real.log (2^k)) : rev M ≤ 2*((k:ℝ)+1) := by
  let c := Real.log b+8
  have hc : 0<c := by
    have := Real.log_nonneg (show 1≤(b:ℝ) by exact_mod_cast hb)
    unfold c;linarith
  have h₁ : (2*c)*rev M ≤
      2*c*(∑ d ∈ M.divisors, if d≤2^k then (1:ℝ)/d else 0) +
      ∑ d ∈ M.divisors, Real.log d/d := by
    rw [rev,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun d hd => ?_
    have hp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hm
    split
    · exact le_add_of_nonneg_right (div_nonneg (Real.log_nonneg (by exact_mod_cast hp)) (by positivity))
    rename_i h
    rw [mul_zero,zero_add,← mul_div_assoc,mul_one]
    apply div_le_div_of_nonneg_right (hk.trans _) (by positivity)
    apply Real.log_le_log (by positivity)
    exact_mod_cast le_of_not_ge h
  have h₂ : ∑ d ∈ M.divisors, (if d≤2^k then (1:ℝ)/d else 0) ≤ k+1 := by
    apply le_trans _ (har_pow k)
    rw [← sum_filter,har_eq]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro d hd
    obtain ⟨hd,hl⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hm,hl⟩
  have h₃ : ∑ d ∈ M.divisors, Real.log d/d ≤ c*rev M :=
    (rev_log M).trans (mul_le_mul_of_nonneg_right (divisors_log hm hb hl) (rev_nn _))
  apply le_of_mul_le_mul_left _ hc
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hc.le,h₃]

theorem rev_bound (n : ℕ) : rev (8*n+1) ≤ 4*(Nat.log 2 (Spectrum.bits n):ℝ)+54 := by
  let b := Spectrum.bits n
  let k := 2*Nat.log 2 b+26
  have hb : 0<b := Nat.succ_pos _
  have hh := Real.log_le_log (by positivity : (0:ℝ)<b)
    (show (b:ℝ)≤2^(Nat.log 2 b+1) by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) b).le)
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at hh
  have hk : 2*(Real.log b+8) ≤ Real.log (2^k) := by
    rw [Real.log_pow]
    unfold k
    push_cast
    linarith only [hh,Real.log_two_gt_d9]
  apply (rev_core (by omega) hb (Moments.scale_bits n) hk).trans
  unfold k b
  push_cast
  linarith

end
end A262954.Window
