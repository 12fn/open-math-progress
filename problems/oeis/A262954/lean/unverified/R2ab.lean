import R2aa
open OMA.S_oeis_a262954
namespace A262954

namespace Repeat
open Finset Moment
noncomputable section

theorem multiple_sum {T : Finset ℕ} {R s : ℕ} (ht : T ⊆ Icc 1 R) (hs : 0 < s) :
    ∑ q ∈ T, ((if s ∣ q then (s:ℝ) else 0)/q) ≤ Mesh.har R := by
  have hq : {q ∈ T | s ∣ q} ⊆ (Icc 1 R).image (s*·) := by
    intro q h
    obtain ⟨h,hd⟩ := mem_filter.mp h
    obtain ⟨hp,hu⟩ := mem_Icc.mp (ht h)
    exact mem_image.mpr ⟨q/s,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hd) hs,
      (Nat.div_le_self ..).trans hu⟩,Nat.mul_div_cancel' hd⟩
  have he : (∑ q ∈ T, (if s ∣ q then (s:ℝ) else 0)/q) =
      ∑ q ∈ T with s ∣ q, (s:ℝ)/q := by
    rw [sum_filter]
    refine sum_congr rfl fun q _ => ?_
    split <;> simp
  rw [he]
  apply (sum_le_sum_of_subset_of_nonneg hq (fun _ _ _ => by positivity)).trans
  rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hs h),Mesh.har_eq]
  exact le_of_eq (sum_congr rfl fun i _ => by rw [Nat.cast_mul]; field_simp)

theorem square_sum {T : Finset ℕ} {R j : ℕ} (ht : T ⊆ Icc 1 R) (hj : 0 < j) :
    ∑ q ∈ T, (if j^2 ∣ q then 1/(q:ℝ) else 0) ≤ Mesh.har R/(j:ℝ)^2 := by
  rw [le_div_iff₀ (by positivity),sum_mul]
  apply le_of_eq_of_le _ (multiple_sum ht (pow_pos hj 2))
  apply sum_congr rfl
  intro q _
  split <;> simp; ring

theorem reciprocal_sum {L R : ℕ} (hl : 0 < L) :
    ∑ j ∈ Icc L R, 1/(j:ℝ)^2 ≤ 2/(L:ℝ) := by
  have h (j : ℕ) (hj : j ∈ Icc L R) : 1/(j:ℝ)^2 ≤ 2/j - 2/((j:ℝ)+1) := by
    have hp : (1:ℝ) ≤ j := by exact_mod_cast hl.trans_le (mem_Icc.mp hj).1
    have : 0 < (j:ℝ) := by linarith
    field_simp
    nlinarith
  by_cases he : R < L
  · rw [Icc_eq_empty_of_lt he,sum_empty]; positivity
  apply (sum_le_sum h).trans
  let f (i : ℕ) := 2/((L+i:ℕ):ℝ)
  rw [show Icc L R = Ico L (R+1) from (Ico_succ_right_eq_Icc L R).symm,sum_Ico_eq_sum_range]
  have hh (i : ℕ) : 2/((L+i:ℕ):ℝ)-2/(((L+i:ℕ):ℝ)+1) = f i - f (i+1) := by
    simp [f,add_assoc]
  simp_rw [hh]
  rw [sum_range_sub']
  simpa [f] using (sub_le_self (f 0) (by unfold f; positivity : 0 ≤ f (R+1-L)))

theorem heavy_square {K q : ℕ} (hq : 0 < q) (h : ¬q ≤ K^128*height q) :
    ∃ j ∈ Icc (K^64) q, j^2 ∣ q := by
  obtain ⟨a,j,hj,ha⟩ := Nat.sq_mul_squarefree q
  have hd : j^2 ∣ q := ⟨a,hj.symm⟩
  have ha' : a ∣ q := hj ▸ dvd_mul_left ..
  have hh := height_spec hq
  have hu := Nat.le_of_dvd hh.1 (ha.isRadical 4 _ (ha'.trans hh.2))
  have hl : K^64 ≤ j := by
    by_contra! hlt
    apply h
    rw [← hj] at *
    have he : j^2 ≤ K^128 := by
      simpa only [← pow_mul] using Nat.pow_le_pow_left hlt.le 2
    exact Nat.mul_le_mul he hu
  exact ⟨j,mem_Icc.mpr ⟨hl,(Nat.le_self_pow (by decide) _).trans (Nat.le_of_dvd hq hd)⟩,hd⟩


theorem bad_sum {K R : ℕ} {T : Finset ℕ} (hk : 0 < K) (ht : T ⊆ Icc 1 R)
    (hb : ∀ q ∈ T, ¬q ≤ K^128*height q) :
    ∑ q ∈ T, 1/(q:ℝ) ≤ Mesh.har R*(2/(K:ℝ)^64) := by
  have hh : 0 ≤ Mesh.har R := sum_nonneg fun _ _ => by positivity
  apply le_trans (b := ∑ q ∈ T, ∑ j ∈ Icc (K^64) R, if j^2 ∣ q then 1/(q:ℝ) else 0)
  · apply sum_le_sum
    intro q hq
    obtain ⟨hl,hu⟩ := mem_Icc.mp (ht hq)
    obtain ⟨j,hj,hd⟩ := heavy_square hl (hb q hq)
    have hj' := Icc_subset_Icc_right hu hj
    apply le_trans _ (single_le_sum
      (f:=fun j : ℕ => if j^2 ∣ q then 1/(q:ℝ) else 0)
      (fun _ _ => by split <;> positivity) hj')
    rw [if_pos hd]
  rw [sum_comm]
  have he := reciprocal_sum (R:=R) (pow_pos hk 64)
  rw [Nat.cast_pow] at he
  apply le_trans _ (mul_le_mul_of_nonneg_left he hh)
  rw [mul_sum]
  refine sum_le_sum fun j h => ?_
  rw [mul_one_div]
  exact square_sum ht ((pow_pos hk 64).trans_le (mem_Icc.mp h).1)

theorem budget_sum {K R n : ℕ} {T : Finset ℕ} (hk : 10 ≤ K) (hx : ample K)
    (hn : n < K^4860000000) (ht : T ⊆ Icc 1 R) (hb : ∀ q ∈ T, ¬q ≤ K^128*height q)
    (hr : Mesh.har R ≤ (K:ℝ)) :
    ∑ q ∈ T, (budget K n q:ℝ)/q ≤ 2*(K:ℝ)^3 := by
  have hp : 0 < K := by omega
  simp only [budget,Nat.cast_add,Nat.cast_sum,Nat.cast_pow,Nat.cast_ite,Nat.cast_zero,
    add_div,sum_div,sum_add_distrib]
  rw [sum_comm (s:=T) (t:=listS K n)]
  have he : (∑ q ∈ T, (K:ℝ)^60/q) ≤ (K:ℝ)^3 := by
    rw [show (∑ q ∈ T, (K:ℝ)^60/q) = (K:ℝ)^60 * ∑ q ∈ T, 1/(q:ℝ) by
      rw [mul_sum]; simp only [mul_one_div]]
    apply le_trans (mul_le_mul_of_nonneg_left (bad_sum hp ht hb) (by positivity))
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 2/(K:ℝ)^64)) (by positivity))
    have hh : 2 ≤ (K:ℝ) := by exact_mod_cast (show 2 ≤ K by omega)
    field_simp
    exact hh.trans (le_self_pow₀ (by linarith) (by decide))
  rw [two_mul]
  apply add_le_add he
  apply le_trans (b:= ∑ _s ∈ listS K n, (K:ℝ))
  · exact sum_le_sum fun _ h => (multiple_sum ht (list_pos h)).trans hr
  rw [sum_const,nsmul_eq_mul,pow_succ]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast list_size hk hx hn) (by positivity)


theorem repeat_bound {K R H n : ℕ} {T : Finset ℕ} (hk : 10 ≤ K) (hx : ample K)
    (hn : n < K^4860000000) (ht : T ⊆ Icc 1 R) (hb : ∀ q ∈ T, ¬q ≤ K^128*height q)
    (hr : Mesh.har R ≤ (K:ℝ)) (hR : R ≤ H) (hh : H=K^1000000000) :
    ∑ q ∈ T, |Moment.mass H q n| ≤ (H:ℝ)/K^4 := by
  have hp : 0 < K := by omega
  have hc (q) (h : q ∈ T) :
      (K:ℝ)^12 * |Moment.mass H q n| ≤ (budget K n q/q : ℝ) * (2*H*(K:ℝ)^3) := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (ht h)
    have h₃ := (h₂.trans hR).trans_eq hh
    have h₄ := hx q (h₃.trans (Nat.pow_le_pow_right hp (by decide)))
    apply (charged hp h₃ h₁ (h₂.trans hR) n).trans
    rw [div_mul_eq_mul_div]
    gcongr
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (K:ℝ)^12)
  rw [mul_sum]
  apply (sum_le_sum hc).trans
  rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_right (budget_sum hk hx hn ht hb hr) (by positivity)).trans
  have h₅ : (10:ℝ) ≤ K := by exact_mod_cast hk
  have h₆ : 0 < H := by rw [hh]; positivity
  field_simp
  nlinarith

end
end Repeat
end A262954
