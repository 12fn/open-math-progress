import BandPrice
namespace A270706.Interval
open Finset Real Filter
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

def L (H : ℕ) := 2+2*log H/3
def bound (H : ℕ) := ⌊exp (L H/280)⌋₊
def z (H : ℕ) := max 7 (bound H+1)
def mid (H : ℕ) := (small ⌊exp (L H)⌋₊) \ small (bound H)

lemma mid_spec {H p : ℕ} :
    p ∈ mid H ↔ Inert p ∧ bound H < p ∧ 5 < p ∧ (p:ℝ) ≤ exp (L H) := by
  rw [mid,Finset.mem_sdiff,small_spec,small_spec,Nat.le_floor_iff (Real.exp_pos _).le]
  grind

lemma mid_pos {H p : ℕ} (hp : p ∈ mid H) : 0 ≤ price (L H) p := by
  obtain ⟨_,_,h5,h⟩ := mid_spec.mp hp
  have h0 : 0 < p := by omega
  have h1 := (Real.log_le_iff_le_exp (by positivity : (0:ℝ) < p)).mpr h
  rw [price,sub_nonneg,div_le_one]
  · exact h1
  · exact (Real.log_pos (by exact_mod_cast (show 1 < p by omega) : (1:ℝ)<p)).trans_le h1

lemma L_min {H : ℕ} (ht : 100000 ≤ H) : 9 ≤ L H := by
  have h1 : exp (11:ℝ) ≤ H := by
    rw [show (11:ℝ) = ↑(11:ℕ)*1 by norm_num,Real.exp_nat_mul]
    apply (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 11).trans
    exact (by norm_num : (2.7182818286:ℝ)^11 ≤ 100000).trans (by exact_mod_cast ht)
  have h2 := (Real.le_log_iff_exp_le (by positivity : (0:ℝ)<H)).mpr h1
  unfold L
  linarith

lemma z_spec {H : ℕ} (ht : 100000 ≤ H) :
    7 ≤ z H ∧ L H/280 ≤ log (z H) ∧ log (z H) ≤ L H/2 := by
  have h0 := L_min ht
  have h1 : 7 ≤ z H := le_max_left ..
  have hv : (0:ℝ) < z H := by positivity
  refine ⟨h1,(Real.le_log_iff_exp_le hv).mpr ?_,(Real.log_le_iff_le_exp hv).mpr ?_⟩
  · exact (Nat.lt_floor_add_one _).le.trans (by
      exact_mod_cast (show bound H+1 ≤ z H from le_max_right ..))
  · have h2 : (7:ℝ) ≤ exp (L H/2) := by
      apply le_trans _ (Real.exp_le_exp.mpr (by linarith : (3:ℝ) ≤ L H/2))
      rw [show (3:ℝ)=↑(3:ℕ)*1 by norm_num,exp_nat_mul]
      exact le_trans (by norm_num : (7:ℝ) ≤ 2^3)
        (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _)
    unfold z
    rw [Nat.cast_max,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    refine max_le h2 ?_
    have h3 : (bound H:ℝ) ≤ exp (L H/280) := Nat.floor_le (by positivity)
    have h4 : 1 ≤ exp (L H/280) := Real.one_le_exp (by linarith)
    apply le_trans _ (Real.exp_le_exp.mpr (by linarith : L H/280+1 ≤ L H/2))
    rw [exp_add]
    nlinarith [Real.exp_one_gt_two]

lemma mid_bound {H : ℕ} (ht : 100000 ≤ H) :
    2 * ∑ p ∈ mid H, price (L H) p/p ≤ if L H < 40 then 9/2 else 119/20 := by
  obtain ⟨h1,h2,h3⟩ := z_spec ht
  apply annulus (L_min ht) h1 h2 h3
  intro p hp
  obtain ⟨h,b,h5,_⟩ := mid_spec.mp hp
  exact ⟨h,max_le (by have := h.2;omega) b⟩


lemma B_log {H : ℕ} (hb : 7 ≤ bound H) :
    log (bound H) ≤ L H/280 ∧ 420 ≤ L H := by
  have h1 : (bound H:ℝ) ≤ exp (L H/280) := Nat.floor_le (by positivity)
  have h2 := (Real.log_le_iff_le_exp (by positivity : (0:ℝ) < bound H)).mpr h1
  have h3 : (3:ℝ)/2 ≤ log (bound H) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have hh := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 3
    have h : exp (3/2)^2 ≤ (bound H:ℝ)^2 := by
      rw [←Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*(3/2)=↑(3:ℕ)*1 by norm_num,Real.exp_nat_mul]
      exact hh.trans (le_trans (by norm_num : (3:ℝ)^3 ≤ 7^2)
        (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hb) _))
    nlinarith [Real.exp_pos (3/2)]
  exact ⟨h2,by linarith⟩

def allowance (H : ℕ) : ℝ := if L H < 40 then 1/4 else 1/600

lemma allowance_low (H : ℕ) : 1/600 ≤ allowance H := by unfold allowance;split <;> norm_num

lemma allowance_pos (H : ℕ) : 0 < allowance H := by linarith [allowance_low H]

lemma free_room {H p : ℕ} (ht : 100000 ≤ H) (hp : (p:ℝ) ≤ exp (L H)) :
    p ≤ H ∧ (p:ℝ) ≤ allowance H*H := by
  have h0 := L_min ht
  have h1 := Real.exp_log (by positivity : 0 < (H:ℝ))
  have e : exp (2*log H/3+2) * exp (L H/2-3) = (H:ℝ) := by
    rw [←Real.exp_add,show 2*log H/3+2+(L H/2-3)=log H by unfold L;ring,h1]
  rw [add_comm] at e
  have h4 : (4:ℝ) ≤ exp (L H/2-3) := by
    apply le_trans _ (Real.exp_le_exp.mpr (by linarith : (1:ℝ)+1/2 ≤ L H/2-3))
    rw [Real.exp_add]
    nlinarith [Real.exp_one_gt_d9,Real.add_one_le_exp (1/2)]
  change exp (L H) * exp (L H/2-3) = (H:ℝ) at e
  have hh : (p:ℝ)*4 ≤ H := (mul_le_mul hp h4 (by norm_num) (exp_pos _).le).trans_eq e
  refine ⟨by exact_mod_cast (show (p:ℝ) ≤ H by linarith [Nat.cast_nonneg (α := ℝ) p]),?_⟩
  rw [allowance]
  split
  · linarith
  · have he : (600:ℝ) ≤ exp (L H/2-3) := by
      apply le_trans _ (Real.exp_le_exp.mpr (by linarith : (↑(10:ℕ):ℝ)*1 ≤ L H/2-3))
      rw [exp_nat_mul]
      exact le_trans (by norm_num : (600:ℝ) ≤ 2^10)
        (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 10)
    linarith [(mul_le_mul hp he (by norm_num) (exp_pos _).le).trans_eq e]

lemma sieve_room {H p : ℕ} (ht : 100000 ≤ H) (hb : 7 ≤ bound H)
    (hp : (p:ℝ) ≤ exp (L H)) : p * bound H ^ 138 ≤ H := by
  obtain ⟨h1,h2⟩ := B_log hb
  have h3 : exp (L H)*(bound H:ℝ)^138 ≤ H := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_pow]
    norm_num
    unfold L at *
    linarith
  exact_mod_cast (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (bound H:ℝ)^138)).trans h3

lemma top_L {H n b : ℕ} (ht : 100000 ≤ H) (h : Grid.block n H b) :
    log (↑(8*n+1:ℕ):ℝ) ≤ 6*L H := by
  have hh : 8*n+1 ≤ 80016*H^4 := by
    apply (Grid.block_top h).trans
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : H+1 ≤ 2*H) 4)).trans
    rw [mul_pow,←mul_assoc];norm_num
  apply (Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ) |>.mpr hh)).trans
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  have he : log 80016 ≤ 12 := by
    rw [Real.log_le_iff_le_exp (by norm_num),show (12:ℝ) = ↑(12:ℕ)*1 by norm_num,exp_nat_mul]
    exact le_trans (by norm_num : (80016:ℝ) ≤ 2.7^12)
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
  norm_num
  unfold L
  linarith

end
end A270706.Interval
