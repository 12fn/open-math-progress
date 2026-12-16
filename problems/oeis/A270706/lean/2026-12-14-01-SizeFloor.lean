import NewSieve
namespace A270706.Selective
open Finset Real Filter A270706.Interval
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

lemma d_base {s : Finset ℕ} (h : ∀ p ∈ s, p.Prime ∧ 7 ≤ p) (n : ℕ) :
    (1/3:ℝ)^s.card ≤ density n s := by
  rw [density,←prod_const]
  apply prod_le_prod (fun _ _ => by norm_num)
  intro p hp
  obtain ⟨h1,h2⟩ := h p hp
  have hh : ((rootsAt n p).card:ℝ) ≤ 4 := by exact_mod_cast roots_bound h1 (by omega)
  have h7 : (7:ℝ) ≤ p := by exact_mod_cast h2
  rw [le_sub_comm,div_le_iff₀ (by positivity)]
  linarith

lemma d_log {B : ℕ} (hb : 7 ≤ B) (n : ℕ) :
    -10*(1+log B) ≤ log (density n (small B)) := by
  have hs : small B ⊆ Icc 1 B := by
    intro p hp
    obtain ⟨hle,_,h⟩ := small_spec.mp hp
    exact mem_Icc.mpr ⟨by omega,hle⟩
  have hh (p : ℕ) (hp : p ∈ small B) :
      0 < 1-((rootsAt n p).card:ℝ)/p := by
    simpa [density] using density_pos (s := {p})
      (by simpa [admissible] using small_admissible B p hp) n
  rw [density,Real.log_prod (fun p hp => (hh p hp).ne')]
  apply (mul_le_mul_of_nonpos_left (sum_recip hs) (by norm_num : (-10:ℝ) ≤ 0)).trans
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨_,hi,h5⟩ := small_spec.mp hp
  have h7 : (7:ℝ) ≤ p := by exact_mod_cast (show 7 ≤ p by have := hi.2;omega)
  have hp0 : (0:ℝ) < p := by positivity
  have hv : ((rootsAt n p).card:ℝ) ≤ 4 := by exact_mod_cast roots_bound hi.1 h5.le
  let t := 1-((rootsAt n p).card:ℝ)/p
  have h0 : 0 < t := hh _ hp
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr h0)
  rw [Real.log_inv] at hl
  have h1 : t⁻¹ ≤ 1+10/p := by
    rw [inv_le_iff_one_le_mul₀ h0]
    unfold t
    field_simp
    nlinarith
  change _ ≤ log t
  rw [mul_one_div,neg_div]
  linarith

lemma volume {H b : ℕ} (hL : 100 ≤ L H) (hb : 23 ≤ b)
    (hl : log b ≤ L H/25) (n : ℕ) : 1000 ≤ Grid.measure n H b := by
  have ht : 0 < H := by
    by_contra! h
    have : H = 0 := by omega
    norm_num [L,this] at hL
  have hm := density_pos (small_admissible b) n
  rw [Grid.measure, Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num)]
  apply (Real.log_le_log_iff (by norm_num) (by positivity)).mp
  rw [Real.log_mul (by positivity) hm.ne']
  have hi : log 1000 ≤ 10 := by
    rw [Real.log_le_iff_le_exp (by norm_num),show (10:ℝ)=↑(10:ℕ)*1 by norm_num,exp_nat_mul]
    exact (by norm_num : (1000:ℝ) ≤ 2^10).trans
      (pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le _)
  unfold L at *
  linarith [d_log (by omega : 7 ≤ b) n]

lemma small_23 : (small 23).card = 3 := by decide +kernel
lemma small_7 : small 7 = {7} := by decide +kernel

end
end A270706.Selective
