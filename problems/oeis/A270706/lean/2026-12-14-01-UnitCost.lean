import MainTerm
namespace A270706.Refine
open Finset Real Filter A270706.Interval A270706.Selective
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

def mult (l : ℝ) := if l < 14 then (1.4:ℝ) else if l < 20 then 1.03 else 1.002
lemma mult_low (l : ℝ) : 1.002 ≤ mult l := by unfold mult;split_ifs <;> norm_num
lemma mult_pos (l : ℝ) : 0 < mult l := by linarith [mult_low l]

lemma unit_cost {l N : ℝ} (hl : 8 ≤ l) (h : l/2-3 ≤ log N) (hN : 0 < N) :
    1 ≤ N ∧ 1 ≤ N*(mult l - 1) := by
  have h1 := (Real.le_log_iff_exp_le hN).mp h
  have h2 (k : ℕ) (hk : (k:ℝ) ≤ l/2-3) : (27/10:ℝ)^k ≤ N := by
    apply le_trans _ h1
    apply (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9] :
      (27/10:ℝ) ≤ exp 1) _).trans
    rw [←Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by linarith)
  have he := h2 1 (by push_cast;linarith)
  norm_num at he
  refine ⟨by linarith,?_⟩
  unfold mult
  split
  · linarith
  split
  · have h3 := h2 4 (by push_cast;linarith)
    norm_num at h3
    linarith
  · have h3 := h2 7 (by push_cast;linarith)
    norm_num at h3
    linarith

lemma unit_upper {x T l u : ℝ} (ht : 0 ≤ T) (hu : u ≤ 1)
    (hx : x-T ≤ T*(mult l-1)) :
    x*(1-u) ≤ T*(mult l*exp (-u)) := by
  have h1 : x ≤ T*mult l := by linarith
  rw [←mul_assoc]
  exact mul_le_mul h1 (by linarith [Real.add_one_le_exp (-u)]) (sub_nonneg.mpr hu)
    (mul_nonneg ht (mult_pos l).le)

lemma base_cost {H b p : ℕ} (ht : 10000 ≤ H) (good : Good H b) (hp : p ∈ Selective.band H b)
    (hc : ∀ q ∈ small b, (5*p).Coprime q) (n a : ℕ) :
    ((survivors n (5*H) (small b) (5*p) a).card:ℝ)*price (L H) p ≤
      Grid.measure n H b/p*(mult (L H)*taper (L H) p) := by
  obtain ⟨hi,_,_,hp1⟩ := band_spec.mp hp
  have hp0 := hi.1.pos
  have hl := L8 ht
  have hl0 : 0 < L H := by linarith
  have h0 := (Real.log_le_iff_le_exp (by positivity : (0:ℝ)<p)).mpr hp1
  have hu : log p/L H ≤ 1 := (div_le_one hl0).mpr h0
  have he : (↑(5*H:ℕ):ℝ)/(↑(5*p:ℕ):ℝ)*density n (small b) =
      Grid.measure n H b/p := by
    rw [Grid.measure,Nat.cast_mul]; norm_num;ring
  rw [←he,price,taper,neg_div]
  let N := (↑(5*H:ℕ):ℝ)/(↑(5*p:ℕ):ℝ)
  have hn : 0 < N := by unfold N;positivity
  have hd : log N = log H - log p := by
    unfold N
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,mul_div_mul_left _ _ (by norm_num : (5:ℝ) ≠ 0),
      Real.log_div (by positivity) (by positivity)]
  have hD : L H/2-3 ≤ log N := by unfold L at *;linarith
  obtain ⟨hN,hc'⟩ := unit_cost hl hD hn
  have hT := mul_nonneg hn.le (density_pos (small_admissible b) n).le
  rcases good with ⟨_,rfl⟩|⟨h50,_,_,hlog,hmode⟩
  · apply unit_upper hT hu
    have h00 : small 0 = ∅ := by ext;simp [small_spec];omega
    rw [h00,show density n ∅ = 1 by simp [density],mul_one]
    exact (abs_le.mp (empty_estimate n (5*H) (5*p) a (by positivity))).2.trans hc'
  rcases hmode with hmode|⟨h100,hs⟩
  · apply unit_upper hT hu
    exact (abs_le.mp (inc_exc h50 (by positivity : 0 < 5*p) hc hD hmode n a)).2.trans
      (mul_le_mul_of_nonneg_left (by linarith [mult_low (L H)]) hT)
  have hx : 5*p ≤ 5*H := by
    unfold N at hN
    rw [le_div_iff₀ (by positivity),one_mul] at hN
    exact_mod_cast hN
  rw [show mult (L H) = 1.002 by unfold mult;split_ifs <;> linarith]
  have h1 : 0 < 1+log N := by linarith
  apply price_combined hT _ _ hu _ (twin hl0 n (5*H) b hlog (5*p) a (by positivity) hx hc)
  · have := level_pos hl0 b
    change 0 ≤ 9*spanL (L H) b/(1+log N)
    unfold spanL
    positivity
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp0)) hl0.le
  · change 9*spanL (L H) b/(1+log N) ≤ _
    rw [div_le_div_iff₀ h1 (by linarith)]
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs
      (by norm_num : (0:ℝ) ≤ 9)) (by linarith : 0 ≤ 1.48 - log p/L H))
    rw [show 9*(77/1000*L H)*(1.48 - log p/L H) = 693/1000*(1.48*L H-log p)
      by field_simp;ring]
    unfold L at *
    linarith

end
end A270706.Refine
