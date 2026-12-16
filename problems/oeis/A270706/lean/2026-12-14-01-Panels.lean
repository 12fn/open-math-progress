import Loss
namespace A270706.Level
open Finset Real Filter Moment
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

open Grid
def Regular (t H J n : ℕ) := ∀ j ∈ Ico H J,
  (∑ p ∈ panel t j, rate n p)*(j:ℝ) ≤ 501/1000

lemma rate_nn (n p : ℕ) : 0 ≤ rate n p := by unfold rate;positivity

lemma to_panel {p t j : ℕ} (ht : 1 < t) (hj : 40 ≤ j)
    (h : p ∈ small (t^(j+1)) \ small (t^j)) : p ∈ panel t j := by
  have hp := mem_sdiff.mp h
  have hn : p ∉ small (t^40) :=
    fun hm => hp.2 (small_mono (Nat.pow_le_pow_right (by omega : 0 < t) hj) hm)
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hp.1,hn⟩,fun hm => hp.2 (mem_sdiff.mp hm).1⟩

lemma regular_sum {t H J n a j : ℕ} (ht : 1 < t) (hH : 40 ≤ H)
    (hr : Regular t H J n) (ha : H ≤ a) (haj : a ≤ j) (hj : j ≤ J) :
    (∑ p ∈ small (t^j) \ small (t^a), rate n p) * a ≤ (j-a:ℕ)*(501/1000:ℝ) := by
  induction j,haj using Nat.le_induction with
  | base => simp
  | succ j haj ih =>
    have hs := small_mono (Nat.pow_le_pow_right (by omega : 0 < t) haj)
    have hs' := small_mono (Nat.pow_le_pow_right (by omega : 0 < t) (Nat.le_succ j))
    have h1 := hr j (mem_Ico.mpr ⟨by omega,hj⟩)
    have h2 : (∑ p ∈ small (t^(j+1)) \ small (t^j), rate n p) * a ≤ 501/1000 := by
      apply le_trans _ h1
      exact mul_le_mul (sum_le_sum_of_subset_of_nonneg (fun p h => to_panel ht (by omega) h)
        (fun _ _ _ => rate_nn ..)) (by exact_mod_cast haj) (by positivity)
        (sum_nonneg fun _ _ => rate_nn ..)
    have e := sum_sdiff (f := rate n) hs
    have e' := sum_sdiff (f := rate n) hs'
    have e'' := sum_sdiff (f := rate n) (hs.trans hs')
    rw [show j+1-a=j-a+1 by omega,Nat.cast_succ]
    have hh := show (∑ p ∈ small (t^(j+1)) \ small (t^a), rate n p) =
        (∑ p ∈ small (t^(j+1)) \ small (t^j), rate n p) +
        (∑ p ∈ small (t^j) \ small (t^a), rate n p) by linarith
    rw [hh,add_mul]
    linarith [ih (by omega)]



lemma cut_index {H j i : ℕ} (hH : 10000000 ≤ H) (hj : 3*H ≤ j)
    (hi : 2 ≤ i) (hh : i < 435) :
    ∃ a, H ≤ a ∧ a < j ∧ a*idx (i+1) ≤ j*idx i ∧
      501*(j+1-a)*idx i ≤ 510*a*gap i := by
  obtain ⟨h1,h2,h3,h4⟩ := idx_bounds hi hh
  have e : idx (i+1) = idx i + gap i := by unfold gap at *;omega
  have h0 : 0 < idx (i+1) := by omega
  let a := j*idx i / idx (i+1)
  have h5 : a*idx (i+1) ≤ j*idx i := by rw [mul_comm]; exact Nat.mul_div_le .. 
  have h6 : j*idx i < (a+1)*idx (i+1) := by rw [mul_comm (a+1)]; exact Nat.lt_mul_div_succ _ h0
  have ha : H ≤ a := by
    apply (Nat.le_div_iff_mul_le h0).mpr
    nlinarith
  have hl : a < j := by
    by_contra! hg
    nlinarith
  refine ⟨a,ha,hl,h5,?_⟩
  have hg : a ≤ a*gap i := Nat.le_mul_of_pos_right _ h3
  have aux : (j+1-a)*idx i + a*idx i = (j+1)*idx i := by
    rw [←add_mul,Nat.sub_add_cancel (by omega)]
  rw [e] at h6 h2
  simp only [add_mul,mul_add,one_mul] at h6 aux
  rw [mul_assoc,mul_assoc 510]
  omega

lemma cut_cost {i a j : ℕ} (hi : 2 ≤ i) (hh : i < 435) (_ha : 0 < a)
    (h : 501*(j+1-a)*idx i ≤ 510*a*gap i) :
    (↑(j+1-a:ℕ):ℝ)*(501/1000) ≤ cost i * a := by
  have h1 : 0 < (idx i:ℝ) := by exact_mod_cast (show 0 < idx i by have := (idx_bounds hi hh).1;omega)
  have h2 : 501*(↑(j+1-a:ℕ):ℝ)*idx i ≤ 510*(a:ℝ)*gap i := by exact_mod_cast h
  unfold cost
  field_simp
  linarith


lemma slice {H J B i t : ℕ} (ht : 1 < t) (hH : 10000000 ≤ H)
    (hB : t^(3*H) < B) (hJ : B < t^J) (hi : 2 ≤ i) (hh : i < 435) :
    ∃ b, 7 ≤ b ∧ b < B ∧ (idx (i+1):ℝ)*log b ≤ (idx i:ℝ)*log B ∧
      ∀ n, Regular t H J n → (∑ p ∈ small B \ small b, rate n p) ≤ cost i := by
  let j := Nat.log t B
  have h0 : 0 < B := by omega
  have hj : 3*H ≤ j := Nat.le_log_of_pow_le ht hB.le
  have hj' : j < J := Nat.log_lt_of_lt_pow h0.ne' hJ
  have hj1 : t^j ≤ B := Nat.pow_log_le_self _ h0.ne'
  have hj2 : B ≤ t^(j+1) := (Nat.lt_pow_succ_log_self ht B).le
  obtain ⟨a,ha,hl,h1,h2⟩ := cut_index hH hj hi hh
  have h7 : 7 ≤ t^a := calc
    _ ≤ 2^3 := by decide
    _ ≤ t^a := by gcongr <;> omega
  have hb := (Nat.pow_lt_pow_right ht hl).trans_le hj1
  refine ⟨t^a,h7,hb,?_,?_⟩
  · have hv := Real.log_le_log (by positivity : 0 < (↑(t^j:ℕ):ℝ)) (Nat.cast_le (α := ℝ) |>.mpr hj1)
    rw [Nat.cast_pow,Real.log_pow] at hv ⊢
    have hv1 : (a:ℝ)*idx (i+1) ≤ (j:ℝ)*idx i := by exact_mod_cast h1
    linarith [mul_le_mul_of_nonneg_right hv1
      (Real.log_nonneg (show (1:ℝ) ≤ t by exact_mod_cast ht.le)),
      mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) (idx i))]
  intro n hn
  have hs : small B \ small (t^a) ⊆ small (t^(j+1)) \ small (t^a) :=
    sdiff_subset_sdiff (small_mono hj2) (Subset.refl _)
  apply (sum_le_sum_of_subset_of_nonneg hs (f := rate n) (fun _ _ _ => rate_nn ..)).trans
  have ha0 : 0 < a := by omega
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (a:ℝ))
  exact (regular_sum ht (by omega) hn ha (by omega : a ≤ j+1) hj').trans
    (cut_cost hi hh ha0 h2)

end
end A270706.Level
