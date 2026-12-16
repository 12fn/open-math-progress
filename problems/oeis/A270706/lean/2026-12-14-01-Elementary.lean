import Pick99
namespace A270706.Refine
open Finset Real Filter A270706.Interval A270706.Selective
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

def Mode (l : ℝ) (b : ℕ) := (b = 31 ∨ b = 99 ∧ 100 ≤ l) ∨
  (100 ≤ l ∧ spanL l b ≤ 77/1000*l)

def Good (H b : ℕ) := (L H < 50 ∧ b = 0) ∨
  (50 ≤ L H ∧ 7 ≤ b ∧ 5*(L H+2)/196 ≤ level (L H) b ∧
    log b ≤ 2*L H/25 ∧ Mode (L H) b)

lemma good_exists (H : ℕ) : ∃ b, Good H b := by
  by_cases hl : L H < 50
  · exact ⟨0,.inl ⟨hl,rfl⟩⟩
  have h50 := le_of_not_gt hl
  by_cases hm : L H < 100
  · refine ⟨31,.inr ⟨h50,by norm_num,?_,?_,.inl (.inl rfl)⟩⟩
    · linarith [level31 h50]
    · push_cast
      linarith [log31]
  have h100 := le_of_not_gt hm
  obtain ⟨b,⟨h1,h2⟩,h3,h4⟩ := Refine.pick h100
  refine ⟨b,.inr ⟨h50,by omega,h2,h3,?_⟩⟩
  rcases h4 with h4|h4
  · exact .inl (.inr ⟨h4,h100⟩)
  right
  refine ⟨h100,?_⟩
  unfold spanL
  linarith

lemma inc_exc {X M b : ℕ} {l : ℝ} (hl : 50 ≤ l)
    (hm : 0 < M) (hc : ∀ q ∈ small b, M.Coprime q)
    (h : l/2-3 ≤ log ((X:ℝ)/M)) (he : b = 31 ∨ b = 99 ∧ 100 ≤ l)
    (n a : ℕ) :
    |((survivors n X (small b) M a).card:ℝ) - (X:ℝ)/M*density n (small b)| ≤
      (X:ℝ)/M*density n (small b)*(1/1000) := by
  have hX : X ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero,zero_div,log_zero] at h
    linarith
  apply (sieve_estimate n X _ (small_admissible b) M a hm hc).trans
  have h1 := d_base (s := small b) (by
    intro p hp
    obtain ⟨_,hi,h5⟩ := small_spec.mp hp
    exact ⟨hi.1,by have := hi.2;omega⟩) n
  have he' (k : ℕ) (hk : (k:ℝ) ≤ l/2-3) : (27/10:ℝ)^k ≤ (X:ℝ)/M := by
    apply (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9] :
      (27/10:ℝ) ≤ exp 1) _).trans
    rw [←Real.exp_nat_mul,←Real.le_log_iff_exp_le (by positivity)]
    linarith
  rcases he with rfl|⟨rfl,h100⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul (he' 22 (by push_cast;linarith)) h1 (by positivity) (by positivity))
      (by norm_num : (0:ℝ) ≤ 1/1000))
    rw [small31];norm_num
  apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul (he' 47 (by push_cast;linarith)) h1 (by positivity) (by positivity))
      (by norm_num : (0:ℝ) ≤ 1/1000))
  rw [small99];norm_num

lemma volume_main {H b : ℕ} (hL : 50 ≤ L H) (hb : 7 ≤ b)
    (hl : log b ≤ 2*L H/25) (n : ℕ) : 1000 ≤ Grid.measure n H b := by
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
  linarith [d_log hb n]

end
end A270706.Refine
