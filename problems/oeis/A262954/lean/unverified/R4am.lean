import R4al
open OMA.S_oeis_a262954
namespace A262954
namespace Uniform
open Finset SplitSieve
open scoped Classical
noncomputable section
variable {p q b X Y Z M n i H m j : ℕ} {S T d : Finset ℕ}
variable {A B f g r : ℕ → ℝ} {t u : ℝ}

open Real

def harm (N : ℕ) := (harmonic N:ℝ)
def mix := eulerMascheroniConstant / log 8
def tilted (X b : ℕ) := (1-mix)*harm (X/b) + mix*harm (X/(8*b))

theorem harm_eq (N : ℕ) : harm N = ∑ i ∈ Icc 1 N, 1/(i:ℝ) := by
  induction N with
  | zero => simp [harm]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega),← ih]
    simp [harm,harmonic_succ]

theorem gamma_range : 0 ≤ eulerMascheroniConstant ∧ eulerMascheroniConstant ≤ 1 :=
  by constructor <;> linarith [one_half_lt_eulerMascheroniConstant,
    eulerMascheroniConstant_lt_two_thirds]

theorem eight_log : 2 ≤ log 8 := by
  rw [show (8:ℝ)=2^3 by norm_num,log_pow]
  push_cast
  linarith [log_two_gt_d9]

theorem mix_range : 0 ≤ mix ∧ mix ≤ 1/2 := by
  have hp : 0 < log 8 := by linarith [eight_log]
  rw [mix]
  exact ⟨div_nonneg gamma_range.1 hp.le,(div_le_iff₀ hp).mpr (by linarith
    [eight_log,gamma_range.2])⟩

theorem harm_up (hx : 0 < t) (hu : (n:ℝ) ≤ t) :
    harm n - log t - eulerMascheroniConstant ≤ 1/t := by
  have he := (eulerMascheroniSeq_lt_eulerMascheroniConstant n).le
  rw [eulerMascheroniSeq] at he
  have ht := log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/t by positivity)
  rw [log_div (by positivity) hx.ne'] at ht
  have hi : ((n:ℝ)+1)/t ≤ 1+1/t := by
    rw [div_le_iff₀ hx,add_mul,one_mul,div_mul_cancel₀ _ hx.ne']
    linarith
  unfold harm
  linarith


theorem harm_low (hx : 0 < t) (hl : t < (n:ℝ)+1) :
    -(2/t) ≤ harm n - log t - eulerMascheroniConstant := by
  rcases Nat.eq_zero_or_pos n with he|he
  · subst n
    simp only [harm,harmonic_zero,Rat.cast_zero,Nat.cast_zero,zero_add] at hl ⊢
    have h₁ := log_nonpos hx.le hl.le
    have h₂ : 1 ≤ 2/t := (one_le_div hx).mpr (by linarith)
    linarith only [h₁,h₂,gamma_range.2]
  have hn : (0:ℝ) < n := by exact_mod_cast he
  have h := (eulerMascheroniConstant_lt_eulerMascheroniSeq' n).le
  rw [eulerMascheroniSeq',if_neg he.ne'] at h
  have ht := log_le_sub_one_of_pos (show 0 < t/n by positivity)
  rw [log_div hx.ne' hn.ne'] at ht
  have h₂ : t/n ≤ 1+1/(n:ℝ) := by
    rw [div_le_iff₀ hn,add_mul,one_mul,div_mul_cancel₀ _ hn.ne']
    exact hl.le
  have h₃ : 1/(n:ℝ) ≤ 2/t := by
    rw [div_le_div_iff₀ hn hx]
    linarith [show (1:ℝ) ≤ n by exact_mod_cast he]
  unfold harm
  linarith only [h,ht,h₂,h₃]

theorem harm_bound (hx : 0 < X) (hb : 0 < b) :
    |harm (X/b) - (log X-log b) - eulerMascheroniConstant| ≤ 2*(b:ℝ)/X := by
  have hp : 0 < (X:ℝ)/b := by positivity
  have ht := Nat.lt_floor_add_one ((X:ℝ)/b)
  rw [Nat.floor_div_eq_div] at ht
  rw [← log_div (by positivity) (by positivity),show 2*(b:ℝ)/X = 2/(X/(b:ℝ)) by field_simp,abs_le]
  exact ⟨harm_low hp ht,(harm_up hp Nat.cast_div_le).trans
    (div_le_div_of_nonneg_right (by norm_num) hp.le)⟩


theorem tilt_bound (hx : 0 < X) (hb : 0 < b) :
    |tilted X b - (log X-log b)| ≤ 8*b/(X:ℝ) := by
  have h₀ := mix_range.1
  have h₁ : mix ≤ 1/3 := by
    rw [mix,div_le_iff₀ (by linarith [eight_log] : 0 < log 8)]
    linarith only [eulerMascheroniConstant_lt_two_thirds,eight_log]
  have h₂ : mix*log 8 = eulerMascheroniConstant :=
    div_mul_cancel₀ _ (by linarith [eight_log])
  have he : tilted X b - (log X-log b) =
      (1-mix) * (harm (X/b) - (log X-log b) - eulerMascheroniConstant) +
      mix * (harm (X/(8*b)) - (log X-log (↑(8*b:ℕ))) - eulerMascheroniConstant) := by
    rw [tilted,Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)]
    linear_combination -h₂
  rw [he]
  apply le_trans (abs_add_le ..)
  rw [abs_mul,abs_mul,abs_of_nonneg (by linarith : 0 ≤ 1-mix),abs_of_nonneg h₀]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (harm_bound hx hb) (by linarith))
    (mul_le_mul_of_nonneg_left (harm_bound hx (by positivity : 0 < 8*b)) h₀))
  push_cast
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) b),
    Nat.cast_nonneg (α:=ℝ) b]

end
end Uniform


end A262954
