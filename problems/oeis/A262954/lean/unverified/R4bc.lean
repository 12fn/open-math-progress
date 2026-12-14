import R4bb
open OMA.S_oeis_a262954
namespace A262954
namespace Moments
open Finset Sift
open SplitSieve hiding scale
open Straight hiding pool scale
open RedLog (pool mem_pool pool_sub scale factors rate negRate mu)
open A262954.Uniform (roots roots_ok)
open scoped Classical
noncomputable section
variable {n i p q j k K J r H M X Y b W N : ℕ} {S T d e : Finset ℕ} {t u : ℝ}

def level (n X : ℕ) := (ground n).powerset.filter fun d => modulus d ≤ X

theorem level_mem : d ∈ level n X ↔ d ⊆ ground n ∧ modulus d ≤ X := by simp [level]

theorem level_mono (h : X ≤ Y) (n : ℕ) : level n X ⊆ level n Y :=
  fun _ hd => level_mem.mpr ⟨(level_mem.mp hd).1,(level_mem.mp hd).2.trans h⟩

theorem ground_ps (hs : d ⊆ ground n) : d ⊆ ps 3 (8*n+1) := hs.trans (pool_sub ..)

theorem rate_nn (n : ℕ) (d : Finset ℕ) : 0 ≤ w (rate n) d :=
  prod_nonneg fun _ _ => by unfold rate; positivity

theorem rate_num (hs : d ⊆ ground n) :
    w (rate n) d * modulus d = w (roots n 3) d := by
  rw [w,modulus,Nat.cast_prod,← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨ha,hb,_,hc⟩ := mem_pool.mp (hs hp)
  rw [roots,if_pos ⟨hc,hb⟩,rate,div_mul_cancel₀ _ (by exact_mod_cast ha.ne_zero)]

theorem level_num (n X : ℕ) : ∑ d ∈ level n X, w (roots n 3) d ≤ X := by
  have he : level n X ⊆ A262954.Uniform.short 3 X := by
    intro d hd
    obtain ⟨hs,hl⟩ := level_mem.mp hd
    refine A262954.Uniform.short_mem.mpr ⟨fun p hp => ?_,hl⟩
    obtain ⟨ha,hb,_,hc⟩ := mem_pool.mp (hs hp)
    exact mem_pool.mpr ⟨ha,hb,(Nat.le_of_dvd (mod_val (ground_ps hs))
      (dvd_prod_of_mem (fun x => x) hp)).trans hl,hc⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg he (fun d hd _ =>
    Uniform.num_nn (roots_ok n 3 X) (Uniform.short_mem.mp hd).1))
  rw [Uniform.short,sum_filter]
  exact Uniform.mass_all (roots_ok n 3 X) le_rfl

def volume (n X : ℕ) := ∑ d ∈ level n X, w (rate n) d

theorem vol_mono (h : X ≤ Y) (n : ℕ) : volume n X ≤ volume n Y :=
  sum_le_sum_of_subset_of_nonneg (level_mono h n) fun d _ _ => rate_nn n d


theorem vol_step (n X : ℕ) : volume n (2*X) ≤ volume n X + 2 := by
  rcases Nat.eq_zero_or_pos X with hz|hx
  · simp [hz]
  have hs := level_mono (by omega : X ≤ 2*X) n
  have hl : (∑ d ∈ level n (2*X) \ level n X, w (rate n) d) * X ≤ (↑(2*X:ℕ):ℝ) := by
    rw [sum_mul]
    apply le_trans _ (level_num n (2*X))
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (sdiff_subset :
      level n (2*X) \ level n X ⊆ level n (2*X)) (fun d hd _ => by
        rw [← rate_num (level_mem.mp hd).1]; exact mul_nonneg (rate_nn ..) (Nat.cast_nonneg _)))
    refine sum_le_sum fun d hd => ?_
    obtain ⟨h,h'⟩ := mem_sdiff.mp hd
    have he := (level_mem.mp h).1
    have hu : X < modulus d := lt_of_not_ge (fun hh => h' (level_mem.mpr ⟨he,hh⟩))
    rw [← rate_num he]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hu.le) (rate_nn ..)
  rw [sum_sdiff_eq_sub hs,Nat.cast_mul,Nat.cast_ofNat] at hl
  have hv := le_of_mul_le_mul_right hl (by positivity : (0:ℝ)<X)
  unfold volume
  linarith only [hv]

theorem vol_pow (n k : ℕ) : volume n (2^k) ≤ 2*(k:ℝ)+1 := by
  induction k with
  | zero =>
    rw [pow_zero,Nat.cast_zero,mul_zero,zero_add]
    apply le_trans (b:=∑ d ∈ level n 1, w (roots n 3) d)
    · refine sum_le_sum fun d hd => ?_
      have he := (level_mem.mp hd).1
      rw [← rate_num he]
      exact le_mul_of_one_le_right (rate_nn ..)
        (by exact_mod_cast (show 1 ≤ modulus d from mod_val (ground_ps he)))
    simpa using level_num n 1
  | succ k ih =>
    rw [pow_succ',Nat.cast_succ]
    exact (vol_step n _).trans (by linarith)

def bits (n : ℕ) := Nat.log 2 (8*n+1)+1

theorem bits_pos (n : ℕ) : 0 < bits n := Nat.succ_pos _

theorem bits_lt (n : ℕ) : 8*n+1 < 2^bits n :=
  Nat.lt_pow_succ_log_self (by decide) _

theorem scale_bits (n : ℕ) : scale n ≤ bits n := by
  have h := Real.log_le_log (by positivity : (0:ℝ) < ↑(8*n+1:ℕ))
    (by exact_mod_cast (bits_lt n).le : (↑(8*n+1:ℕ):ℝ) ≤ ↑(2^bits n:ℕ))
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at h
  exact h.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_two_lt_d9]))

theorem vol_small (n : ℕ) : volume n (8*n+1) ≤ 3*(bits n:ℝ) := by
  apply le_trans ((vol_mono (bits_lt n).le n).trans (vol_pow ..))
  linarith [show (1:ℝ) ≤ bits n by exact_mod_cast bits_pos n]

end
end Moments


end A262954
