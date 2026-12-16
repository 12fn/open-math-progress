import LogOsc

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}
open SplitSieve (point)
variable {S : Finset ℕ}
open MainWeight (roughSet)
open LowFreq (smear blockSum band nonzero highBand)

theorem weight_bound (n d : ℕ) : |weight n d| ≤ (d:ℝ) := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp [(wt_mult n).1]
  | prime_pow p k hp hk =>
    have h₂ : (2:ℝ) ≤ ↑(p^k:ℕ) := by exact_mod_cast hp.two_le.trans (Nat.le_self_pow hk.ne' p)
    rw [Nat.cast_pow] at h₂
    rw [wt_apply hp hk]
    split
    · unfold cutCoeff;split_ifs <;> norm_num <;> linarith
    rw [sign_res];split_ifs <;> simp [abs_pow,zero_pow hk.ne'] <;> linarith
  | coprime d e hd he hc ihd ihe =>
    rw [(wt_mult n).map_mul_of_coprime hc,abs_mul,Nat.cast_mul]
    exact mul_le_mul ihd ihe (abs_nonneg _) (Nat.cast_nonneg _)

theorem kernel_le (hd : 0<d) (hl : d≤X) : |kernel X d|≤(X:ℝ) := by
  have hx := hd.trans_le hl
  have he := log_le_log (show (0:ℝ)<d by positivity) (Nat.cast_le.mpr hl)
  have hh := log_nonneg (show 1≤(d:ℝ) by exact_mod_cast hd)
  have ht := log_le_sub_one_of_pos (show (0:ℝ)<X by positivity)
  obtain ⟨h₀,h₁⟩ := Uniform.gamma_range
  rw [kernel,abs_le]
  constructor <;> linarith

theorem tax_le (hd : d∈roughSet 2 X) (n : ℕ) : |tax n X d| ≤ (X:ℝ)^2 := by
  obtain ⟨hp,hl,_⟩ := Wide.odd_mem.mp hd
  rw [tax,abs_mul,abs_mul,Window.amp_chi,mul_one,sq]
  exact mul_le_mul ((weight_bound n d).trans (Nat.cast_le.mpr hl)) (kernel_le hp hl)
    (abs_nonneg _) (Nat.cast_nonneg _)

theorem tones_split (n X b W j : ℕ) :
    tones nonzero n X b W j - tones (fun d => band d W) n X b W j =
    tones (highBand W) n X b W j := by
  rw [tones,tones,tones,← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [← mul_sub,blockSum,blockSum,blockSum,← mul_sub,← sum_sub_distrib]
  have hs : band d W ⊆ nonzero d := filter_subset ..
  simp only [highBand,sum_sdiff_eq_sub hs]

theorem high_price (hw : 0<W) (n X b j : ℕ) :
    ‖tones (highBand W) n X b W j‖ ≤ (X:ℝ)^4*(1/2)^j := by
  apply (norm_sum_le ..).trans
  apply le_trans (b:=∑ _d∈roughSet 2 X,(X:ℝ)^2*(X*(1/2:ℝ)^j))
  · apply sum_le_sum
    intro d hd
    obtain ⟨hp,hl,_⟩ := Wide.odd_mem.mp hd
    rw [_root_.norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul (tax_le hd _) _ (norm_nonneg _) (by positivity)
    apply (LowFreq.high_block hw hp n 1 b 1 j).trans
    rw [Nat.cast_one,one_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact Nat.cast_le.mpr ((card_le_card (show blocked n d ⊆ range d from filter_subset ..)).trans
      ((card_range _).le.trans hl))
  rw [sum_const,nsmul_eq_mul]
  have hh : (roughSet 2 X).card≤X :=
    (card_le_card (show roughSet 2 X ⊆ Icc 1 X from filter_subset ..)).trans (by simp)
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) (by positivity)).trans_eq
  ring

end
end A262954.LogMean

