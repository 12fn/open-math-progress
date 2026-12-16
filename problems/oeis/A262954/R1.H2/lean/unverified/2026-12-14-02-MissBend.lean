import PairBend

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}

theorem sign_unit (d : ℕ) : |signOdd d|≤1 := by
  rw [sign_res]
  split_ifs <;> norm_num

theorem Ladder.miss (w : Ladder X A B Y) (hr : R%8=1) (hs : sigma 1 R=0) :
    |bendScore X A B Y R| ≤ (R.divisors.card:ℝ)*loss (X*Y) R := by
  have hp : 0<R := by omega
  have ht : |2*bendScore X A B Y R - (sigma 1 R:ℝ)*incline X A B| ≤
      ∑ _d∈R.divisors,2*loss (X*Y) R := by
    rw [score_pair hr]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro d hd
    have hd' := (Nat.mem_divisors.mp hd).1
    have h₁ := Nat.pos_of_dvd_of_pos hd' hp
    have h₂ := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd') hp
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sign_unit d)).trans
      (w.bend_pair h₁ h₂ (Nat.mul_div_cancel' hd'))
  rw [hs,Int.cast_zero,zero_mul,sub_zero,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    sum_const,nsmul_eq_mul] at ht
  linarith only [ht]

def unram (n : ℕ) : AF :=
  ⟨fun d => if d.Coprime (8*n+1) then rated n d else 0,by simp⟩

theorem unram_apply (n d : ℕ) :
    unram n d = if d.Coprime (8*n+1) then rated n d else 0 := rfl

theorem unram_mult (n : ℕ) : (unram n).IsMultiplicative := by
  refine ⟨by simp [unram_apply,(rated_mult n).1],?_⟩
  intro a b hc
  rw [unram_apply,unram_apply,unram_apply,(rated_mult n).map_mul_of_coprime hc]
  simp only [Nat.coprime_mul_iff_left]
  split_ifs <;> simp_all

theorem unram_nn (n d : ℕ) : 0≤(unram n*plus) d := by
  apply af_nonneg ((unram_mult n).mul plus_mult)
  intro p k hp hk
  rw [conv_pow hp]
  by_cases h : p.Coprime (8*n+1)
  · have hh := local_positive n p k hp hk
    rw [conv_pow hp] at hh
    apply hh.trans_eq
    apply sum_congr rfl
    intro j _
    rw [unram_apply,if_pos (h.pow_left j)]
  apply sum_nonneg
  intro j _
  apply mul_nonneg _ (plus_nn _)
  rcases Nat.eq_zero_or_pos j with hj|hj
  · rw [hj,pow_zero,(unram_mult n).1];norm_num
  rw [unram_apply,if_neg (fun hc => h (hc.of_dvd_left (dvd_pow_self _ hj.ne')))]

end
end A262954.LogMean

