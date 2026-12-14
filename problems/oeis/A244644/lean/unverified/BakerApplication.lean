import BakerSource
import LocalBalance

namespace ArchimedesCount
open OMA.S_oeis_a244644

theorem alpha_lt_two : α < 2 := by
  apply (div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<4))).mpr
  calc Real.log 10 < Real.log ((4:ℝ)^2) := Real.log_lt_log (by norm_num) (by norm_num)
       _ = 2*Real.log 4 := by rw [Real.log_pow]; norm_num

theorem rotation_measure : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (d : ℕ) (m : ℤ), 0 < d → |(d:ℝ)*α-m| < 1 →
    c * (5*((d:ℝ)+1))^(-C) ≤ |(d:ℝ)*α-m| := by
  classical
  obtain ⟨C,c,hC,hc,hb⟩ := BakerFeldman.baker_feldman_H1 ({2,5}:Finset ℕ) (by decide)
  have hl := Real.log_pos (by norm_num : (1:ℝ)<4)
  refine ⟨C,c/Real.log 4,hC,div_pos hc hl,?_⟩
  intro d m hd hnear
  let f : ℕ → ℤ := fun p => if p=2 then (d:ℤ)-2*m else d
  have hpos : (0:ℝ) < d := by exact_mod_cast hd
  have hdα := mul_lt_mul_of_pos_left alpha_lt_two hpos
  have hzero := mul_nonneg hpos.le alpha_pos.le
  obtain ⟨hne1,hne2⟩ := abs_lt.mp hnear
  have hb' := hb f (5*((d:ℝ)+1)) (by linarith) (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · simp only [f,if_pos rfl,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
      apply abs_le.mpr; constructor <;> linarith
    · simpa [f,abs_of_nonneg hpos.le] using (show (d:ℝ) ≤ 5*(d+1) by linarith))
    ⟨5, by simp, by simpa [f] using (show (d:ℤ) ≠ 0 by exact_mod_cast hd.ne')⟩
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [←Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h4 : Real.log 4 = 2*Real.log 2 := by
    convert Real.log_pow (2:ℝ) 2 using 1 <;> norm_num
  have he : (∑ p ∈ ({2,5}:Finset ℕ), (f p:ℝ)*Real.log (p:ℝ)) =
      ((d:ℝ)*α-m)*Real.log 4 := by
    have hα : α * Real.log 4 = Real.log 10 := div_mul_cancel₀ _ hl.ne'
    rw [sub_mul,mul_assoc,hα,h10,h4]
    norm_num [f,Finset.sum_insert,Finset.sum_singleton]
    ring
  rw [he,abs_mul,abs_of_pos hl] at hb'
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hl).mpr hb'

theorem exponential_exclusion : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n d : ℕ, 0 < d →
    ((a n ≠ K n ∧ a (n+d) ≠ K (n+d)) ∨ a (n+d) < a n + ⌊(d:ℝ)*α⌋₊) →
    c*10^n < (5*((d:ℝ)+1))^C := by
  obtain ⟨C,c,hC,hc,hb⟩ := rotation_measure
  refine ⟨C,c,hC,hc,?_⟩
  intro n d hd h
  have hex : ∃ m : ℤ, |(d:ℝ)*α-m| < 1/(10:ℝ)^n := by
    rcases h with ⟨h₁,h₂⟩ | h
    · refine ⟨(K (n+d):ℤ)-K n,?_⟩
      obtain ⟨hl,hu⟩ := exceptional_phase h₁
      obtain ⟨hl',hu'⟩ := exceptional_phase h₂
      have hinv : 1/(10:ℝ)^(n+d) ≤ 1/(10:ℝ)^n :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      push_cast at *
      apply abs_lt.mpr
      constructor <;> linarith
    · refine ⟨⌊(d:ℝ)*α⌋,?_⟩
      rw [Int.self_sub_floor,abs_of_nonneg (Int.fract_nonneg _)]
      exact (no_carry_of_lower_violation h).2
  obtain ⟨m,hm⟩ := hex
  have hp : 1/(10:ℝ)^n ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hh := (hb d m hd (hm.trans_le hp)).trans_lt hm
  rw [Real.rpow_neg (by positivity),←div_eq_mul_inv] at hh
  have ht := (div_lt_div_iff₀ (Real.rpow_pos_of_pos (by positivity) C) (by positivity)).mp hh
  simpa using ht

end ArchimedesCount
