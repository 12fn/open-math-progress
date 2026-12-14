import Unique

namespace ArchimedesCount
open OMA.S_oeis_a244644

theorem exceptional_phase {n : ℕ} (h : a n ≠ K n) :
    0 < (K n:ℝ)+1-((n:ℝ)*α+c₀) ∧ (K n:ℝ)+1-((n:ℝ)*α+c₀) < 1/(10:ℝ)^n := by
  let Δ := (K n:ℝ)+1-((n:ℝ)*α+c₀)
  have hp : 0 < Δ := sub_pos.mpr (Nat.lt_floor_add_one _)
  refine ⟨hp, ?_⟩
  have h4 : 1 < Real.log 4 := by
    apply (Real.lt_log_iff_exp_lt (by norm_num)).2
    linarith [Real.exp_one_lt_d9]
  have hA : 1/4 < A := by
    have hcube : (3:ℝ)^3 < Real.pi^3 := by gcongr; exact Real.pi_gt_three
    unfold A
    linarith
  have hE : A*10^n * Real.exp (Δ * Real.log 4) = (4:ℝ)^(K n) := by
    rw [← phase_power, mul_comm Δ, ← Real.rpow_def_of_pos (by norm_num : (0:ℝ)<4),
      ← Real.rpow_add (by norm_num), show (n:ℝ)*α+c₀-1+Δ = (K n:ℝ) by dsimp [Δ]; ring,
      Real.rpow_natCast]
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Δ*Real.log 4))
    (by positivity : 0 ≤ A*(10:ℝ)^n)
  rw [hE] at he
  have hab : 1/9 < A*Real.log 4 := by nlinarith [mul_pos (by positivity : 0 < A) (sub_pos.mpr h4)]
  have hg := (exceptional_window h).2.trans (margin_lt (K n))
  change Δ < 1/(10:ℝ)^n
  apply (lt_div_iff₀ (by positivity)).2
  by_contra! hn
  have hm := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ A*Real.log 4)
  nlinarith only [he,hg,hm,hab]

theorem block_of_approx (N M q : ℕ) (p r : ℤ) (ε s : ℝ)
    (hε : 0 ≤ ε) (hα : |(q:ℝ)*α-p| ≤ ε)
    (hl : (r:ℝ)+s < (q:ℝ)*c₀) (hu : (q:ℝ)*c₀ < (r:ℝ)+1-s)
    (hbudget : (q:ℝ)/(10:ℝ)^N + M*ε ≤ s) :
    ∀ n, N ≤ n → n ≤ M → a n = K n := by
  intro n hN hM
  by_contra h
  obtain ⟨h0,h1⟩ := exceptional_phase h
  let j : ℤ := q*((K n:ℤ)+1)-n*p
  have hn : (n:ℝ)*ε ≤ M*ε := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hM) hε
  have hp := (abs_le.mp hα)
  have he1 := mul_le_mul_of_nonneg_left hp.1 (Nat.cast_nonneg (α:=ℝ) n)
  have he2 := mul_le_mul_of_nonneg_left hp.2 (Nat.cast_nonneg (α:=ℝ) n)
  have hN' : (1:ℝ)/(10:ℝ)^n ≤ 1/10^N :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hN)
  have hq₁ := mul_le_mul_of_nonneg_left (h1.le.trans hN') (Nat.cast_nonneg (α:=ℝ) q)
  have hq₀ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) h0.le
  have hj : (j:ℝ) = (q:ℝ)*((K n:ℝ)+1) - (n:ℝ)*p := by simp [j]
  have h₁ : (r:ℝ) < (j:ℝ) := by
    nlinarith only [hj,hl,hq₀,he1,hn,hbudget,show 0 ≤ (q:ℝ)/10^N by positivity]
  have h₂ : (j:ℝ) < (r:ℝ)+1 := by
    rw [div_eq_mul_inv] at hbudget
    rw [one_div] at hq₁
    nlinarith only [hj,hu,hq₁,he2,hn,hbudget]
  have hj₁ : r < j := by exact_mod_cast h₁
  have hj₂ : j < r+1 := by exact_mod_cast h₂
  omega

end ArchimedesCount
