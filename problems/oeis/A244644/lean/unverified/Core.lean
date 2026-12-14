import Estimates

namespace ArchimedesCount

open OMA.S_oeis_a244644 OMA.R_oeis_a244644_R1

noncomputable abbrev A := Real.pi^3 / 108
noncomputable abbrev b := Real.pi^2 / 90
noncomputable abbrev D := (Real.pi^2 / 36)^2 / 350
noncomputable abbrev α := Real.log 10 / Real.log 4
noncomputable abbrev c₀ := 3 * Real.log (Real.pi/3) / Real.log 4
noncomputable def K (n : ℕ) := ⌊(n:ℝ)*α + c₀⌋₊
def Good (n k : ℕ) := upp k - Real.pi < 1 / (10:ℝ)^n

theorem bracket (n : ℕ) :
    (4:ℝ)^(K n) ≤ 4*A*10^n ∧ A*10^n < (4:ℝ)^(K n) := by
  simpa [K,α,mul_div_assoc] using floor_bracket n

theorem margin_lt (k : ℕ) : b+D/(4:ℝ)^k < 1/9 := by
  have hp := Real.pi_lt_d4
  have hp0 := Real.pi_pos
  have hps : Real.pi^2 < (3.1416:ℝ)^2 := by gcongr
  have hps' : (Real.pi^2/36)^2 < ((3.1416:ℝ)^2/36)^2 := by gcongr
  have hd : D / (4:ℝ)^k ≤ D := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  unfold b D at *
  linarith

theorem good_of_margin {n k : ℕ} (h : A*10^n ≤ (4:ℝ)^k - b - D/4^k) : Good n k := by
  obtain ⟨_, he, hp⟩ := error_products k
  have hh := mul_le_mul_of_nonneg_left h hp.le
  apply (lt_div_iff₀ (by positivity : 0 < (10:ℝ)^n)).2
  apply (mul_lt_mul_iff_right₀ (by positivity : 0 < A)).1
  rw [← div_div] at he
  change (upp k - Real.pi) * ((4:ℝ)^k-b-D/4^k) < A at he
  nlinarith only [hh,he]

theorem gap_of_good {n k : ℕ} (h : Good n k) : b < (4:ℝ)^k-A*10^n := by
  obtain ⟨he, _, hp⟩ := error_products k
  have hE := (lt_div_iff₀ (by positivity : 0 < (10:ℝ)^n)).1 h
  have ha := mul_lt_mul_of_pos_left hE (by positivity : 0 < A)
  change A < (upp k - Real.pi) * ((4:ℝ)^k-b) at he
  by_contra! hn
  have hb := mul_le_mul_of_nonneg_left (show (4:ℝ)^k-b ≤ A*10^n by linarith) hp.le
  nlinarith only [ha,hb,he]

theorem succ_good (n : ℕ) : Good n (K n + 1) := by
  apply good_of_margin
  have h := (bracket n).2
  have h' := margin_lt (K n+1)
  have h₁ : 1 ≤ (4:ℝ)^(K n) := one_le_pow₀ (by norm_num)
  rw [pow_succ] at *
  linarith

theorem first_good (n : ℕ) : Good n (a n) :=
  Nat.sInf_mem (s := {k | Good n k}) ⟨K n+1, succ_good n⟩

theorem floor_le_count (n : ℕ) : K n ≤ a n := by
  by_contra! h
  have hs := pow_le_pow_right₀ (by norm_num : 1 ≤ (4:ℝ)) (show a n+1 ≤ K n by omega)
  rw [pow_succ] at hs
  have hb : 0 ≤ b := by positivity
  linarith [(bracket n).1, gap_of_good (first_good n)]

theorem count_le_succ (n : ℕ) : a n ≤ K n+1 := Nat.sInf_le (succ_good n)

theorem floor_or_succ (n : ℕ) : a n = K n ∨ a n = K n+1 := by
  have := floor_le_count n
  have := count_le_succ n
  omega

theorem count_eq_iff_good (n : ℕ) : a n = K n ↔ Good n (K n) :=
  ⟨fun h => h ▸ first_good n, fun h => le_antisymm (Nat.sInf_le h) (floor_le_count n)⟩

theorem exceptional_window {n : ℕ} (h : a n ≠ K n) :
    0 < (4:ℝ)^(K n)-A*10^n ∧ (4:ℝ)^(K n)-A*10^n < b + D/4^(K n) := by
  refine ⟨sub_pos.mpr (bracket n).2, ?_⟩
  by_contra! hgap
  exact h ((count_eq_iff_good n).2 (good_of_margin (by linarith)))

end ArchimedesCount
