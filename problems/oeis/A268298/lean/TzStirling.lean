import TzPair
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tz_log_upper {z p H : ℕ} (hz : 0<z) (hu : z≤H*p) :
    Real.log z - Real.log p ≤ (H:ℝ) := by
  have hp := Nat.pos_of_mul_pos_left (hz.trans_le hu)
  have hh := Nat.pos_of_mul_pos_right (hz.trans_le hu)
  have h := Real.log_le_log (by positivity : 0<(z:ℝ)) (show (z:ℝ)≤H*p by exact_mod_cast hu)
  rw [Real.log_mul (by positivity) (by positivity)] at h
  linarith [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<H)]

lemma tz_stirling {z p H : ℕ} (hz : 0<z) (hp : 0<p) (hu : z≤H*p) (hl : p≤H*z) :
    |Real.log z.factorial - ((z:ℝ)*Real.log z-z+Real.log p/2)| ≤ (H:ℝ)+3 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.ne'
  have h1 := Stirling.log_stirlingSeq_bounded_by_constant n
  have h2 : Real.log (Stirling.stirlingSeq (n+1)) ≤ Real.log (Stirling.stirlingSeq 1) :=
    Stirling.log_stirlingSeq'_antitone (Nat.zero_le n)
  rw [Stirling.stirlingSeq_one,Real.log_div (by positivity) (by positivity),
    Real.log_exp,Real.log_sqrt (by norm_num)] at h2
  have h3 := Stirling.log_stirlingSeq_formula (n+1)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_exp] at h3
  apply abs_le.mpr
  constructor <;> linarith [tz_log_upper hz hu,tz_log_upper hp hl,show (0:ℝ)≤H by positivity]
