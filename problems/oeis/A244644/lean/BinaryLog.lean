import Mathlib

namespace ArchimedesCount

structure LogState where
  bits : ℕ
  lower : ℕ
  upper : ℕ

def logStep (M : ℕ) (s : LogState) : LogState :=
  let bit := if 2*M^2 ≤ s.lower^2 then 1 else 0
  let d := M*2^bit
  ⟨2*s.bits+bit, s.lower^2/d, s.upper^2/d+1⟩

def logRun (M L U : ℕ) : ℕ → LogState
  | 0 => ⟨0,L,U⟩
  | k+1 => logStep M (logRun M L U k)

private theorem log_invariant {M L U : ℕ} (hM : 0 < M) {x : ℝ} (hx : 0 < x)
    (hL : L ≤ (M:ℝ)*x) (hU : (M:ℝ)*x ≤ U) (k : ℕ) :
    let s := logRun M L U k
    ∃ y : ℝ, 0 < y ∧ s.lower ≤ (M:ℝ)*y ∧ (M:ℝ)*y ≤ s.upper ∧
      2^k*Real.log x = s.bits*Real.log 2 + Real.log y := by
  induction k with
  | zero => exact ⟨x,hx,hL,hU,by simp [logRun]⟩
  | succ k ih =>
    obtain ⟨y,hy,hlo,hhi,he⟩ := ih
    let s := logRun M L U k
    let bit : ℕ := if 2*M^2 ≤ s.lower^2 then 1 else 0
    let f : ℕ := 2^bit
    have hf : 0 < (f:ℝ) := by dsimp [f]; positivity
    have hm : 0 < (M:ℝ) := by exact_mod_cast hM
    have hd : 0 < M*f := by dsimp [f]; positivity
    have h1 : ((s.lower^2/(M*f):ℕ):ℝ)*((M:ℝ)*f) ≤ (s.lower:ℝ)^2 := by
      exact_mod_cast Nat.div_mul_le_self (s.lower^2) (M*f)
    have h2 : (s.upper:ℝ)^2 < ((M:ℝ)*f)*(((s.upper^2/(M*f):ℕ):ℝ)+1) := by
      exact_mod_cast Nat.lt_mul_div_succ (s.upper^2) hd
    refine ⟨y^2/f,by positivity,?_,?_,?_⟩
    · change ((s.lower^2/(M*f):ℕ):ℝ) ≤ (M:ℝ)*(y^2/f)
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hf).mpr
      apply (mul_le_mul_iff_right₀ hm).mp
      have hsq : (s.lower:ℝ)^2 ≤ ((M:ℝ)*y)^2 := by gcongr
      nlinarith only [h1,hsq]
    · change (M:ℝ)*(y^2/f) ≤ ((s.upper^2/(M*f)+1:ℕ):ℝ)
      push_cast
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hf).mpr
      apply (mul_le_mul_iff_right₀ hm).mp
      have hsq : ((M:ℝ)*y)^2 ≤ (s.upper:ℝ)^2 := by gcongr
      nlinarith only [h2,hsq]
    · change _ = ((2*s.bits+bit:ℕ):ℝ)*Real.log 2+Real.log (y^2/f)
      rw [Real.log_div (by positivity) hf.ne', Real.log_pow, pow_succ, Nat.cast_add, Nat.cast_mul]
      have hlog : Real.log (f:ℝ) = (bit:ℝ)*Real.log 2 := by simp [f,Real.log_pow]
      rw [hlog]
      change (2:ℝ)^k*Real.log x = s.bits*Real.log 2+Real.log y at he
      push_cast
      linarith

theorem logRun_bounds {M L U k v : ℕ} {x : ℝ} (hM : 0 < M) (hx : 0 < x)
    (hL : L ≤ (M:ℝ)*x) (hU : (M:ℝ)*x ≤ U)
    (check : let s := logRun M L U k
             s.bits = v ∧ M ≤ s.lower ∧ s.upper ≤ 2*M) :
    (v:ℝ)*Real.log 2 ≤ (2:ℝ)^k*Real.log x ∧
    (2:ℝ)^k*Real.log x ≤ (v+1:ℝ)*Real.log 2 := by
  obtain ⟨y,hy,hlo,hhi,he⟩ := log_invariant hM hx hL hU k
  obtain ⟨hb,hl,hu⟩ := check
  rw [hb] at he
  have hl' : (M:ℝ) ≤ ((logRun M L U k).lower:ℝ) := by exact_mod_cast hl
  have hu' : ((logRun M L U k).upper:ℝ) ≤ 2*M := by exact_mod_cast hu
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hy' : 1 ≤ y := by nlinarith only [hlo,hl',hm,mul_pos hm (show 0 < (1:ℝ) by norm_num)]
  have hy'' : y ≤ 2 := by nlinarith only [hhi,hu',hm]
  constructor <;> linarith [Real.log_nonneg hy',Real.log_le_log hy hy'']

end ArchimedesCount
