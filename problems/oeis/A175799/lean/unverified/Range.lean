import Problem
import Precision

namespace PiPrefix
open OMA.S_oeis_a175799 Polynomial

theorem floor_from_piBox (N D k M : ℕ) (hD : 0 < D)
    (hl : (M * D : ℕ) ≤ (piBox (D*10^N) k).1)
    (hu : (piBox (D*10^N) k).2 < ((M+1)*D : ℕ)) :
    ⌊Real.pi * 10^N⌋₊ = M := by
  obtain ⟨hal, hau⟩ := piBox_correct (D*10^N) k
  have hlo : ((M*D : ℕ) : ℝ) ≤ ((piBox (D*10^N) k).1 : ℝ) := by exact_mod_cast hl
  have hup : ((piBox (D*10^N) k).2 : ℝ) < (((M+1)*D : ℕ) : ℝ) := by exact_mod_cast hu
  have h1 := hlo.trans hal
  have h2 := hau.trans_lt hup
  push_cast at h1 h2
  apply (Nat.floor_eq_iff (by positivity)).mpr
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  constructor
  · apply (mul_le_mul_iff_left₀ hD').mp
    linarith only [h1]
  · apply (mul_lt_mul_iff_left₀ hD').mp
    linarith only [h2]

theorem integerPrefix_succ (k : ℕ) :
    integerPrefix (k+1) = integerPrefix k + C (d (k+1) : ℤ) * X^(k+1) := by
  unfold integerPrefix; rw [Finset.sum_range_succ]

theorem eval_succ (k b : ℕ) :
    (integerPrefix (k+1)).eval (b : ℤ) =
      (integerPrefix k).eval (b : ℤ) + d (k+1) * (b : ℤ)^(k+1) := by
  simp [integerPrefix_succ]

theorem deriv_eval_succ (k b : ℕ) :
    (integerPrefix (k+1)).derivative.eval (b : ℤ) =
      (integerPrefix k).derivative.eval (b : ℤ) + ((k+1 : ℕ) : ℤ) * d (k+1) * (b : ℤ)^k := by
  simp [integerPrefix_succ, derivative_mul, mul_assoc, mul_left_comm, mul_comm]

def rangeCheck (b : ℕ) (digit : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | r+1, k, v, w =>
    let a := digit (k+1)
    let p := b ^ k
    let v' := v + a * (p*b)
    let w' := w + (k+1)*a*p
    let g := Nat.gcd v' w'
    decide (0 < g ∧ g ≤ b-10) && rangeCheck b digit r (k+1) v' w'

theorem rangeCheck_sound {b : ℕ} (hb : 11 ≤ b) (digit : ℕ → ℕ) (r k v w : ℕ)
    (hd : ∀ i, i ≤ k+r → digit i = d i)
    (hv : (v : ℤ) = (integerPrefix k).eval (b : ℤ))
    (hw : (w : ℤ) = (integerPrefix k).derivative.eval (b : ℤ))
    (hc : rangeCheck b digit r k v w = true) :
    ∀ n, k < n → n ≤ k+r → (P n).Separable := by
  induction r generalizing k v w with
  | zero => omega
  | succ r ih =>
    let a := digit (k+1)
    let p := b ^ k
    let v' := v+a*(p*b)
    let w' := w+(k+1)*a*p
    have ha : a = d (k+1) := hd _ (by omega)
    have hv' : (v' : ℤ) = (integerPrefix (k+1)).eval (b : ℤ) := by
      simp [v', p, ha, hv, eval_succ, pow_succ]
    have hw' : (w' : ℤ) = (integerPrefix (k+1)).derivative.eval (b : ℤ) := by
      simp [w', p, ha, hw, deriv_eval_succ]
    change (decide (0 < v'.gcd w' ∧ v'.gcd w' ≤ b-10) &&
      rangeCheck b digit r (k+1) v' w') = true at hc
    obtain ⟨good, tail⟩ := Bool.and_eq_true_iff.mp hc
    intro n hn hle
    by_cases heq : n = k + 1
    · subst n
      apply prefix_separable_of_gcd _ b hb
      dsimp only
      rw [← hv', ← hw', Int.gcd_natCast_natCast]
      exact of_decide_eq_true good
    · exact ih (k+1) v' w' (fun i hi => hd i (by omega)) hv' hw' tail n (by omega) (by omega)

theorem finite_prefixes {N M b : ℕ} (hf : ⌊Real.pi * 10^N⌋₊ = M) (hb : 11 ≤ b)
    (hc : rangeCheck b (fun k => M / 10^(N-k) % 10) N 0 3 0 = true) :
    ∀ n, 1 ≤ n → n ≤ N → (P n).Separable := by
  have h0 : integerPrefix 0 = C (3:ℤ) := by simp [integerPrefix, decimal_zero]
  intro n hn hN
  exact rangeCheck_sound hb _ N 0 3 0 (fun i hi =>
    (decimal_from_floor (by simpa using hi) hf).symm) (by simp [h0]) (by simp [h0]) hc n hn (by simpa using hN)

end PiPrefix
