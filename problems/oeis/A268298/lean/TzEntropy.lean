import TzStirling
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tz_log_mul {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    Real.log ↑(a*b:ℕ) = Real.log a + Real.log b := by
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]

lemma tz_entropy {x y p H : ℕ} (hx : 1<x) (hy : x<y) (hp : 0<p)
    (hu : y≤H*p) (hl : p≤H*x) (hd : p≤H*(y-x)) :
    |Real.log (y.choose (x-1)) + Real.log p/2 - binEntropy x y| ≤ 5*(H:ℝ)+9 := by
  have hd' : p≤H*(y-(x-1)) := hd.trans (Nat.mul_le_mul_left _ (by omega))
  have hu' : y-(x-1)≤H*p := (Nat.sub_le _ _).trans hu
  have h0 : 0<x := by omega
  have h1 := abs_le.mp (tz_stirling h0 hp (hy.le.trans hu) hl)
  have h2 := abs_le.mp (tz_stirling (h0.trans hy) hp hu (hl.trans (Nat.mul_le_mul_left _ hy.le)))
  have h3 := abs_le.mp (tz_stirling (Nat.sub_pos_of_lt hy) hp ((Nat.sub_le _ _).trans hu) hd)
  rw [Nat.cast_sub hy.le] at h3
  have h4 := congrArg (fun z : ℕ => Real.log z) (Nat.choose_mul_factorial_mul_factorial hy.le)
  have hc := Nat.choose_pos hy.le
  have hc' := Nat.choose_pos (by omega : x-1≤y)
  have h5 := Nat.choose_succ_right_eq y (x-1)
  rw [Nat.sub_add_cancel hx.le] at h5
  have h6 := congrArg (fun z : ℕ => Real.log z) h5
  rw [tz_log_mul (Nat.mul_pos hc (Nat.factorial_pos _)) (Nat.factorial_pos _),
    tz_log_mul hc (Nat.factorial_pos _)] at h4
  rw [tz_log_mul hc h0,tz_log_mul hc' (by omega)] at h6
  unfold binEntropy
  apply abs_le.mpr
  constructor <;> linarith [tz_log_upper h0 (hy.le.trans hu),tz_log_upper hp hl,
    tz_log_upper (by omega : 0<y-(x-1)) hu',tz_log_upper hp hd']
