import D55
namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open AddChar ZMod

def heavy (A : Finset ℕ) (Y s : ℕ) (ε : ℝ) (P : ℕ) [NeZero P] :=
  (univ : Finset (ZMod P)).filter fun z => ε < (s:ℝ)*power A Y z^2

theorem heavy_size {H s : ℕ} {ε : ℝ} (he : 0 < ε)
    (hb : ∑ z : ZMod P, power A Y z^2 ≤ budget H) :
    ((heavy A Y s ε P).card:ℝ) ≤ s*budget H/ε := by
  rw [le_div_iff₀ he]
  have h := sum_le_sum (s := heavy A Y s ε P) fun _ hz => (mem_filter.mp hz).2.le
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)).trans hb)
    (by positivity))

def err (A : Finset ℕ) (Y : ℕ) (u : ZMod P) :=
  ∑ t : ZMod P, (counts A Y (t+u) - counts A Y t)^2

theorem difference_energy (A : Finset ℕ) (Y : ℕ) (u : ZMod P) :
    err A Y u = P * ∑ z : ZMod P, power A Y z^2 * ‖stdAddChar (z*u)-1‖^2 := by
  let f := fun z => coeff A Y z ^ 2 * (stdAddChar (z*u)-1)
  have h (t : ZMod P) : synth f t =
      (↑(counts A Y (t+u)-counts A Y t) : ℂ) := by
    rw [Complex.ofReal_sub,← sum_series,← sum_series,synth,synth,synth,← sum_sub_distrib]
    apply sum_congr rfl
    intro z _
    unfold f
    rw [mul_add z,map_add_eq_mul]
    ring
  have ht := parseval f
  simp only [h,Complex.norm_real,Real.norm_eq_abs,sq_abs] at ht
  rw [err,ht]
  simp only [f,power,norm_mul,norm_pow,mul_pow]

theorem phase_bound (z u : ZMod P) : ‖stdAddChar (z*u)-1‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by rw [AddChar.norm_apply,norm_one];norm_num)

theorem repeated (z u : ZMod P) (j : ℕ) :
    ‖stdAddChar (z*((j:ZMod P)*u))-1‖ ≤ j*‖stdAddChar (z*u)-1‖ := by
  induction j with
  | zero => simp [map_zero_eq_one]
  | succ j ih =>
    let x := stdAddChar (z*((j:ZMod P)*u))
    let y := stdAddChar (z*u)
    rw [Nat.cast_add_one,Nat.cast_add_one,add_mul,one_mul,mul_add z,map_add_eq_mul]
    change ‖x*y-1‖ ≤ ((j:ℝ)+1)*‖y-1‖
    rw [show x*y-1=x*(y-1)+(x-1) by ring]
    apply (norm_add_le ..).trans
    rw [norm_mul,show ‖x‖ = 1 from norm_apply ..,one_mul]
    change ‖x-1‖ ≤ (j:ℝ)*‖y-1‖ at ih
    linarith

end

end A239428.Spectrum
