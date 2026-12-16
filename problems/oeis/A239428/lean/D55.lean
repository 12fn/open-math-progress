import D54
namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


def budget (H : ℕ) := 60*(scale (H+48))^2

theorem budget_pos (H : ℕ) : 0 < budget H := by
  have := scale_pos (H+48)
  unfold budget
  positivity

theorem power_nonneg (A : Finset ℕ) (Y : ℕ) (z : ZMod P) : 0 ≤ power A Y z := sq_nonneg _

theorem corr_norm (A : Finset ℕ) (Y : ℕ) (t : ZMod P) :
    ‖synth (fun z => (power A Y z:ℂ)) t‖ = corr A Y t := by
  rw [corr_series,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  unfold corr
  positivity

theorem norm_sum (A : Finset ℕ) (Y : ℕ) (t : ZMod P) :
    ‖synth (fun z => coeff A Y z ^ 2) t‖ = counts A Y t := by
  rw [sum_series,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  unfold counts
  positivity

theorem power_mass {H : ℕ} (g : Gate A N Y v) (hp : P=5*N) (hv : v ≤ H)
    (hy : H+48 ≤ Y) (hn : Y^160 ≤ N) (hs : ((H:ℝ)+1)*log Y^(4*2) ≤ N) :
    ∑ z : ZMod P, power A Y z ^ 2 ≤ budget H := by
  have h := moment (P := P) (K := H+48) (r := 2) g hp (by omega) hy hn (by omega)
    (by omega) ((mul_le_mul_of_nonneg_right
      (show (v:ℝ)+1 ≤ H+1 by exact_mod_cast Nat.succ_le_succ hv) (by positivity)).trans hs)
  have he := parseval (fun z : ZMod P => (power A Y z:ℂ))
  simp only [corr_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (power_nonneg ..)] at he
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < P by exact_mod_cast NeZero.pos P)
  rw [← he,budget]
  linarith only [h]

theorem counts_sq (A : Finset ℕ) (Y : ℕ) :
    ∑ t : ZMod P, counts A Y t ^ 2 = P*∑ z : ZMod P, power A Y z^2 := by
  have he := parseval (fun z : ZMod P => coeff A Y z ^ 2)
  simp only [norm_sum A Y,norm_pow] at he
  exact he

theorem small_mass {s : ℕ} {ε : ℝ} (he : 0 < ε)
    (hg : 60*scale K^(2*s) < s.factorial*ε^s)
    (g : Gate A N Y v) (hp : P=5*N)
    (hk : 8 ≤ K) (hy : K ≤ Y) (hn : Y^160 ≤ N) (hv : v ≤ K)
    (hr : 24*(2*s) ≤ K) (hs : ((v:ℝ)+1)*(log Y)^(4*(2*s)) ≤ N) :
    ∑ z ∈ (univ : Finset (ZMod P)).filter (fun z => (s:ℝ)*power A Y z^2 ≤ ε),
      power A Y z ^ 2 < 2*ε := by
  let u := fun z : ZMod P => if (s:ℝ)*power A Y z^2 ≤ ε then power A Y z^2 else 0
  by_contra! h
  rw [sum_filter] at h
  have hu (z) : 0 ≤ u z := by unfold u;split <;> positivity
  have hl (z) : u z ≤ power A Y z^2 := by unfold u; split <;> first | exact le_rfl | positivity
  have ht (z) : (s:ℝ)*u z ≤ ε := by unfold u;split <;> simp_all only [mul_zero,he.le]
  have hh := lower_moment (power_nonneg A Y) hu hl he h ht
  simp_rw [corr_norm] at hh
  have hv' := hh.trans (moment g hp hk hy hn hv hr hs)
  have hP : (0:ℝ)<P := by exact_mod_cast NeZero.pos P
  linarith only [hv',mul_lt_mul_of_pos_left hg hP]

end

end A239428.Spectrum
