import Lip
namespace A262954.Taper
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k : ℕ} {u v ε : ℝ}

def row (c M U R : ℕ) := ∑ d ∈ R.divisors, wt M U d * (chi c d:ℝ)

theorem wt_pair (hd : d ∣ R) (hr : 0<R) (U : ℕ) :
    wt R U d + wt R U (R/d) = 2 := by
  have hp := Nat.pos_of_dvd_of_pos hd hr
  have he := Nat.div_pos (Nat.le_of_dvd hr hd) hp
  have h₁ : (R:ℝ)/d = ↑(R/d:ℕ) := by
    rw [div_eq_iff (by positivity)]
    exact_mod_cast (Nat.div_mul_cancel hd).symm
  have h₂ : (R:ℝ)/↑(R/d:ℕ) = d := by
    rw [div_eq_iff (by positivity)]
    exact_mod_cast (Nat.mul_div_cancel' hd).symm
  rw [wt,wt,h₁,h₂,← neg_sub (↑(R/d:ℕ):ℝ) d,neg_div,clip_neg]
  ring

theorem row_exact (hm : R%8=1) (c U : ℕ) : row c R U R = sigma c R := by
  have hr : 0<R := by omega
  have he (d : ℕ) (hd : d ∈ R.divisors) : R/d ∈ R.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1,hr.ne'⟩
  have hv (d : ℕ) (hd : d ∈ R.divisors) : R/(R/d) = d :=
    Nat.div_div_self (Nat.mem_divisors.mp hd).1 hr.ne'
  have h : row c R U R = ∑ d ∈ R.divisors, wt R U (R/d) * (chi c d:ℝ) := by
    symm
    refine sum_bij' (fun d _ => R/d) (fun d _ => R/d) he he hv hv ?_
    intro d hd
    rw [Joint.complement_chi c hm (Nat.mem_divisors.mp hd).1]
  suffices row c R U R + row c R U R = 2*(sigma c R:ℝ) by linarith
  nth_rw 2 [h]
  rw [row,← sum_add_distrib,sigma,Int.cast_sum,mul_sum]
  exact sum_congr rfl fun d hd => by rw [← add_mul,wt_pair (Nat.mem_divisors.mp hd).1 hr]

theorem row_diff (ht : T^2 ≤ 2*R) (hm : R≤M) (hr : R%8=1)
    (hu : 0<U) (hv : U≤T) (c : ℕ) :
    |row c M U R - sigma c R| ≤ R.divisors.card*(4*(↑(M-R:ℕ):ℝ)/(U*T)) := by
  rw [← row_exact hr c U,row,row,← sum_sub_distrib,← nsmul_eq_mul,← sum_const]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun d hd => ?_)
  rw [← sub_mul,abs_mul,show |(chi c d:ℝ)|=1 by unfold chi; split <;> norm_num,mul_one]
  exact wt_diff ht hm hu hv (Nat.pos_of_mem_divisors hd)

def cost (H V T U : ℕ) : ℝ := 32*(2*(H:ℝ))^4*V/(U*T)

theorem row_le (hn : 2*(2*H)^4≤n) (ht : T^2 ≤ 8*n+1)
    (hu : 0<U) (hv : U≤T) (hV : ∀ r ≤ 8*n+1, (Nat.divisors r).card ≤ V)
    (hi : i<H) (c : ℕ) :
    row c (8*n+1) U (Sift.residual n i) ≤ sigma c (Sift.residual n i) + cost H V T U := by
  have he := Nat.pow_le_pow_left (show phase n+2*i ≤ 2*H by unfold phase; split <;> omega) 4
  have hd : 8*n+1-Sift.residual n i ≤ 8*(2*H)^4 := by unfold Sift.residual;omega
  have ha : Sift.residual n i ≤ 8*n+1 := by unfold Sift.residual;omega
  have hb : T^2 ≤ 2*Sift.residual n i := by omega
  have hh := row_diff hb ha (by unfold Sift.residual;omega) hu hv c
  rw [add_comm _ (cost H V T U),← sub_le_iff_le_add]
  apply (le_abs_self _).trans (hh.trans _)
  have hx := hV _ ha
  unfold cost
  rw [show 32*(2*(H:ℝ))^4*V/(U*T) = V*(4*↑(8*(2*H)^4:ℕ)/(U*T)) by push_cast; ring]
  gcongr

end
end A262954.Taper
