import W1
open OMA.S_oeis_a262954
namespace A262954.Weights
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open Moments (seen)
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b X Y Z M N : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

def price (N : ℕ) (t : ℝ) := max 0 (Real.log t - 0.02*Real.log N)

theorem long_upper (L : LocalWeights) (g₀ : Ready Y N) (ht : 0 < t)
    (hl : 1.01*Real.log N ≤ Real.log t) (hu : Real.log t ≤ 3*Real.log N)
    (hk : ∀ p ∈ primes N, p.Coprime k) (hh : |(H:ℝ)-t| ≤ 2) (a : ℕ) :
    price N t * tally L N a k H ≤ 3.75 * Real.log N * t * density L N := by
  have hz : 0 < Real.log N := by linarith [log_huge g₀.log]
  let x := 25*(Real.log t-0.01*Real.log N)/Real.log N
  have hx : 25 ≤ x := by unfold x; rw [le_div_iff₀ hz]; linarith
  have hx' : x ≤ 74.75 := by unfold x; rw [div_le_iff₀ hz]; linarith
  have hxx : x*Real.log N = 25*(Real.log t-0.01*Real.log N) := div_mul_cancel₀ _ hz.ne'
  have hc : Real.exp (Real.log t-0.006*Real.log N+0.006*Real.log N) ≤ t := by
    rw [sub_add_cancel,Real.exp_log ht]
  have h := control_tally L g₀ (h:=true) (x:=x)
    (by simpa [start] using hx) (by linarith only [hxx,hz,hu]) hc hk hh a
  rw [dir,if_pos rfl] at h
  have hv := mul_pos ht (density_pos L N)
  have hp : 0 < x := by linarith
  have h₁ : x * tally L N a k H ≤ 93.75 * t * density L N := by
    have he : x * (25 * profile true x / x + 0.01) = 25*profile true x + 0.01*x := by
      field_simp
    have h₂ := mul_le_mul_of_nonneg_left h hp.le
    have he' : x * (t * (25*profile true x / x + 0.01)*density L N) =
        (25*profile true x+0.01*x)*(t*density L N) := by rw [← he];ring
    rw [he'] at h₂
    linarith only [h₂,mul_le_mul_of_nonneg_right (slope hx hx') hv.le,
      mul_le_mul_of_nonneg_right hx' hv.le,hv]
  have hv' : 0 ≤ tally L N a k H := by
    unfold tally value
    exact sum_nonneg fun _ _ => prod_nonneg fun p hp =>
      sub_nonneg.mpr (L.le p (self_prime hp) _ (Nat.mod_lt _ (mem_primes.mp hp).1.pos))
  have h₂ : price N t ≤ x*Real.log N/25 := by
    rw [price,hxx,max_le_iff]
    constructor <;> linarith
  apply (mul_le_mul_of_nonneg_right h₂ hv').trans
  linarith only [mul_le_mul_of_nonneg_right h₁ hz.le]

end
end A262954.Weights
