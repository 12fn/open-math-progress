import Fourier
open Matrix MeasureTheory
open scoped ComplexOrder
noncomputable section
namespace ST

-- Windowed conjugate DFT column, with m.val + 1 indexing bins 1 through 16.
def g (r : Fin 6) (m : Idx) : Signal :=
  fun i => if window r i then (ζ ^ i.val) ^ (m.val + 1) else 0
def stft (y : Signal) (r : Fin 6) (m : Idx) := star (g r m) ⬝ᵥ y
def data (B : Mat) (r : Fin 6) (m : Idx) := (lift (g r m) * B).trace

theorem unit_phase : star ζ = ζ⁻¹ := by
  simp only [ζ, Complex.star_def, ← Complex.exp_conj, map_div₀, map_mul, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I, map_natCast, mul_neg, neg_div, Complex.exp_neg]

theorem phase (i j : Idx) :
    ζ ^ ((lag i j).val + 1) = (ζ ^ i.val)⁻¹ * ζ ^ j.val := by
  have hn : ζ ≠ 0 := Complex.exp_ne_zero _
  apply mul_left_cancel₀ (pow_ne_zero i.val hn)
  rw [mul_inv_cancel_left₀ (pow_ne_zero i.val hn), ← pow_add]
  have he : i.val + ((lag i j).val + 1) = 16 + j.val := by simp only [lag]; omega
  rw [he, pow_add, primitive.pow_eq_one, one_mul]

theorem expansion (B : Mat) (r : Fin 6) (m : Idx) :
    data B r m = observe B r (fourier m) := by
  unfold data
  rw [trace_mul_comm]
  simp only [trace, diag_apply, mul_apply, lift, vecMulVec_apply, Pi.star_apply, observe]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : window r i = true <;> by_cases hj : window r j = true <;>
    simp [g, hi, hj, fourier, phase, star_pow, unit_phase, mul_pow, inv_pow]
  left
  ring

theorem intensity (y : Signal) (r : Fin 6) (m : Idx) :
    data (lift y) r m = (↑(‖stft y r m‖ ^ 2) : ℂ) := by
  rw [data, lift, lift, mul_vecMulVec, trace_vecMulVec, vecMulVec_mulVec, smul_dotProduct,
    stft, Complex.sq_norm, ← Complex.mul_conj]
  change (g r m ⬝ᵥ star y) * (star (g r m) ⬝ᵥ y) = _
  rw [mul_comm, dotProduct_comm (g r m)]
  congr 1
  exact Matrix.star_dotProduct y (g r m)

theorem paper_feasible (y : Signal) (B : Mat) :
    Feasible fourier y B ↔ B.PosSemidef ∧ ∀ r m, data B r m = (↑(‖stft y r m‖ ^ 2) : ℂ) := by
  simp_rw [← intensity, expansion]
  rfl
end ST
#print axioms ST.paper_feasible
