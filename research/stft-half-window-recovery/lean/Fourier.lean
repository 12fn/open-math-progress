import Recovery
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.MeasureTheory.Measure.OpenPos

open Matrix MeasureTheory
open scoped ComplexOrder
noncomputable section
namespace ST
def ζ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / (↑(16 : ℕ) : ℂ))
theorem primitive : IsPrimitiveRoot ζ 16 := Complex.isPrimitiveRoot_exp 16 (by decide)
def fourier (m : Idx) (d : Fin 31) : ℂ := (ζ ^ (d.val + 1)) ^ (m.val + 1)

theorem orthogonal (i j : Idx) :
    (∑ m, fourier m (lag i j)) = if i = j then (16 : ℂ) else 0 := by
  let k := (lag i j).val + 1
  change (∑ m : Idx, (ζ ^ k) ^ (m.val + 1)) = _
  split
  next he =>
    have hk : k = 16 := by simp only [k, lag, he]; omega
    simp [hk, primitive.pow_eq_one, Idx]
  next he =>
    have hne : ζ ^ k ≠ 1 := by
      rw [Ne, primitive.pow_eq_one_iff_dvd]
      have hv : ∀ a b : Idx, 16 ∣ (lag a b).val + 1 → a = b := by decide +kernel
      exact fun e => he (hv i j e)
    have hp : (ζ ^ k) ^ 16 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, primitive.pow_eq_one, one_pow]
    have hg := geom_sum_mul (ζ ^ k) 16
    rw [hp, sub_self] at hg
    have hz := (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hne)
    simp_rw [pow_succ (ζ ^ k)]
    rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun n => (ζ ^ k)^n), hz, zero_mul]

theorem section_sum (B : Mat) (r : Fin 6) :
    (∑ m, observe B r (fourier m)) =
      ∑ i, if window r i then B i i * 16 else 0 := by
  unfold observe
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_irrel, ← Finset.mul_sum, orthogonal, Finset.sum_const_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hn
    simp [Ne.symm hn]
  · simp

theorem twice (i : Idx) : (∑ r, if window r i then (1 : ℂ) else 0) = 2 := by
  have h : ∀ j, total 6 (fun r => if window r j then 1 else 0) = 2 := by decide +kernel
  have a := congrArg (fun z : ℤ => (z : ℂ)) (h i)
  simpa only [total_eq, Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat] using a

theorem all_sum (B : Mat) : (∑ r, ∑ m, observe B r (fourier m)) = B.trace * 32 := by
  simp_rw [section_sum]
  rw [Finset.sum_comm, trace, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (∑ r, if window r i then (1 : ℂ) else 0) * (B i i * 16) := by
      rw [Finset.sum_mul]
      simp [ite_mul]
    _ = _ := by rw [twice, diag_apply]; ring

theorem fixed_trace {B : Mat} {y : Signal} (h : Feasible fourier y B) :
    B.trace = (lift y).trace := by
  apply mul_right_cancel₀ (show (32 : ℂ) ≠ 0 by norm_num)
  rw [← all_sum, ← all_sum]
  simp_rw [h.2]

theorem optimal {B : Mat} {y : Signal} (h : Feasible fourier y B) :
    Minimizes fourier y B :=
  ⟨h, fun _ ha => by rw [fixed_trace h, fixed_trace ha]⟩

theorem two_optima : ∃ S : Set Signal, IsOpen S ∧ x₀ ∈ S ∧ ∀ y ∈ S,
    Nonvanishing y ∧ Minimizes fourier y (lift y) ∧
    Minimizes fourier y (alternative y) ∧ alternative y ≠ lift y ∧
    (alternative y).PosDef := by
  obtain ⟨s, ho, hx, h⟩ := open_failure
  refine ⟨s, ho, hx, fun y hy => ?_⟩
  obtain ⟨hn, hp, _⟩ := h y hy
  exact ⟨hn, optimal ⟨posSemidef_vecMulVec_self_star y, fun _ _ => rfl⟩,
    optimal ⟨hp.posSemidef, fun r m => same_data y r (fourier m)⟩, different y, hp⟩

theorem not_ae [MeasurableSpace Signal] (μ : Measure Signal) [μ.IsOpenPosMeasure] :
    ¬ (∀ᵐ y ∂μ, Nonvanishing y → Recovers fourier y) := by
  obtain ⟨s, ho, hx, h⟩ := open_failure
  intro he
  have hl := measure_mono (μ := μ) (show s ⊆ {y | ¬ (Nonvanishing y → Recovers fourier y)}
    from fun y hy hr => (h y hy).2.2 fourier (hr (h y hy).1))
  exact (ho.measure_ne_zero μ ⟨x₀, hx⟩) (le_zero_iff.mp (hl.trans_eq (ae_iff.mp he)))
end ST
#print axioms ST.two_optima
#print axioms ST.not_ae
