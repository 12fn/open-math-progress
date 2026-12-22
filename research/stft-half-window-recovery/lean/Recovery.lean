import Mathlib.Tactic.Linarith
import Kernel
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.Ring

open Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace ST
abbrev Signal := Idx → ℂ
abbrev Mat := Matrix Idx Idx ℂ
def lift (x : Signal) := vecMulVec x (star x)
def x₀ : Signal := fun i => center i
def Δ : Mat := of fun i j => (H i j : ℂ) / 100000
def alternative (y : Signal) := lift y + Δ

theorem definite : (alternative x₀).PosDef := by
  let A : Mat := of fun i j => (U i j : ℂ)
  let d : Idx → ℂ := fun i => D i
  have hD : (diagonal d).PosSemidef :=
    PosSemidef.diagonal fun i => (Int.cast_pos.mpr (ds i)).le
  have hC : (0 : ℂ) < C := Int.cast_pos.mpr cs
  have hs : (0 : ℂ) < 100000 := by norm_num
  have hp : (0 : ℂ) < 500 := by norm_num
  have eq : alternative x₀ = (100000 : ℂ)⁻¹ •
      ((500 : ℂ) • (1 : Mat) + (C : ℂ)⁻¹ • (A * diagonal d * Aᴴ)) := by
    ext i j
    have g := congrArg (fun z : ℤ => (z : ℂ)) (gram i j)
    rw [total_eq] at g
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_ite, Int.cast_zero,
      Int.cast_ofNat, Int.cast_sum] at g
    simp only [alternative, lift, x₀, Δ, Matrix.add_apply, vecMulVec_apply, Pi.star_apply,
      star_intCast, of_apply, Matrix.smul_apply, smul_eq_mul, one_apply]
    rw [mul_apply]
    simp only [mul_diagonal, star_intCast, of_apply,
      conjTranspose_apply, A, d]
    rw [← g, inv_mul_cancel_left₀ hC.ne']
    split <;> ring
  rw [eq]
  exact ((PosDef.one.smul hp).add_posSemidef
    ((hD.mul_mul_conjTranspose_same A).smul (inv_pos.mpr hC).le)).smul (inv_pos.mpr hs)

theorem same_trace (y : Signal) : (alternative y).trace = (lift y).trace := by
  have t := tr
  rw [total_eq] at t
  have h : Δ.trace = 0 := by
    simp only [trace, diag_apply, Δ, of_apply, div_eq_mul_inv, ← Finset.sum_mul, ← Int.cast_sum, t,
      Int.cast_zero, zero_mul]
  rw [alternative, trace_add, h, add_zero]

theorem different (y : Signal) : alternative y ≠ lift y := by
  intro he
  have h : Δ = 0 := add_left_cancel (he.trans (add_zero _).symm)
  have he' := congrArg (fun B : Mat => B 1 1) h
  simp [Δ, changed] at he'

def observe (B : Mat) (r : Fin 6) (f : Fin 31 → ℂ) : ℂ :=
  ∑ i, ∑ j, if window r i && window r j then B i j * f (lag i j) else 0

theorem invisible (r : Fin 6) (f : Fin 31 → ℂ) : observe Δ r f = 0 := by
  have h (d : Fin 31) : (∑ i, ∑ j, (coeff r d i j : ℂ) * (f d / 100000)) = 0 := by
    have t := kernel r d
    simp only [total_eq] at t
    simp only [← Finset.sum_mul, ← Int.cast_sum, t, Int.cast_zero, zero_mul]
  calc
    _ = ∑ i, ∑ j, ∑ d, (coeff r d i j : ℂ) * (f d / 100000) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases a : (window r i && window r j) = true
      · simp [coeff, a, Δ, ite_mul]
        ring
      · simp only [coeff, a, Bool.false_and, Bool.false_eq_true, if_false, Int.cast_zero,
          zero_mul, Finset.sum_const_zero]
    _ = 0 := by
      simp_rw [show ∀ i, (∑ j, ∑ d, (coeff r d i j : ℂ) * (f d / 100000)) =
        ∑ d, ∑ j, (coeff r d i j : ℂ) * (f d / 100000) from fun i => Finset.sum_comm]
      rw [Finset.sum_comm]
      simp [h]

theorem same_data (y : Signal) (r : Fin 6) (f : Fin 31 → ℂ) :
    observe (alternative y) r f = observe (lift y) r f := by
  have eq : observe (alternative y) r f = observe (lift y) r f + observe Δ r f := by
    simp only [observe, alternative, Matrix.add_apply, add_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp
  rw [eq, invisible, add_zero]

def Q (y v : Signal) : ℂ := star v ⬝ᵥ (alternative y *ᵥ v)

theorem herm (y : Signal) : (alternative y).IsHermitian := by
  have a (x : Signal) : (lift x).IsHermitian :=
    (posSemidef_vecMulVec_self_star x).isHermitian
  have h := definite.isHermitian.sub (a x₀)
  unfold alternative at h
  rw [add_sub_cancel_left] at h
  exact (a y).add h

theorem pos_of_re (y v : Signal) (h : 0 < (Q y v).re) : 0 < Q y v := by
  have hs : Q y v = star (Q y v) := by
    unfold Q
    conv => lhs; rw [Matrix.star_dotProduct, star_mulVec, (herm y).eq]
    rw [dotProduct_mulVec]
  refine Complex.pos_iff.mpr ⟨h, ?_⟩
  have t := congrArg Complex.im hs
  simp only [Complex.star_def, Complex.conj_im] at t
  linarith

theorem nearby : ∀ᶠ y in 𝓝 x₀, (alternative y).PosDef := by
  have uniform : ∀ᶠ y in 𝓝 x₀, ∀ v ∈ Metric.sphere (0 : Signal) 1, 0 < (Q y v).re := by
    apply (isCompact_sphere (0 : Signal) 1).eventually_forall_of_forall_eventually
    intro v hv
    have ne : v ≠ 0 := by
      intro h
      simp [h] at hv
    have h : 0 < (Q x₀ v).re := (Complex.pos_iff.mp (definite.dotProduct_mulVec_pos ne)).1
    have ct : Continuous (fun p : Signal × Signal => (Q p.1 p.2).re) := by
      simp only [Q, dotProduct, mulVec, alternative, lift, Matrix.add_apply, vecMulVec_apply,
        Pi.star_apply]
      fun_prop
    exact (isOpen_lt continuous_const ct).eventually_mem h
  filter_upwards [uniform] with y hy
  refine posDef_iff_dotProduct_mulVec.mpr ⟨herm y, ?_⟩
  intro v hv
  let t : ℂ := ↑‖v‖
  have ht : ‖t‖ = ‖v‖ := by simp [t]
  have nt : t ≠ 0 := norm_ne_zero_iff.mp (ht.symm ▸ norm_ne_zero_iff.mpr hv)
  let z := t⁻¹ • v
  have hz : z ∈ Metric.sphere (0 : Signal) 1 := by
    simp [z, norm_smul, ht, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hp := pos_of_re y z (hy z hz)
  have he : Q y v = star t * (t * Q y z) := by
    conv => lhs; rw [show v = t • z from (smul_inv_smul₀ nt v).symm]
    rw [Q, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul]
    rfl
  have ht' : 0 < t := Complex.pos_iff.mpr ⟨norm_pos_iff.mpr hv, rfl⟩
  change 0 < Q y v
  rw [he]
  exact mul_pos (by simpa [t, Complex.star_def] using ht') (mul_pos ht' hp)

def Nonvanishing (y : Signal) := ∀ i, y i ≠ 0
def Feasible (bins : Idx → Fin 31 → ℂ) (y : Signal) (B : Mat) : Prop :=
  B.PosSemidef ∧ ∀ (r : Fin 6) (m : Idx), observe B r (bins m) = observe (lift y) r (bins m)
def Minimizes (bins : Idx → Fin 31 → ℂ) (y : Signal) (B : Mat) : Prop :=
  Feasible bins y B ∧ ∀ A, Feasible bins y A → B.trace.re ≤ A.trace.re
def Recovers (bins : Idx → Fin 31 → ℂ) (y : Signal) : Prop :=
  Minimizes bins y (lift y) ∧ ∀ A, Minimizes bins y A → A = lift y

theorem failure (y : Signal) (h : (alternative y).PosDef)
    (bins : Idx → Fin 31 → ℂ) : ¬ Recovers bins y := by
  rintro ⟨hmin, huniq⟩
  apply different y
  apply huniq
  refine ⟨⟨h.posSemidef, fun r m => same_data y r (bins m)⟩, ?_⟩
  rw [same_trace]
  exact hmin.2

theorem open_failure : ∃ S : Set Signal, IsOpen S ∧ x₀ ∈ S ∧ ∀ y ∈ S,
    Nonvanishing y ∧ (alternative y).PosDef ∧ ∀ bins, ¬ Recovers bins y := by
  have hn : ∀ᶠ y in 𝓝 x₀, Nonvanishing y := by
    unfold Nonvanishing
    apply eventually_all.mpr
    intro i
    have a : x₀ i ≠ 0 := Int.cast_ne_zero.mpr (nonzero i)
    exact (continuous_apply i).continuousAt.eventually_ne a
  obtain ⟨s, hs, ho, hx⟩ := mem_nhds_iff.mp (hn.and nearby)
  exact ⟨s, ho, hx, fun y hy => ⟨(hs hy).1, (hs hy).2, failure y (hs hy).2⟩⟩
end ST
#print axioms ST.open_failure
