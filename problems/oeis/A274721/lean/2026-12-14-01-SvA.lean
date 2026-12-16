import Check5
namespace OMA.A274721.Split
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n e i h d R : ℕ}

theorem cn (x : ℂ) : conj x * x = (↑(‖x‖^2):ℂ) := by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem gram (a b c d : ℂ) :
    (‖a‖^2+‖c‖^2)*(‖b‖^2+‖d‖^2) - ‖conj a*b+conj c*d‖^2 =
    ‖a*d-b*c‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_add,← cn,
    map_sub,map_add,map_mul,starRingEnd_self_apply]
  ring

theorem eigen {x y : ℝ} (z : ℂ) (h0 : 0 ≤ y) (hy : y < 1)
    (he : x*y-‖z‖^2 = 1) (ht : x+y ≤ 5/2) :
    ∃ L : ℝ, 1 ≤ L ∧ L ≤ 2 ∧ (L-y)*(L-x) = ‖z‖^2 ∧ x+y = L+L⁻¹ := by
  have h : 2 ≤ x+y := by
    by_contra! hh
    nlinarith [mul_nonneg (show 0 ≤ y by linarith) (show 0 ≤ 2-x-y by linarith)]
  let s := Real.sqrt ((x+y)^2-4)
  have hs : s^2 = (x+y)^2-4 := Real.sq_sqrt (by nlinarith)
  have hp : 0 ≤ s := Real.sqrt_nonneg _
  have up : s ≤ 3/2 := by nlinarith
  let L := (x+y+s)/2
  have hl : 1 ≤ L := by unfold L; linarith
  refine ⟨L,hl,by unfold L; linarith,?_,?_⟩
  · unfold L; nlinarith
  · have hn : L ≠ 0 := by linarith
    have eq : (x+y-L)*L = 1 := by unfold L; nlinarith
    rw [← sub_eq_iff_eq_add']
    field_simp
    exact (mul_comm _ _).trans eq

theorem shear {a b : ℂ} (hu : ‖a‖^2+‖b‖^2 = 1) (hb : ‖b‖ ≤ 1/136) (hb' : b ≠ 0) :
    let u := (96:ℂ)*b
    let v := b/96
    ‖a‖^2+‖v‖^2 < 1 ∧
    ‖u‖^2+‖a‖^2+(‖a‖^2+‖v‖^2) ≤ 5/2 := by
  dsimp
  rw [norm_mul,norm_div,Complex.norm_ofNat]
  have ht := norm_pos_iff.mpr hb'
  constructor <;> nlinarith

end
end OMA.A274721.Split
