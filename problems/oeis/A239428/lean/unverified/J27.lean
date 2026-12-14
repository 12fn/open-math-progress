import J26
namespace A239428.Cyclic
open OMA.S_oeis_a239428 Finset ZMod AddChar
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {L T : Finset ℕ} {a b m n k r d : ℕ}

open scoped Real

theorem chord (hl : P ≤ 64*n) (hu : 2*n ≤ P) :
    (1:ℝ)/16 ≤ ‖stdAddChar (n:ZMod P)-1‖ := by
  have hp : (0:ℝ) < P := by exact_mod_cast NeZero.pos P
  have h₁ : (P:ℝ) ≤ 64*n := by exact_mod_cast hl
  have h₂ : 2*(n:ℝ) ≤ P := by exact_mod_cast hu
  let t := 2*π*n/(P:ℝ)
  have he : stdAddChar (n:ZMod P) = Complex.exp (Complex.I*t) := by
    rw [← Int.cast_natCast (R:=ZMod P),stdAddChar_coe]
    unfold t
    push_cast
    congr 1
    ring
  rw [he,Complex.norm_exp_I_mul_ofReal_sub_one]
  have ht : t/2 ≤ π/2 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    unfold t
    rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left h₂ Real.pi_pos.le]
  have ht' := Real.mul_le_sin (by unfold t;positivity : 0 ≤ t/2) ht
  have hh : 2/π*(t/2) = 2*(n:ℝ)/P := by unfold t;field_simp
  rw [hh] at ht'
  have hr : (1:ℝ)/32 ≤ 2*(n:ℝ)/P := (le_div_iff₀ hp).mpr (by linarith)
  rw [Real.norm_eq_abs]
  exact le_trans (by linarith only [hr,ht']) (le_abs_self _)

theorem chord_step {x : ℕ} (z : ZMod P) (hl : P ≤ 64*(z.val*x)) (hu : 2*(z.val*x) ≤ P) :
    (1:ℝ)/16 ≤ ‖stdAddChar (z*(x:ZMod P))-1‖ := by
  simpa only [Nat.cast_mul,natCast_zmod_val] using chord hl hu

end
end A239428.Cyclic
