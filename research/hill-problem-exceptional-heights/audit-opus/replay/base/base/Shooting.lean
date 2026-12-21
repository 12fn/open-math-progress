import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open Filter Real
open scoped Topology ContDiff
namespace HillShooting
noncomputable section

abbrev V := ℝ × ℝ

/-- Forbidden component of the shot in the moving basis, for either rotation. -/
def factor (q : ℕ) (v : ℝ → ℝ) (h : ℝ) : ℝ :=
  if Even q then cos ((q * π / 2) * v h) else sin ((q * π) * v h)

theorem simple {p q : ℕ} {h d : ℝ} {u w : ℝ → ℝ}
    (hq : 2 < q) (cop : p.Coprime q)
    (atp : q * u h = p) (off : ∀ z : ℤ, q * w h ≠ z)
    (du : HasDerivAt u d h) (hd : d ≠ 0) :
    factor q u h = 0 ∧ factor q w h ≠ 0 ∧
    ∃ s ≠ 0, HasDerivAt (factor q u) s h := by
  have qpos : 0 < q := by omega
  by_cases ev : Even q
  · have odd : Odd p := by
      by_contra bad
      have ep : Even p := Nat.not_odd_iff_even.mp bad
      have dvd := Nat.dvd_gcd (even_iff_two_dvd.mp ep) (even_iff_two_dvd.mp ev)
      rw [cop.gcd_eq_one] at dvd
      omega
    have vanish : cos ((q * π / 2) * u h) = 0 := by
      obtain ⟨j,rfl⟩ := odd
      apply cos_eq_zero_iff.mpr
      refine ⟨j,?_⟩
      push_cast at *
      linear_combination π / 2 * atp
    have nz : sin ((q * π / 2) * u h) ≠ 0 := by
      rcases cos_eq_zero_iff_sin_eq.mp vanish with a|a <;> rw [a] <;> norm_num
    unfold factor
    simp only [if_pos ev]
    refine ⟨vanish, ?_, _, ?_, (du.const_mul (q * π / 2)).cos⟩
    · intro hz
      obtain ⟨j,hj⟩ := cos_eq_zero_iff.mp hz
      apply off (2*j+1)
      push_cast
      apply mul_right_cancel₀ pi_ne_zero
      linear_combination 2 * hj
    · exact mul_ne_zero (neg_ne_zero.mpr nz) (mul_ne_zero (by positivity) hd)
  · have vanish : sin ((q * π) * u h) = 0 := by
      rw [mul_right_comm, atp, sin_nat_mul_pi]
    have nz : cos ((q * π) * u h) ≠ 0 := by
      rcases sin_eq_zero_iff_cos_eq.mp vanish with a|a <;> rw [a] <;> norm_num
    unfold factor
    simp only [if_neg ev]
    refine ⟨vanish, ?_, _, ?_, (du.const_mul (q * π)).sin⟩
    · intro hz
      obtain ⟨j,hj⟩ := sin_eq_zero_iff.mp hz
      apply off j
      apply mul_right_cancel₀ pi_ne_zero
      linear_combination -hj
    · exact mul_ne_zero nz (mul_ne_zero (by positivity) hd)

-- Invertibility argument adapted from base/General.lean.
theorem upper {L : V →L[ℝ] V} {b e : ℝ}
    (hb : b ≠ 0) (he : e ≠ 0)
    (hu : L (1,0) = (b,0)) (hv : (L (0,1)).2 = e) :
    L.IsInvertible := by
  have hk : L.toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x,y⟩ h
    change L (x,y) = 0 at h
    rw [show ((x,y) : V) = x • ((1,0) : V) + y • ((0,1) : V) by
          simp [Prod.smul_mk], map_add, map_smul, map_smul, hu] at h
    have h₂ := congrArg Prod.snd h
    simp [hv, he] at h₂
    subst y
    have h₁ := congrArg Prod.fst h
    simp [hb] at h₁
    simp [h₁]
  have hr : L.toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hk))
  exact ⟨ContinuousLinearEquiv.ofBijective L hk hr, rfl⟩

/-- Analytic solution of the divided shooting equations for either choice
of rotation and all three parity types. The height is the last coordinate. -/
theorem branch {p q : ℕ} {h d : ℝ} {u w : ℝ → ℝ}
    (hq : 2 < q) (cop : p.Coprime q)
    (atp : q * u h = p) (off : ∀ z : ℤ, q * w h ≠ z)
    (du : HasDerivAt u d h) (hd : d ≠ 0)
    (f : ℝ × V → V) (hf : ContDiffAt ℝ ω f (0,0,h))
    (edge : ∀ᶠ z in 𝓝 ((0,h) : V),
      f (0,z) = (z.1 * factor q w z.2, factor q u z.2)) :
    ∃ b : ℝ → V, b 0 = (0,h) ∧ ContDiffAt ℝ ω b 0 ∧
      (∀ᶠ e in 𝓝 (0:ℝ), f (e,b e) = 0) ∧
      (∀ᶠ z in 𝓝 ((0,0,h) : ℝ × V), f z = 0 ↔ b z.1 = z.2) := by
  obtain ⟨hz,nz,s,ns,ds⟩ := simple hq cop atp off du hd
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have df := (hf.differentiableAt hn).hasFDerivAt
  have kpath := (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) h)
  have hpath := (hasDerivAt_const h (0:ℝ)).prodMk (hasDerivAt_id' h)
  have dk : HasDerivAt (fun k => f (0,k,h)) (factor q w h,0) 0 := by
    have eq := kpath.continuousAt.eventually edge
    have der := ((hasDerivAt_id' (0:ℝ)).mul_const (factor q w h)).prodMk
      (hasDerivAt_const (0:ℝ) (factor q u h))
    rw [one_mul] at der
    exact der.congr_of_eventuallyEq eq
  have dh : HasDerivAt (fun t => (f (0,0,t)).2) s h := by
    have eq := hpath.continuousAt.eventually edge
    exact ds.congr_of_eventuallyEq (eq.mono fun t ht => congrArg Prod.snd ht)
  have inv : (fderiv ℝ f (0,0,h) ∘L ContinuousLinearMap.inr ℝ ℝ V).IsInvertible :=
    upper nz ns
      ((df.comp_hasDerivAt 0 ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk kpath)).unique dk)
      ((df.snd.comp_hasDerivAt (l := fun z => (f z).2) h
        ((hasDerivAt_const h (0:ℝ)).prodMk hpath)).unique dh)
  have h0 : f (0,0,h) = 0 := by
    rw [edge.self_of_nhds]
    simp [hz]
  refine ⟨hf.implicitFunction hn inv, hf.implicitFunction_apply_self hn inv,
    hf.contDiffAt_implicitFunction hn inv, ?_, ?_⟩
  · exact (hf.eventually_apply_implicitFunction hn inv).mono fun e he => he.trans h0
  · exact (hf.eventually_apply_eq_iff_implicitFunction hn inv).mono fun z hzz => by
      rw [← h0]
      exact hzz

end
end HillShooting
#print axioms HillShooting.simple
#print axioms HillShooting.branch
