import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Analysis.Calculus.Deriv.Add

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.RingTheory.RootsOfUnity.Complex

/- General return counts for the Hill shooting argument.
   Adapted from base/lean/Branch.lean. See FORMAL.md for hypotheses. -/
open Filter Function Real
open scoped Topology ContDiff
namespace HillGeneral
noncomputable section

/-- Row operation on the divided equation. -/
def changeRows (b d : ℝ) (v : ℝ × ℝ) := (v.1, d*v.1-b*v.2)

theorem row_zero {b d : ℝ} (hb : b ≠ 0) (v : ℝ × ℝ) :
    changeRows b d v = 0 ↔ v = 0 := by
  simp [changeRows, Prod.ext_iff]
  intro hv
  simp [hv,hb]

theorem edge_rows (a b c d k : ℝ) :
    changeRows b d (a+b*k,c+d*k) = (a+b*k,a*d-b*c) := by
  unfold changeRows
  dsimp
  congr 1
  ring

abbrev V := ℝ × ℝ

/-- Simple resonance in a certified interval. -/
theorem unique_height (s : ℝ → ℝ) (l r c : ℝ) (lr : l < r)
    (cont : ContinuousOn s (Set.Icc l r))
    (neg : ∀ h ∈ Set.Icc l r, deriv s h < 0)
    (left : c < s l) (right : s r < c) :
    ∃! h, h ∈ Set.Icc l r ∧ s h = c := by
  obtain ⟨x,hx,eq⟩ := intermediate_value_Icc' lr.le cont
    (show c ∈ Set.Icc (s r) (s l) from ⟨right.le,left.le⟩)
  have mono := strictAntiOn_of_deriv_neg (convex_Icc l r) cont
    (fun z hz => neg z (interior_subset hz))
  exact ⟨x,⟨hx,eq⟩,fun y hy => mono.injOn hy.1 hx (hy.2.trans eq.symm)⟩

/-- Use the chosen symmetry space first in block coordinates. -/
def reflect (z : V × V) : V × V := (z.1,-z.2)

/-- A resonant vector in the two slope lines cannot lose its b component. -/
theorem position_projection (x y c d k l : ℝ)
    (line₁ : d = k*x) (line₂ : c = l*y)
    (nz : ((x,y),(c,d)) ≠ (0 : V × V)) : (x,y) ≠ (0 : V) := by
  intro h
  have hx : x = 0 := congrArg Prod.fst h
  have hy : y = 0 := congrArg Prod.snd h
  apply nz
  simp [hx,hy,line₁,line₂]

/-- A simultaneous punctured amplitude neighborhood for all hits. -/
theorem clears {q : ℕ} (b : Fin q → ℝ → V) (w : Fin q → V)
    (vertical : ∀ i, b i 0 = 0) (variation : ∀ i, HasDerivAt (b i) (w i) 0)
    (nz : ∀ i, w i ≠ 0) :
    ∀ᶠ e in 𝓝[≠] (0 : ℝ), ∀ i, b i e ≠ 0 := by
  apply eventually_all.mpr
  intro i
  filter_upwards [((variation i).tendsto_slope.eventually_ne (nz i))] with e he
  intro eq
  apply he
  simp [slope_def_module, eq, vertical]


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

/-- Analytic IFT at zero amplitude, after division and row change. -/
theorem branch
    (f : ℝ × V → V) (a b s t : ℝ → ℝ) (k h ds dt : ℝ)
    (hf : ContDiffAt ℝ ω f (0,k,h))
    (edge : ∀ᶠ u in 𝓝 h, ∀ v : ℝ,
      f (0,v,u) = (a u + b u*v,s u*t u))
    (hker : a h + b h*k = 0) (hb : b h ≠ 0)
    (hs : HasDerivAt s ds h) (ht : HasDerivAt t dt h)
    (hc : s h = 0) (htc : t h ≠ 0) (hd : ds ≠ 0) :
    ∃ p : ℝ → V, p 0 = (k,h) ∧ ContDiffAt ℝ ω p 0 ∧
      (∀ᶠ x in 𝓝 (0:ℝ), f (x,p x) = 0) ∧
      (∀ᶠ q in 𝓝 ((0,k,h) : ℝ × V), f q = 0 ↔ p q.1 = q.2) := by
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have hf' := (hf.differentiableAt hn).hasFDerivAt
  have first := (hasDerivAt_const k (0:ℝ)).prodMk
    ((hasDerivAt_id' k).prodMk (hasDerivAt_const k h))
  have second := (hasDerivAt_const h (0:ℝ)).prodMk
    ((hasDerivAt_const h k).prodMk (hasDerivAt_id' h))
  have h₁ : HasDerivAt (fun v => f (0,v,h)) (b h,0) k := by
    have eq : (fun v => f (0,v,h)) =
        fun v => (a h + b h*v,s h*t h) := funext edge.self_of_nhds
    rw [eq]
    simpa using ((hasDerivAt_const k (a h)).add ((hasDerivAt_id' k).const_mul (b h))).prodMk
      (hasDerivAt_const k (s h*t h))
  have h₂ : HasDerivAt (fun u => (f (0,k,u)).2) (ds*t h) h := by
    have w := hs.mul ht
    convert! w.congr_of_eventuallyEq (f₁ := fun u => (f (0,k,u)).2)
      (edge.mono fun u hu => congrArg Prod.snd (hu k)) using 1
    rw [hc]
    ring
  have cross : ds*t h ≠ 0 := mul_ne_zero hd htc
  have inv : (fderiv ℝ f (0,k,h) ∘L ContinuousLinearMap.inr ℝ ℝ V).IsInvertible :=
    upper hb cross ((hf'.comp_hasDerivAt k first).unique h₁)
      ((hf'.snd.comp_hasDerivAt (l := fun z => (f z).2) h second).unique h₂)
  have h0 : f (0,k,h) = 0 := by
    rw [edge.self_of_nhds k, hker, hc]
    simp
  refine ⟨hf.implicitFunction hn inv,hf.implicitFunction_apply_self hn inv,
    hf.contDiffAt_implicitFunction hn inv,?_,?_⟩
  · exact (hf.eventually_apply_implicitFunction hn inv).mono fun x hx => hx.trans h0
  · exact (hf.eventually_apply_eq_iff_implicitFunction hn inv).mono fun q hq => by
      rw [← h0]
      exact hq

/-- The projected iterate on one eigenline of the diagonal block. -/
theorem project_cos (U : (V × V) →ₗ[ℝ] (V × V))
    (rev : ∀ z, U (reflect (U z)) = reflect z) (x : V) (θ : ℝ)
    (eigen : (U (x,0)).1 = cos θ • x) (m : ℕ) :
    (U^[m] (x,0)).1 = cos (m*θ) • x := by
  have e : U (x,0) + reflect (U (x,0)) = (2*cos θ) • ((x,0) : V × V) := by
    ext <;> simp [reflect, eigen, two_mul, add_smul]
  have recu (j : ℕ) : U^[j+2] (x,0) + U^[j] (x,0) =
      (2*cos θ) • U^[j+1] (x,0) := by
    induction j with
    | zero =>
      have ee := congrArg U e
      rw [map_add, rev, map_smul, show reflect (x,0) = (x,0) by simp [reflect]] at ee
      exact ee
    | succ j ih =>
      have ee := congrArg U ih
      rw [map_add, map_smul] at ee
      rw [iterate_succ_apply' U (j+2), iterate_succ_apply' U j,
          iterate_succ_apply' U (j+1)]
      rw [iterate_succ_apply' U (j+1)] at ee
      exact ee
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using eigen
  | more j ih ih' =>
    have h := congrArg Prod.fst (recu j)
    rw [Prod.fst_add, Prod.smul_fst, ih, ih', smul_smul] at h
    apply add_right_cancel (b := cos ((j:ℝ)*θ) • x)
    rw [h, ← add_smul]
    congr 1
    push_cast
    rw [show ((j:ℝ)+2)*θ = ((j:ℝ)+1)*θ+θ by ring,
        show (j:ℝ)*θ = ((j:ℝ)+1)*θ-θ by ring, cos_add, cos_sub]
    ring

/-- The simple zero test for the two factors of the determinant. -/
theorem modes {u v : ℝ → ℝ} {h d : ℝ} {n p : ℕ}
    (hn : 0 < n) (hp : Odd p)
    (du : HasDerivAt u d h) (hd : d ≠ 0)
    (atp : (4*n:ℝ) * u h = p)
    (off : ∀ z : ℤ, (4*n:ℝ) * v h ≠ z) :
    let A := fun x => cos ((n:ℝ)*(2*π)*u x)
    A h = 0 ∧ cos ((n:ℝ)*(2*π)*v h) ≠ 0 ∧
    ∃ w ≠ 0, HasDerivAt A w h := by
  dsimp only
  have vanish : cos ((n:ℝ)*(2*π)*u h) = 0 := by
    obtain ⟨j,rfl⟩ := hp
    apply cos_eq_zero_iff.mpr
    refine ⟨j,?_⟩
    push_cast at *
    linear_combination π / 2 * atp
  refine ⟨vanish, ?_, _, ?_, (du.const_mul ((n:ℝ)*(2*π))).cos⟩
  · intro hz
    obtain ⟨j,hj⟩ := cos_eq_zero_iff.mp hz
    apply off (2*j+1)
    push_cast
    apply mul_right_cancel₀ pi_ne_zero
    linear_combination 2 * hj
  · have hs : sin ((n:ℝ)*(2*π)*u h) ≠ 0 := by
      rcases cos_eq_zero_iff_sin_eq.mp vanish with h|h <;> rw [h] <;> norm_num
    exact mul_ne_zero (neg_ne_zero.mpr hs) (mul_ne_zero (by positivity) hd)

/-- Reversibility of the local n-th iterate at the two endpoints. -/
theorem close {α : Type*} (P R Z : α → α) (x : α) (n : ℕ)
    (start : R x = x) (finish : R (P^[n] x) = Z (P^[n] x))
    (rev : P^[n] (R (P^[n] x)) = R x)
    (symm : P^[n] (Z (P^[n] x)) = Z (P^[n] (P^[n] x)))
    (symm' : P^[2*n] (Z x) = Z (P^[2*n] x))
    (sq : ∀ y, Z (Z y) = y) :
    P^[2*n] x = Z x ∧ IsPeriodicPt P (4*n) x := by
  have h : Z (P^[2*n] x) = x := by
    rw [two_mul, iterate_add_apply, ← symm, ← finish, rev, start]
  have half := (sq (P^[2*n] x)).symm.trans (congrArg Z h)
  refine ⟨half,?_⟩
  change P^[4*n] x = x
  rw [show 4*n = 2*n + 2*n by omega, iterate_add_apply, half, symm', h]

/-- A complex linear observation of the return difference detects all
shorter iterates, simultaneously for sufficiently small nonzero e. -/
theorem least {α : Type*} {p q : ℕ} (pos : 0 < q) (cop : p.Coprime q)
    (P : ℝ → α → α) (X : ℝ → α) (w : α → ℂ) (v : ℂ) (nz : v ≠ 0)
    (closed : ∀ᶠ e in 𝓝[≠] (0:ℝ), IsPeriodicPt (P e) q (X e))
    (vert : P 0 (X 0) = X 0)
    (diff : ∀ m : Fin q, HasDerivAt (fun e => w ((P e)^[m.val] (X e)) - w (X e))
      ((Complex.exp (2 * π * Complex.I * (p / (q:ℂ))) ^ m.val - 1) * v) 0) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), minimalPeriod (P e) (X e) = q := by
  have root := Complex.isPrimitiveRoot_exp_of_coprime p q pos.ne' cop
  have short : ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ m : Fin q,
      0 < m.val → ¬IsPeriodicPt (P e) m.val (X e) := by
    apply eventually_all.mpr
    intro m
    by_cases hm : 0 < m.val
    · have no := mt (root.pow_eq_one_iff_dvd m.val).mp
        (fun dvd => (Nat.not_le_of_gt m.isLt) (Nat.le_of_dvd hm dvd))
      have fix : (P 0)^[m.val] (X 0) = X 0 := IsFixedPt.iterate vert _
      filter_upwards [(diff m).tendsto_slope.eventually_ne
        (mul_ne_zero (sub_ne_zero.mpr no) nz)] with e he
      intro _ eq
      change (P e)^[m.val] (X e) = X e at eq
      apply he
      simp [slope_def_module,eq,fix]
    · exact Eventually.of_forall fun _ h => (hm h).elim
  filter_upwards [closed,short] with e h r
  refine (h.minimalPeriod_le pos).eq_or_lt.resolve_right fun lt => ?_
  exact r ⟨_,lt⟩ (h.minimalPeriod_pos pos) (isPeriodicPt_minimalPeriod _ _)

end
end HillGeneral
#print axioms HillGeneral.row_zero
#print axioms HillGeneral.edge_rows
#print axioms HillGeneral.unique_height
#print axioms HillGeneral.position_projection
#print axioms HillGeneral.clears
#print axioms HillGeneral.branch
#print axioms HillGeneral.project_cos
#print axioms HillGeneral.modes
#print axioms HillGeneral.close
#print axioms HillGeneral.least
