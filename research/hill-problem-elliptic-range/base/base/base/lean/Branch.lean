import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.Calculus.Deriv.Add

/- Abstract part of the Hill bifurcation argument. See faithfulness.md. -/
open Filter Function
open scoped Topology ContDiff
namespace Hill
noncomputable section

/-- Entries of 2 E² − I, where E is the diagonal block of one return. -/
def two (a b c d : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((2*(a*a+b*c)-1,2*b*(a+d)),(2*c*(a+d),2*(d*d+b*c)-1))

theorem det_two {a b c d s t : ℝ} (tr : a+d=s+t) (det : a*d-b*c=s*t) :
    let B := two a b c d
    B.1.1 * B.2.2 - B.1.2 * B.2.1 = (2*s*s-1)*(2*t*t-1) := by
  dsimp [two]
  calc
    _ = 4*(a*d-b*c)^2 - 2*(a+d)^2 + 4*(a*d-b*c) + 1 := by ring
    _ = _ := by rw [det,tr]; ring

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

theorem two_return (U : (V × V) →ₗ[ℝ] (V × V))
    (rev : ∀ z, U (reflect (U z)) = reflect z) (x : V) :
    let A := fun y : V => (U (y,0)).1
    (U (U (x,0))).1 = A (A x) + A (A x) - x := by
  dsimp only
  apply eq_sub_iff_add_eq.mpr
  have r : (U (reflect (U (x,0)))).1 = x := congrArg Prod.fst (rev (x,0))
  calc
    _ = (U (U (x,0) + reflect (U (x,0)))).1 := by
        rw [map_add,Prod.fst_add,r]
    _ = (U (((U (x,0)).1,0) + ((U (x,0)).1,0))).1 := by
        apply congrArg (fun z => (U z).1)
        ext <;> simp [reflect]
    _ = _ := by rw [map_add, Prod.fst_add]

/-- A resonant vector in the two slope lines cannot lose its b component. -/
theorem position_projection (x y c d k l : ℝ)
    (line₁ : d = k*x) (line₂ : c = l*y)
    (nz : ((x,y),(c,d)) ≠ (0 : V × V)) : (x,y) ≠ (0 : V) := by
  intro h
  have hx : x = 0 := congrArg Prod.fst h
  have hy : y = 0 := congrArg Prod.snd h
  apply nz
  simp [hx,hy,line₁,line₂]

/-- A simultaneous punctured amplitude neighborhood for all eight hits. -/
theorem clears (b : Fin 8 → ℝ → V) (w : Fin 8 → V)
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
      f (0,v,u) = (a u + b u*v,(2*s u*s u-1)*(2*t u*t u-1)))
    (hker : a h + b h*k = 0) (hb : b h ≠ 0)
    (hs : HasDerivAt s ds h) (ht : HasDerivAt t dt h)
    (hc : 2*s h*s h = 1) (htc : 2*t h*t h ≠ 1) (hd : ds ≠ 0) :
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
        fun v => (a h + b h*v,(2*s h*s h-1)*(2*t h*t h-1)) := funext edge.self_of_nhds
    rw [eq]
    simpa using ((hasDerivAt_const k (a h)).add ((hasDerivAt_id' k).const_mul (b h))).prodMk
      (hasDerivAt_const k ((2*s h*s h-1)*(2*t h*t h-1)))
  have h₂ : HasDerivAt (fun u => (f (0,k,u)).2) (4*s h*ds*(2*t h*t h-1)) h := by
    have w := (((hs.const_mul 2).mul hs).sub_const 1).mul
      (((ht.const_mul 2).mul ht).sub_const 1)
    convert! w.congr_of_eventuallyEq (f₁ := fun u => (f (0,k,u)).2)
      (edge.mono fun u hu => congrArg Prod.snd (hu k)) using 1
    simp only [Pi.mul_apply]
    rw [hc]
    ring
  have sh : s h ≠ 0 := by
    intro z
    simp [z] at hc
  have cross : 4*s h*ds*(2*t h*t h-1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) sh) hd) (sub_ne_zero.mpr htc)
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

/-- Local reversing identities suffice to force primitive period eight.
Only the indicated finitely many evaluations of P enter. -/
theorem eight {X : Type*} (P R Z : X → X) (x : X)
    (start : R x = x) (finish : R (P (P x)) = Z (P (P x)))
    (rev₁ : P (R (P x)) = R x) (rev₂ : P (R (P (P x))) = R (P x))
    (symm : P^[2] (Z (P (P x))) = Z (P^[4] x))
    (symm' : P^[4] (Z x) = Z (P^[4] x))
    (sq : ∀ y, Z (Z y) = y) (offAxis : Z x ≠ x) :
    P^[4] x = Z x ∧ minimalPeriod P x = 8 := by
  have h : Z (P^[4] x) = x := by
    rw [← symm, ← finish]
    change P (P (R (P (P x)))) = x
    rw [rev₂,rev₁,start]
  have half : P^[4] x = Z x := by exact (sq _).symm.trans (congrArg Z h)
  have full : IsPeriodicPt P 8 x := by
    change P^[4] (P^[4] x) = x
    rw [half, symm', h]
  have short : ¬minimalPeriod P x ∣ 4 := by
    intro dvd
    exact offAxis (half.symm.trans (isPeriodicPt_iff_minimalPeriod_dvd.mpr dvd))
  have dvd := full.minimalPeriod_dvd
  have le := Nat.le_of_dvd (by decide) dvd
  refine ⟨half,?_⟩
  generalize minimalPeriod P x = n at *
  interval_cases n <;> first | rfl | contradiction

end
end Hill
#print axioms Hill.det_two
#print axioms Hill.row_zero
#print axioms Hill.edge_rows
#print axioms Hill.branch
#print axioms Hill.eight
#print axioms Hill.unique_height
#print axioms Hill.two_return
#print axioms Hill.position_projection
#print axioms Hill.clears
