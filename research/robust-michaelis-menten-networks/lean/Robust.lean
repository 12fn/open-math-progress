import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Algebra for the cut inequality, the component test and the four-state example in proof.md. -/
namespace Robust
open Module
section Pencil
variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- The Green operator has the form C + (1/x)D on every right hand side
iff the two nullities add to the ambient dimension. -/
theorem pencil (A B : E →ₗ[ℝ] E) (h : Function.Bijective (A + B)) :
    (∀ v : E, ∃ c d : E, ∀ x : ℝ, 0 < x →
      A (c + x⁻¹ • d) + x • B (c + x⁻¹ • d) = v) ↔
    finrank ℝ (LinearMap.ker B) + finrank ℝ (LinearMap.ker A) = finrank ℝ E := by
  have inter : LinearMap.ker B ⊓ LinearMap.ker A = ⊥ := by
    apply (Submodule.eq_bot_iff _).2
    intro u hu
    obtain ⟨hb, ha⟩ := Submodule.mem_inf.mp hu
    apply h.1
    simp [LinearMap.mem_ker.mp ha, LinearMap.mem_ker.mp hb]
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker B) (LinearMap.ker A)
  rw [inter, finrank_bot, add_zero] at dim
  rw [← dim]
  constructor
  · intro sol
    have full : LinearMap.ker B ⊔ LinearMap.ker A = ⊤ := by
      apply top_unique
      intro u _
      obtain ⟨c, d, hs⟩ := sol ((A + B) u)
      have h1 := hs 1 (by norm_num)
      have h2 := hs 2 (by norm_num)
      have h3 := hs 3 (by norm_num)
      simp only [map_add, map_smul, inv_one, one_smul, LinearMap.add_apply] at h1 h2 h3
      have hc : B c = 0 := by
        linear_combination (norm := module) (1/2 : ℝ) • h1 - (2:ℝ) • h2 + (3/2:ℝ) • h3
      have hd : A d = 0 := by
        linear_combination (norm := module) (3:ℝ) • h1 - (6:ℝ) • h2 + (3:ℝ) • h3
      refine Submodule.mem_sup.mpr ⟨c, LinearMap.mem_ker.mpr hc, d, LinearMap.mem_ker.mpr hd, ?_⟩
      apply h.1
      simpa only [LinearMap.add_apply, map_add, hc, hd, add_zero, zero_add] using h1
    rw [full, finrank_top]
  · intro hd v
    obtain ⟨u, hu⟩ := h.2 v
    have mem : u ∈ LinearMap.ker B ⊔ LinearMap.ker A := by
      rw [Submodule.eq_top_of_finrank_eq hd]
      exact Submodule.mem_top
    obtain ⟨c, hc, d, hd', rfl⟩ := Submodule.mem_sup.mp mem
    refine ⟨c,d,?_⟩
    intro x hx
    simp only [LinearMap.add_apply, map_add, map_smul, LinearMap.mem_ker.mp hc,
      LinearMap.mem_ker.mp hd', smul_zero, add_zero, zero_add,
      smul_inv_smul₀ hx.ne'] at hu ⊢
    exact hu
end Pencil

section Witness
noncomputable section

/-- Integrated balance uM = (1,0,0,0). -/
def Balance (a b c h f g k x S U V D : ℝ) : Prop :=
  (a+f*x)*S-b*U-g*D = 1 ∧
  (b+c*x)*U-a*S-h*V = 0 ∧ h*V-c*x*U = 0 ∧ (g+k)*D-f*x*S = 0

/-- Every solution of the four balance equations has the claimed mean.
The coefficients are positive and chosen independently of x. -/
theorem mean (a b c h f g k : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hh : 0 < h) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ x S U V D : ℝ, 0 < x →
    Balance a b c h f g k x S U V D → S+U+V+D = A+B/x := by
  refine ⟨1/k + c*a*(g+k)/(h*b*f*k), (1+a/b)*(g+k)/(f*k), by positivity,
    by positivity, ?_⟩
  intro x S U V D hx eqs
  obtain ⟨hs,hu,hv,hd⟩ := eqs
  have de : D = 1/k := by
    rw [eq_div_iff hk.ne']
    linear_combination hs + hu + hv + hd
  have se : S = (g+k)*D/(f*x) := by
    rw [eq_div_iff (by positivity : f*x ≠ 0)]
    linear_combination -hd
  have ue : U = a*S/b := by
    rw [eq_div_iff hb.ne']
    linear_combination hu + hv
  have ve : V = c*x*U/h := by
    rw [eq_div_iff hh.ne']
    linear_combination hv
  rw [ve, ue, se, de]
  field_simp
  ring

def m (x : ℝ) : ℝ := 3 + 4/x

/-- Remaining time equations MH = 1 at the all-ones assignment. -/
def Remaining (x S U V D : ℝ) : Prop :=
  (1+x)*S-U-x*D = 1 ∧ (1+x)*U-S-x*V = 1 ∧ V-U = 1 ∧ 2*D-S = 1

def noise (x : ℝ) : ℝ := 4*x^3 + 19*x^2 + 24*x + 16

/-- Check both linear systems and the scaled variance x²(2uH - m²). -/
theorem witness (x : ℝ) (hx : 0 < x) :
    let S := m x
    let U := S+1+x
    let V := S+2+x
    let D := (1+S)/2
    Balance 1 1 1 1 1 1 1 x (2/x) (2/x) 2 1 ∧
    Remaining x S U V D ∧
    2/x + 2/x + 2 + 1 = S ∧
    x^2 * (2 * ((2/x)*S + (2/x)*U + 2*V + D) - S^2) = noise x := by
  dsimp [m, Balance, Remaining, noise]
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,?_,?_⟩ <;> field_simp <;> ring

theorem noQuadratic : ¬ ∃ a b c : ℝ, ∀ x : ℝ, 0 < x → noise x = a*x^2+b*x+c := by
  rintro ⟨a,b,c,h⟩
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num)
  have h4 := h 4 (by norm_num)
  unfold noise at *
  linarith
end
end Witness

section Cut
open Finset
/-- Finite cut inequality of Section 3. The type ι indexes precisely S.
a includes initial mass plus external arrivals, o is outgoing boundary flow,
f internal flow, y the boundary outflow weighted by destination means. -/
theorem cut {ι : Type} [Fintype ι]
    (a o y u h : ι → ℝ) (f : ι → ι → ℝ) (H K : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, 0 ≤ u i) (hH : 0 ≤ H)
    (lower : ∀ i, H ≤ h i) (upper : ∀ i, y i ≤ K * o i)
    (flow : ∀ i, o i + ∑ j, f i j = a i + ∑ j, f j i)
    (time : ∀ i, u i = h i * (o i + ∑ j, f i j) - (∑ j, h j * f i j) - y i) :
    H * ((H-K) * ∑ i, a i) ≤ ∑ i, h i * u i := by
  have mass : ∑ i, o i = ∑ i, a i := by
    have he := sum_congr (s₁ := univ) rfl (fun i _ => flow i)
    rw [sum_add_distrib, sum_add_distrib, sum_comm (f := f)] at he
    exact add_right_cancel he
  have total : ∑ i, u i = (∑ i, h i * a i) - ∑ i, y i := by
    simp_rw [time, flow, mul_add, mul_sum, sum_sub_distrib, sum_add_distrib]
    rw [sum_comm (f := fun i j => h i * f j i), add_sub_cancel_right]
  have hsum : (H-K) * ∑ i, a i ≤ ∑ i, u i := by
    rw [total, sub_mul, mul_sum, ← mass, mul_sum]
    apply sub_le_sub
    · exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (lower i) (ha i))
    · exact sum_le_sum (fun i _ => upper i)
  apply le_trans (mul_le_mul_of_nonneg_left hsum hH)
  rw [mul_sum]
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (lower i) (hu i))
end Cut

section Variation
/-- Midpoint identity for an occupation function of t = 1/x. -/
def Mid (u : ℝ → ℝ) : Prop :=
  ∀ s t : ℝ, 0 < s → 0 < t → 2 * u ((s+t)/2) = u s + u t

theorem affine_mid (A B : ℝ) : Mid (fun t => A+B*t) := by
  intro s t _ _
  dsimp
  ring

/-- Equality in midpoint concavity of the harmonic mean forces proportionality. -/
theorem harmonic (u v w : ℝ → ℝ) (pu : ∀ t, 0 < t → 0 < u t)
    (pv : ∀ t, 0 < t → 0 < v t) (mu : Mid u) (mv : Mid v) (mw : Mid w)
    (hw : ∀ t, 0 < t → w t = 2*u t*v t/(u t+v t))
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) : u s * v t = u t * v s := by
  have hm : 0 < (s+t)/2 := by positivity
  have um : u ((s+t)/2) = (u s + u t)/2 := by linarith [mu s t hs ht]
  have vm : v ((s+t)/2) = (v s + v t)/2 := by linarith [mv s t hs ht]
  have eq := mw s t hs ht
  rw [hw _ hm, hw _ hs, hw _ ht, um, vm] at eq
  have us := pu s hs
  have ut := pu t ht
  have vs := pv s hs
  have vt := pv t ht
  field_simp at eq
  have hz : (u s * v t - u t * v s)^2 = 0 := by
    linarith only [eq]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)

/-- With a fixed numerator, affine occupations at two rates and their midpoint
force the two denominators to be proportional on the whole positive axis. -/
theorem one_rate (N D F : ℝ → ℝ) (pn : ∀ t, 0 < t → 0 < N t)
    (pd : ∀ t, 0 < t → 0 < D t) (pf : ∀ t, 0 < t → 0 < F t)
    (mu : Mid (fun t => N t / D t)) (mv : Mid (fun t => N t / F t))
    (mw : Mid (fun t => N t / ((D t + F t)/2)))
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) : D s * F t = D t * F s := by
  have eq := harmonic _ _ _ (fun a p => div_pos (pn a p) (pd a p))
    (fun a p => div_pos (pn a p) (pf a p)) mu mv mw (by
      intro a p
      have h1 := pn a p
      have h2 := pd a p
      have h3 := pf a p
      field_simp
      ring) s t hs ht
  have ns := pn s hs
  have nt := pn t ht
  have ds := pd s hs
  have dt := pd t ht
  have fs := pf s hs
  have ft := pf t ht
  field_simp at eq
  linarith only [eq]
end Variation

#print axioms pencil
#print axioms cut
#print axioms affine_mid
#print axioms harmonic
#print axioms one_rate
#print axioms mean
#print axioms witness
#print axioms noQuadratic
end Robust
