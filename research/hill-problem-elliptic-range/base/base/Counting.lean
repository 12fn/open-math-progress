import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Set
namespace HillCounting

/-- MVT on a subinterval, in a form without division. -/
theorem chord {f g : ℝ → ℝ} {a c x y : ℝ}
    (h : ∀ t ∈ Icc a c, HasDerivAt f (g t) t)
    (ax : a ≤ x) (yc : y ≤ c) (xy : x < y) :
    ∃ z ∈ Ioo x y, g z * (y-x) = f y - f x := by
  have sub : Icc x y ⊆ Icc a c := Icc_subset_Icc ax yc
  obtain ⟨z,hz,eq⟩ := exists_hasDerivAt_eq_slope f g xy
    (fun t ht => (h t (sub ht)).continuousAt.continuousWithinAt)
    (fun t ht => h t (sub (Ioo_subset_Icc_self ht)))
  exact ⟨z,hz,(eq_div_iff (sub_ne_zero.mpr xy.ne')).mp eq⟩

/-- No three lattice hits in a strip of horizontal width at most q^(1/3).
Take f(t)=q Y(t/q). This proof uses two secants and a third MVT on f'. -/
theorem three {q : ℝ} (hq : 0 < q)
    (a b c i j k : ℤ) (ab : (a:ℝ) < b) (bc : (b:ℝ) < c)
    {f g h : ℝ → ℝ}
    (df : ∀ t ∈ Icc (a:ℝ) c, HasDerivAt f (g t) t)
    (dg : ∀ t ∈ Icc (a:ℝ) c, HasDerivAt g (h t) t)
    (curv : ∀ t ∈ Icc (a:ℝ) c, -4/q < h t ∧ h t < 0)
    (fa : f a = i) (fb : f b = j) (fc : f c = k) :
    q < ((c:ℝ)-a)^3 := by
  obtain ⟨u,hu,eu⟩ := chord df le_rfl bc.le ab
  obtain ⟨v,hv,ev⟩ := chord df ab.le le_rfl bc
  obtain ⟨w,hw,ew⟩ := chord dg hu.1.le hv.2.le (hu.2.trans hv.1)
  obtain ⟨lo,hi⟩ := curv w ⟨(hu.1.trans hw.1).le,(hw.2.trans hv.2).le⟩
  rw [fa,fb] at eu
  rw [fb,fc] at ev
  let d : ℤ := (j-i)*(c-b) - (k-j)*(b-a)
  have eq : (d:ℝ) = -h w*(v-u)*((b:ℝ)-a)*(c-b) := by
    dsimp [d]
    push_cast
    rw [← eu,← ev,neg_mul,ew]
    ring
  have h₁ : 0 < (b:ℝ)-a := sub_pos.mpr ab
  have h₂ : 0 < (c:ℝ)-b := sub_pos.mpr bc
  have h₃ : 0 < v-u := sub_pos.mpr (hu.2.trans hv.1)
  have h₄ : 0 < (c:ℝ)-a := sub_pos.mpr (ab.trans bc)
  have pos : 0 < (d:ℝ) := by
    rw [eq]
    exact mul_pos (mul_pos (mul_pos (neg_pos.mpr hi) h₃) h₁) h₂
  have one : (1:ℝ) ≤ d := by
    have : 0 < d := by exact_mod_cast pos
    exact_mod_cast (show 1 ≤ d by omega)
  have l : q*(-h w) < 4 := by linarith [(div_lt_iff₀ hq).mp lo]
  have width : v-u ≤ (c:ℝ)-a := by linarith [hu.1,hv.2]
  have amgm : 4*((b:ℝ)-a)*(c-b) ≤ ((c:ℝ)-a)^2 := by
    nlinarith [sq_nonneg ((b:ℝ)-a-(c-b))]
  calc
    q ≤ q*d := le_mul_of_one_le_right hq.le one
    _ = q*(-h w)*((v-u)*((b:ℝ)-a)*(c-b)) := by rw [eq]; ring
    _ < 4*((v-u)*((b:ℝ)-a)*(c-b)) :=
      mul_lt_mul_of_pos_right l (mul_pos (mul_pos h₃ h₁) h₂)
    _ = (v-u)*(4*((b:ℝ)-a)*(c-b)) := by ring
    _ ≤ ((c:ℝ)-a)*((c-a:ℝ)^2) :=
      mul_le_mul width amgm (by positivity) h₄.le
    _ = _ := by ring

/-- Comparison of the reduced count with the lattice bound,
with t=q^(1/6). -/
theorem enough (t : ℝ) (ht : 10 ≤ t) :
    t^4/50 + 2 < t^5/300 - (5/4)*t^2 := by
  have t2 : 100 ≤ t^2 := by nlinarith
  have t4 : 10000 ≤ t^4 := by nlinarith [sq_nonneg (t^2-100)]
  have triv : 0 ≤ t := by linarith
  nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ t^4 by positivity),
             mul_le_mul_of_nonneg_right t2 (sq_nonneg t)]

/-- For the small-denominator pair test. -/
theorem two {f g : ℝ → ℝ} {a : ℝ}
    (df : ∀ t ∈ Icc a (a+2), HasDerivAt f (g t) t)
    (range : ∀ t ∈ Icc a (a+2), 0 < g t ∧ g t < 1/2) :
    (∀ i : ℤ, f a ≠ i) ∨ (∀ j : ℤ, f (a+2) ≠ j) := by
  obtain ⟨z,hz,e⟩ := chord df le_rfl le_rfl (by linarith)
  obtain ⟨l,r⟩ := range z (Ioo_subset_Icc_self hz)
  by_contra! hh
  obtain ⟨⟨i,fi⟩,⟨j,fj⟩⟩ := hh
  rw [fi,fj] at e
  have lt : (i:ℝ) < j := by linarith
  have aux : i < j := by exact_mod_cast lt
  have : (i:ℝ)+1 ≤ j := by exact_mod_cast Int.add_one_le_of_lt aux
  linarith

end HillCounting
#print axioms HillCounting.three
#print axioms HillCounting.enough
#print axioms HillCounting.two
