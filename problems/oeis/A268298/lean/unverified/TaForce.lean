import TaPrime
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma ta_force {T X σ Y d : ℝ} {A : ℕ} (ht : 0<T) (hs : 0<σ) (hy : 0<Y)
    (hd : 0<d) (ha : 0<A) (hx : 0≤X) (hu : σ*(X+1/T)≤1/2)
    (h : ∀ n : ℕ, n.Prime → |X-Real.log n|<d → Y≤n ∧ n ∣ A)
    (he : ‖taErr T X σ‖<1) (h1 : ‖taErr 1 X σ‖<1) (h2 : ‖taErr 1 (X+Real.pi) σ‖<1)
    (h3 : taRest T X < 1) (h4 : (1+Real.pi/d)^2 * (2+2*taBound) + 3 ≤ T/8) :
    Y ≤ T^2 * Real.log A := by
  obtain ⟨S,hS,hP⟩ := taPrime_sum ha
  have h5 := hasSum_le (ta_point ht hs hy hd ha h) (ta_mass T X hs)
    (((((ta_mass 1 X hs).add (ta_mass 1 (X+Real.pi) hs)).mul_left ((1+Real.pi/d)^2)).add
      (taRest_sum ht.le X)).add (hP.mul_left (T^2/Y)))
  have h6 : (taErr 1 X σ).re+(taPole 1 X σ).re +
      ((taErr 1 (X+Real.pi) σ).re+(taPole 1 (X+Real.pi) σ).re) ≤ 2+2*taBound := by
    linarith only [taPole_upper X hs,taPole_upper (X+Real.pi) hs,
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans h1.le),
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans h2.le)]
  have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg (1+Real.pi/d))
  have h8 : 1 ≤ (T^2/Y)*Real.log A := by
    linarith only [h4,h5,h7,h3,taPole_lower ht hx hs hu,
      (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans he.le),
      mul_le_mul_of_nonneg_left hS (by positivity : 0≤T^2/Y)]
  rw [div_mul_eq_mul_div,le_div_iff₀ hy,one_mul] at h8
  exact h8

theorem ta_prime_interval {d : ℝ} (hd : 0<d) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop, ∀ (Y : ℝ) (A : ℕ), 0<Y → 0<A →
    (∀ n : ℕ, n.Prime → |X-Real.log n|<d → Y≤n ∧ n ∣ A) → Y ≤ C * Real.log A := by
  obtain ⟨T,ht⟩ := exists_gt (max 0 (8*((1+Real.pi/d)^2*(2+2*taBound)+3)))
  obtain ⟨ht0,hb⟩ := max_lt_iff.mp ht
  refine ⟨T^2, by positivity, ?_⟩
  have hl : Tendsto (fun X : ℝ => X+Real.pi) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [eventually_ge_atTop (b-Real.pi)] with x hx using by linarith
  filter_upwards [taErr_small T,taErr_small 1,hl.eventually (taErr_small 1),
    (taRest_limit ht0.le).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    eventually_ge_atTop (0:ℝ)] with X he h1 h2 h3 hx Y A hy ha h
  have hu : ∀ᶠ σ in 𝓝[>] (0:ℝ), σ*(X+1/T)≤1/2 := by
    have hh := (continuous_id'.mul_const (X+1/T)).continuousWithinAt
      (x:=0) (s:=Set.Ioi (0:ℝ))
    exact hh.eventually (ge_mem_nhds (by simp))
  have hz : ∀ᶠ σ in 𝓝[>] (0:ℝ), 0<σ := self_mem_nhdsWithin
  obtain ⟨σ,hs,hu',he',h1',h2'⟩ :=
    (hz.and
      (hu.and (he.and (h1.and h2)))).exists
  exact ta_force ht0 hs hy hd ha hx hu' h he' h1' h2' h3 (by linarith)
