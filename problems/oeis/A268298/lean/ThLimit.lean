import ThSparse
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma th_constraints {q x y Y : ℕ → ℕ} (D : ℕ) (hq : Tendsto q atTop atTop)
    (hx : TmLim q x (1/2)) (hy : TmLim q y 2) (hY : TmLim q Y 2) :
    ∀ᶠ i in atTop, 1000≤x i ∧ 100*y i≤401*x i ∧ 79*x i≤20*Y i ∧
      4*D*x i<D*Y i+x i ∧ D*Y i<4*D*x i+x i := by
  unfold TmLim at *
  have h0 : Tendsto (fun i => (1000:ℝ)/q i) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply,Function.comp_apply] using
      (tendsto_natCast_atTop_atTop.comp hq : Tendsto (fun i => (q i:ℝ)) atTop atTop).inv_tendsto_atTop.const_mul 1000
  filter_upwards [hq.eventually (eventually_gt_atTop 0),h0.eventually_lt hx (by norm_num),
    (hy.const_mul 100).eventually_lt (hx.const_mul 401) (by norm_num),
    (hx.const_mul 79).eventually_lt (hY.const_mul 20) (by norm_num),
    (hx.const_mul (4*(D:ℝ))).eventually_lt ((hY.const_mul (D:ℝ)).add hx) (by linarith),
    (hY.const_mul (D:ℝ)).eventually_lt ((hx.const_mul (4*(D:ℝ))).add hx) (by linarith)]
    with i hi h1 h2 h3 h4 h5
  have hq' : (0:ℝ)<q i := by positivity
  simp only [←mul_div_assoc,←add_div,div_lt_div_iff_of_pos_right hq'] at h1 h2 h3 h4 h5
  exact_mod_cast And.intro h1.le (And.intro h2.le (And.intro h3.le (And.intro h4 h5)))

lemma th_sum {ι : Type} [Fintype ι] [DecidableEq ι] (s : TmSystem ι)
    (S : Finset ι) (hne : S.Nonempty) (h : ∀ j ∈ S, s.a j=1/2) :
    ∀ᶠ i in atTop, ∑ j ∈ S, s.W j i ≠ 0 := by
  have hx : ∀ j ∈ S, TmLim s.q (s.x j) (1/2) := by
    intro j hj;rw [←h j hj];exact s.rate j
  have hy : ∀ j ∈ S, TmLim s.q (s.y j) 2 := by
    intro j hj
    have hh := tm_y s (j:=j) (by rw [h j hj];norm_num)
    norm_num [h j hj] at hh
    exact hh
  have hw : ∀ᶠ i in atTop, ∀ j ∈ S, |s.W j i|=((s.y j i).choose (s.x j i-1):ℤ) :=
    (eventually_all_finset _).mpr fun j hj =>
      tm_coef s (by rw [h j hj];norm_num) (by rw [h j hj];norm_num)
  let D := 10100*S.card
  suffices ∀ᶠ i in atTop, ∀ j ∈ S, ∀ k ∈ S,
      1000 ≤ s.x j i ∧ 100*s.y j i≤401*s.x j i ∧ 79*s.x j i≤20*s.y k i ∧
      4*D*s.x j i<D*s.y k i+s.x j i ∧ D*s.y k i<4*D*s.x j i+s.x j i by
    filter_upwards [hw,this] with i hi hi'
    exact th_sparse S _ (fun j => s.y j i) _ hne (s.inj i)
      (fun j k => (s.factor j i).symm.trans (s.factor k i)) hi hi'
  exact (eventually_all_finset _).mpr fun j hj => (eventually_all_finset _).mpr fun k hk =>
    th_constraints D s.top (hx j hj) (hy j hj) (hy k hk)
