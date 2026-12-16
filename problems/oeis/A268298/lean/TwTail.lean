import TwRow
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tw_vanish {c q x : ℕ → ℕ} (hc : Tendsto c atTop atTop)
    (h : ∀ i, c i*x i<q i) : TmLim q x 0 := by
  have ht : Tendsto (fun i => (c i:ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hc).inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun i => by positivity) ?_
  filter_upwards [hc.eventually (eventually_gt_atTop 0)] with i hi
  have hq : 0<q i := Nat.zero_lt_of_lt (h i)
  rw [←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast (h i).le

lemma tw_thin {d m : ℕ} (w : ℕ → TwRow d m)
    (hq : Tendsto (fun i => (w i).r.Q) atTop atTop)
    (hc : Tendsto (fun i => (w i).c) atTop atTop) :
    TfThin (fun i => (w i).r.Q) (fun i => ∑ l, (w i).r.W ((w i).e l)) := by
  choose j hj he using fun i => tw_small (w i)
  have h : TmLim (fun i => (w i).r.Q) (fun i => (w i).r.x (j i)-1) 0 :=
    tw_vanish hc fun i => lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (hj i)
  have hh : TfThin (fun i => (w i).r.Q)
      (fun i => ((w i).r.y (j i)).choose ((w i).r.x (j i)-1)) := by
    apply tm_thin_small hq _ h
    filter_upwards with i
    let r := (w i).r
    let P := 3^((w i).k+1)*r.M
    have h1 : 1<r.x (j i) := lt_min (tm_row_props r _).1 (tm_row_props r _).2.1
    have h2 : r.x (j i) ≤ r.y (j i) := min_le_max
    have h3 : P < (r.Q+1)*(r.Q+1) := Nat.lt_succ_sqrt _
    have h4 : 0<r.Q := tm_row_pos r
    change 0<r.y (j i) ∧ 0<r.x (j i)-1 ∧ r.y (j i)*(r.x (j i)-1)≤4*r.Q^2
    refine ⟨by omega,by omega,?_⟩
    have h5 : P=r.x (j i)*r.y (j i) := tm_row_factor r _
    nlinarith [Nat.sub_le (r.x (j i)) 1]
  exact tm_thin_le (tf_thin_add hq hh hh) (Filter.Eventually.of_forall fun i =>
    (he i).trans (le_abs_self _))

lemma tw_zero {d m : ℕ} (w : ℕ → TwRow d m) (a : Fin m → ℝ)
    (ha : ∀ j, TmLim (fun i => (w i).r.Q) (fun i => (w i).r.x ((w i).e j)) (a j))
    (S : Finset (Fin m)) (h : ∀ j, j∉S → a j=0) :
    ∀ᶠ i in atTop, ∑ l ∈ S, (w i).r.W ((w i).e l)≠0 := by
  suffices ∀ᶠ i in atTop, ∀ j ∈ Finset.univ, j∉S → 3*(w i).r.x ((w i).e j)≤(w i).r.Q by
    exact this.mono fun i hi => tw_ends (w i) S (fun j => hi j (mem_univ _))
  rw [eventually_all_finset]
  intro j _
  by_cases hj : j∈S
  · simp [hj]
  have hj' := ha j
  rw [h j hj,TmLim] at hj'
  filter_upwards [hj'.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/3))] with i hi _
  have hq := tm_row_pos (w i).r
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm] at hi
  exact_mod_cast hi.le
