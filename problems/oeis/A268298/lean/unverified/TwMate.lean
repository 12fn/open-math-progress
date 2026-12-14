import TwMove
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tw_mate {p m : ℕ} {a : Fin m → ℝ} (w : ℕ → TwRow p m) (hp : 1<p)
    (hc : Tendsto (fun i => (w i).c) atTop atTop)
    (hq : Tendsto (fun i => (w i).r.Q) atTop atTop)
    (ha : ∀ j, TmLim (fun i => (w i).r.Q) (fun i => (w i).r.x ((w i).e j)) (a j))
    {j : Fin m} (hj : a j=1) : ∃ l, a l=1/(p:ℝ) := by
  let Q := fun i => (w i).r.Q
  have hx := ha j
  unfold TmLim at hx
  rw [hj] at hx
  have hs := tm_root_limit (Q:=Q) (P:=fun i => 3^((w i).k+1)*(w i).r.M) (fun _ => rfl) hq
  have hy : Tendsto (fun i => ((w i).r.y ((w i).e j):ℝ)/Q i) atTop (𝓝 1) := by
    have hh := hs.div hx (by norm_num)
    rw [div_one] at hh
    refine hh.congr' ?_
    filter_upwards with i
    have h1 := tm_row_pos (w i).r
    have h2 := tm_row_props (w i).r ((w i).e j)
    have h3 : 0<(w i).r.x ((w i).e j) := lt_min (by omega) (by omega)
    unfold Q
    rw [Pi.div_apply,tm_row_factor _ ((w i).e j),Nat.cast_mul]
    field_simp
  have hp' : (0:ℝ)<p := by exact_mod_cast (by omega : 0<p)
  have h0 : Tendsto (fun i => (p:ℝ)/Q i) atTop (𝓝 0) := by
    have h00 : Tendsto (fun i => (Q i:ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.comp hq).inv_tendsto_atTop
    simpa only [div_eq_mul_inv,mul_zero] using h00.const_mul (p:ℝ)
  by_contra! hf
  have he : ∀ᶠ i in atTop, ∀ l ∈ Finset.univ,
      p*(w i).r.x ((w i).e l) < (w i).r.x ((w i).e j) ∨ (w i).r.y ((w i).e j) < p*(w i).r.x ((w i).e l) := by
    rw [eventually_all_finset]
    intro l _
    have h := ha l
    unfold TmLim at h
    rcases lt_or_gt_of_ne (hf l) with h1|h1
    · filter_upwards [h.eventually_lt (hx.div_const (p:ℝ)) h1] with i hi
      have hqi := tm_row_pos (w i).r
      rw [lt_div_iff₀ hp',mul_comm,←mul_div_assoc,div_lt_div_iff_of_pos_right (by positivity)] at hi
      exact Or.inl (by exact_mod_cast hi)
    filter_upwards [(hy.div_const (p:ℝ)).eventually_lt h h1] with i hi
    have hqi := tm_row_pos (w i).r
    unfold Q at hi
    rw [div_lt_iff₀ hp',mul_comm _ (p:ℝ),←mul_div_assoc,div_lt_div_iff_of_pos_right (by positivity)] at hi
    exact Or.inr (by exact_mod_cast hi)
  obtain ⟨i,hi,hi',hi'',hi3⟩ := (he.and ((h0.eventually_lt hx (by norm_num)).and
    ((hc.eventually (eventually_ge_atTop (2*p))).and
      (hx.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1)))))).exists
  have hqi : (0:ℝ)<Q i := Nat.cast_pos.mpr (tm_row_pos _)
  obtain ⟨l,hl,hl'⟩ := tw_move (w i) j hi''
    (by exact_mod_cast (div_lt_div_iff_of_pos_right hqi).mp hi')
    (by
      rw [div_lt_div_iff₀ (by norm_num) hqi,one_mul,mul_comm] at hi3
      exact_mod_cast hi3.le)
  exact (hi l (mem_univ _)).elim (not_lt.mpr hl) (not_lt.mpr hl')
