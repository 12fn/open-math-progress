import TmRowLim
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tm_row_mate {k m : ℕ} {r : ℕ → TmRow k m} {a : Fin m → ℝ}
    (hq : Tendsto (fun i => (r i).Q) atTop atTop)
    (ha : ∀ j, TmLim (fun i => (r i).Q) (fun i => (r i).x j) (a j))
    {j : Fin m} (hj : a j=1) :
    ∃ l, 0<a l ∧ a l≤1/3 := by
  let t := 3^(k+1)
  let f := fun i => ((r i).e j).val.1
  let g := fun i => ((r i).e j).val.2
  let Q := fun i => (r i).Q
  have ht0 : 3≤t := tm_three k
  have ht : (3:ℝ)≤t := by exact_mod_cast ht0
  have hx := ha j
  unfold TmLim at hx
  rw [hj] at hx
  have hs := tm_root_limit (Q:=Q) (P:=fun i => 3^(k+1)*(r i).M) (fun _ => rfl) hq
  have hy : Tendsto (fun i => ((r i).y j:ℝ)/Q i) atTop (𝓝 1) := by
    have hh := hs.div hx (by norm_num)
    rw [div_one] at hh
    refine hh.congr' ?_
    filter_upwards with i
    have h1 := tm_row_pos (r i)
    have h2 := tm_row_props (r i) j
    have h3 : 0<(r i).x j := lt_min (by omega) (by omega)
    unfold Q
    rw [Pi.div_apply,tm_row_factor _ j,Nat.cast_mul]
    field_simp
  have htg : Tendsto (fun i => ((t*g i:ℕ):ℝ)/Q i) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hx hy ?_ ?_
    · intro i
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) (by positivity)
    intro i
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) (by positivity)
  have hg : Tendsto (fun i => (g i:ℝ)/Q i) atTop (𝓝 (1/(t:ℝ))) := by
    refine (htg.div_const (t:ℝ)).congr' ?_
    filter_upwards with i
    rw [Nat.cast_mul]
    field_simp
  have hu : 0<1/(t:ℝ) := by positivity
  have hv : 1/(t:ℝ)≤1/3 := one_div_le_one_div_of_le (by norm_num) ht
  have h0 : Tendsto (fun i => (1:ℝ)/Q i) atTop (𝓝 0) := by
    simp only [one_div]
    exact (tendsto_natCast_atTop_atTop.comp hq).inv_tendsto_atTop
  have he : ∀ᶠ i in atTop, ∃ l, ((r i).x l:ℝ)/Q i=(g i:ℝ)/Q i := by
    filter_upwards [h0.eventually_lt hg hu,hg.eventually_lt hx (by linarith)] with i hi hi'
    have hQi : 0<(Q i:ℝ) := Nat.cast_pos.mpr (tm_row_pos _)
    have h1 : 1<g i := by exact_mod_cast (div_lt_div_iff_of_pos_right hQi).mp hi
    have h2 : g i<(r i).x j := by exact_mod_cast (div_lt_div_iff_of_pos_right hQi).mp hi'
    have h3 : g i≤t*f i := le_trans (h2.le.trans (min_le_right _ _))
      (Nat.le_mul_of_pos_left _ (by omega))
    have hw : (g i,f i) ∈ tmTerms (r i).M := by
      refine mem_erase.mpr ⟨?_,Nat.mem_divisorsAntidiagonal.mpr ⟨?_,(Nat.zero_lt_of_lt (r i).large).ne'⟩⟩
      · intro h;exact h1.ne' (congrArg Prod.fst h)
      exact (mul_comm _ _).trans (tm_row_props (r i) j).2.2
    obtain ⟨l,hl⟩ := (r i).e.surjective ⟨_,hw⟩
    refine ⟨l,?_⟩
    rw [TmRow.x,hl]
    change ((min (t*f i) (g i):ℕ):ℝ)/Q i=_
    rw [min_eq_right h3]
  obtain ⟨l,hl⟩ := tm_fixed_index (v:=fun l i => ((r i).x l:ℝ)/Q i) ha hg he
  exact ⟨l,hl ▸ hu,hl ▸ hv⟩
