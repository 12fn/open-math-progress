import ThMove
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma th_low {m p : ℕ} {k : ℕ → ℕ} {r : (i : ℕ) → TmRow (k i) m} {a : Fin m → ℝ}
    (hp : p.Prime) (hd : ∀ i, p∣(r i).M)
    (hq : Tendsto (fun i => (r i).Q) atTop atTop)
    (ha : ∀ j, TmLim (fun i => (r i).Q) (fun i => (r i).x j) (a j)) :
    ∃ j, a j=0 := by
  have h0 : Tendsto (fun i => ((r i).Q:ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hq).inv_tendsto_atTop
  have ht := h0.const_mul (p:ℝ)
  rw [mul_zero] at ht
  refine tm_fixed_index (v:=fun j i => ((r i).x j:ℝ)/(r i).Q) ha ht ?_
  filter_upwards [hq.eventually (eventually_gt_atTop p)] with i hi
  obtain ⟨g,hg⟩ := hd i
  obtain ⟨l,hl⟩ := th_row_index (r i) hp.one_lt hg.symm
  have hh : p≤3^(k i+1)*g := by
    have h1 : (p+1)*(p+1)≤3^(k i+1)*(r i).M := Nat.le_sqrt.mp hi
    rw [hg,mul_left_comm] at h1
    by_contra! h
    nlinarith
  exact ⟨l,by rw [hl,min_eq_right hh,div_eq_mul_inv]⟩

lemma th_mate {m p : ℕ} {k : ℕ → ℕ} {r : (i : ℕ) → TmRow (k i) m} {a : Fin m → ℝ}
    (hp : p.Prime) (hd : ∀ i, p∣(r i).M)
    (hq : Tendsto (fun i => (r i).Q) atTop atTop)
    (ha : ∀ j, TmLim (fun i => (r i).Q) (fun i => (r i).x j) (a j))
    {j : Fin m} (hj : a j=1) : ∃ l, a l=1/(p:ℝ) := by
  let Q := fun i => (r i).Q
  have hx := ha j
  unfold TmLim at hx
  rw [hj] at hx
  have hs := tm_root_limit (Q:=Q) (P:=fun i => 3^(k i+1)*(r i).M) (fun _ => rfl) hq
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
  have hp' : (0:ℝ)<p := by exact_mod_cast hp.pos
  have h0 : Tendsto (fun i => (p:ℝ)/Q i) atTop (𝓝 0) := by
    have h00 : Tendsto (fun i => (Q i:ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.comp hq).inv_tendsto_atTop
    simpa only [div_eq_mul_inv,mul_zero] using h00.const_mul (p:ℝ)
  by_contra! hf
  have he : ∀ᶠ i in atTop, ∀ l ∈ Finset.univ,
      p*(r i).x l < (r i).x j ∨ (r i).y j < p*(r i).x l := by
    rw [eventually_all_finset]
    intro l _
    have h := ha l
    unfold TmLim at h
    rcases lt_or_gt_of_ne (hf l) with h1|h1
    · filter_upwards [h.eventually_lt (hx.div_const (p:ℝ)) h1] with i hi
      have hqi := tm_row_pos (r i)
      rw [lt_div_iff₀ hp',mul_comm,←mul_div_assoc,div_lt_div_iff_of_pos_right (by positivity)] at hi
      exact Or.inl (by exact_mod_cast hi)
    filter_upwards [(hy.div_const (p:ℝ)).eventually_lt h h1] with i hi
    have hqi := tm_row_pos (r i)
    unfold Q at hi
    rw [div_lt_iff₀ hp',mul_comm _ (p:ℝ),←mul_div_assoc,div_lt_div_iff_of_pos_right (by positivity)] at hi
    exact Or.inr (by exact_mod_cast hi)
  obtain ⟨i,hi,hi'⟩ := (he.and (h0.eventually_lt hx (by norm_num))).exists
  have hqi : (0:ℝ)<Q i := Nat.cast_pos.mpr (tm_row_pos _)
  obtain ⟨l,hl,hl'⟩ := th_move (r i) hp (hd i) j
    (by exact_mod_cast (div_lt_div_iff_of_pos_right hqi).mp hi')
  exact (hi l (mem_univ _)).elim (not_lt.mpr hl) (not_lt.mpr hl')
