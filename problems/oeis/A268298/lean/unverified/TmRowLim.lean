import TmRow
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tm_fixed_index {m : ℕ} {v : Fin m → ℕ → ℝ} {a : Fin m → ℝ}
    (h : ∀ j, Tendsto (v j) atTop (𝓝 (a j))) {y : ℕ → ℝ} {b : ℝ}
    (hy : Tendsto y atTop (𝓝 b)) (he : ∀ᶠ i in atTop, ∃ j, v j i=y i) : ∃ j, a j=b := by
  by_contra! hf
  have hh : ∀ᶠ i in atTop, ∀ j ∈ Finset.univ, v j i≠y i := by
    rw [eventually_all_finset]
    intro j _
    rcases lt_or_gt_of_ne (hf j) with h1|h1
    · exact ((h j).eventually_lt hy h1).mono fun _ hi => hi.ne
    exact (hy.eventually_lt (h j) h1).mono fun _ hi => hi.ne'
  obtain ⟨i,⟨j,hj⟩,hi⟩ := (he.and hh).exists
  exact hi j (mem_univ _) hj

lemma tm_row_pos {k m : ℕ} (r : TmRow k m) : 0<r.Q := by
  have := Nat.zero_lt_of_lt r.large
  rw [TmRow.Q,Nat.sqrt_pos];positivity

lemma tm_root_limit {P Q : ℕ → ℕ} (h : ∀ i, Q i=Nat.sqrt (P i)) (hq : Tendsto Q atTop atTop) :
    Tendsto (fun i => (P i:ℝ)/(Q i:ℝ)^2) atTop (𝓝 1) := by
  have h1 : Tendsto (fun i => ((Q i:ℝ)⁻¹+1)^2) atTop (𝓝 1) := by
    have h0 : Tendsto (fun i => (Q i:ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.comp hq).inv_tendsto_atTop
    simpa using (h0.add_const 1).pow 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [hq.eventually (eventually_gt_atTop 0)] with i hi
    rw [le_div_iff₀ (by positivity),one_mul,sq,h i]
    exact_mod_cast Nat.sqrt_le (P i)
  filter_upwards [hq.eventually (eventually_gt_atTop 0)] with i hi
  rw [div_le_iff₀ (by positivity),←mul_pow,add_mul,inv_mul_cancel₀ (by positivity),one_mul,add_comm 1,h i]
  exact_mod_cast (show P i≤(Nat.sqrt (P i)+1)^2 by rw [sq];exact (Nat.lt_succ_sqrt _).le)

lemma tm_row_low {k m : ℕ} {r : ℕ → TmRow k m} {a : Fin m → ℝ}
    (hq : Tendsto (fun i => (r i).Q) atTop atTop)
    (ha : ∀ j, TmLim (fun i => (r i).Q) (fun i => (r i).x j) (a j)) :
    ∃ j, a j=0 := by
  have h0 : Tendsto (fun i => ((r i).Q:ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hq).inv_tendsto_atTop
  have ht := h0.const_mul ((3^(k+1):ℕ):ℝ)
  rw [mul_zero] at ht
  refine tm_fixed_index (v:=fun j i => ((r i).x j:ℝ)/(r i).Q) ha ht ?_
  filter_upwards [hq.eventually (eventually_gt_atTop (3^(k+1)))] with i hi
  have hm : 3^(k+1)<(r i).M := by
    by_contra! he
    change 3^(k+1)<Nat.sqrt (3^(k+1)*(r i).M) at hi
    have hh := Nat.le_sqrt.mp hi
    nlinarith [Nat.mul_le_mul_left (3^(k+1)) he]
  have he : ((r i).M,1)∈tmTerms (r i).M := mem_erase.mpr ⟨by
    have := tm_three k; intro h;have := congrArg Prod.fst h;simp at this;omega,
    Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _,(Nat.zero_lt_of_lt hm).ne'⟩⟩
  obtain ⟨j,hj⟩ := (r i).e.surjective ⟨_,he⟩
  exact ⟨j,by simp [TmRow.x,hj,min_eq_left hm.le,div_eq_mul_inv]⟩
