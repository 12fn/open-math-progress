import ACclear
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma blockers_subset (X L q : ℕ) : blockers X L q ⊆ Nat.primesLE X :=
  (filter_subset ..).trans (filter_subset ..)

lemma blockers_grow {q : ℕ} (hq : q.Prime) (A : ℝ) :
    ∀ᶠ R : ℕ in atTop, A ≤ mass (blockers (sizeR R) (R^3) q) := by
  obtain ⟨C,hC⟩ := mertens_nat hq
  have hq0 := hq.pos
  filter_upwards [size_tendsto.eventually (eventually_ge_atTop 3),eventually_ge_atTop 1,
    log_error (c:=1/(q:ℝ)) (by positivity) (C+A+1)] with R hx hr hl
  let X := sizeR R
  let T := (Nat.primesLE X).filter (fun r => r%q=1)
  have hs : T ⊆ blockers X (R^3) q ∪ Icc 1 (R^3) := by
    intro r h
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    rcases lt_or_ge (R^3) r with h'|h'
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨h1,h'⟩,h2⟩)
    exact mem_union_right _ (mem_Icc.mpr ⟨(Nat.mem_primesLE.mp h1).2.pos,h'⟩)
  have h1 : Real.log (Real.log X) / q - C ≤ mass T := hC X hx
  have h2 := (mass_sides (pow_pos hr 3)).2
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at h2
  have h3 := div_le_div_of_nonneg_right (loglog_range R) (Nat.cast_nonneg (α:=ℝ) q)
  have h4 : 0 ≤ (R:ℝ)/q := by positivity
  have h5 : 0 ≤ 1/(q:ℝ) := by positivity
  simp only [div_eq_mul_inv] at h1 h3 h4 h5 hl
  linarith only [(mass_mono hs).trans (mass_union_le _ _),h1,h2,h3,h4,h5,hl,log_nat_nonneg R]
#print axioms blockers_grow

end OMA.A277312
