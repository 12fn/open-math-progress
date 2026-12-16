import D62
namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open OMA.S_oeis_a239428

omit [NeZero P] in
theorem sum_val (g : Gate A N Y v) (hp : P = 5*N) {t : ZMod P} {z : ℕ × ℕ}
    (hz : z ∈ sums A t) : z.1+z.2 = t.val := by
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  have h₁ := pairs_small g hx
  have h₂ := pairs_small g hy
  rw [← Nat.cast_add] at he
  exact (ZMod.val_natCast_of_lt (n:=P) (a:=z.1+z.2) (by omega)).symm.trans (congrArg ZMod.val he)

omit [NeZero P] in
theorem location (g : Gate A N Y v) (hp : P = 5*N) {t : ZMod P}
    (ht : 0 < counts A Y t) : 2*N < t.val ∧ t.val ≤ 4*N := by
  have he : 0 < (sums A t).card := by
    by_contra! h
    simp [counts,show (sums A t).card=0 by omega] at ht
  obtain ⟨z,hz⟩ := card_pos.mp he
  have hv := sum_val g hp hz
  have h := mem_product.mp (mem_filter.mp hz).1
  have h₁ := pairs_small g h.1
  have h₂ := pairs_small g h.2
  omega

theorem lower_a (g : Gate A N Y v) (hp : P = 5*N) {t : ZMod P} {τ : ℝ}
    (ht : τ < counts A Y t) : τ*P < (2:ℝ)*a t.val*log Y^4 := by
  have h : (sums A t).card ≤ 2*a t.val := by
    apply le_trans _ (fiber_le N (2*N) t.val)
    apply card_le_card
    intro z hz
    have hc := mem_product.mp (mem_filter.mp hz).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨g.small hc.1,g.small hc.2⟩,sum_val g hp hz⟩
  have hh : ((sums A t).card:ℝ) ≤ 2*a t.val := by exact_mod_cast h
  rw [counts,div_mul_eq_mul_div] at ht
  apply ((lt_div_iff₀ (by exact_mod_cast NeZero.pos P : (0:ℝ)<P)).mp ht).trans_le
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

end

end A239428.Spectrum
