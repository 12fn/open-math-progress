import V17
open OMA.S_oeis_a262954
namespace A262954.Shorten
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open Moments (seen)
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b X Y Z M N U V d s t L : ℕ} {S T : Finset ℕ}
variable {A K R : ℕ} {v w u z : ℝ}
open RootMoment (Grid drift bias coef coef_pos variance entry major var_nn)

def forced (n r p : ℕ) : Prop :=
    (∃ a m, Strip n r p a m) ∧ ∀ a m, Strip n r p a m → Excess n p r (line a m (r^3))

theorem outside :
    ∃ (A J : ℕ) (c : ℝ), 0 < c ∧ ∀ X ≥ J,
      ((scarce A X).card:ℝ)^2 ≤ c * X * Real.log X^16 ∧
      ∀ n ∈ Icc J X, n ∉ scarce A X → ¬GoalAt n →
        ∃ r, first n r ∧ (r^23)^48 ≤ n^23 ∧ plentiful A n r ∧
          (available n r).Nonempty ∧ ∀ p ∈ available n r, forced n r p := by
  obtain ⟨A,h⟩ := enough
  obtain ⟨Y,J,hJ⟩ := locate
  refine ⟨A,J+A^48,(fullCost A)^2 * 2^48 + 1,by positivity,fun X hx => ⟨?_,?_⟩⟩
  · exact (thin h (by omega : A^48 ≤ X)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _))
        (by positivity))
  intro n hn hs hf
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  obtain ⟨r,hy,hr,_,h₀,hw,hm⟩ := hJ n (by omega)
  have ha : plentiful A n r :=
    of_not_not fun hh => hs (mem_filter.mpr ⟨mem_range.mpr (by omega),r,h₀,hh⟩)
  refine ⟨r,h₀,?_,ha,?_,?_⟩
  · rw [← pow_mul,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left ((show r^48 ≤ 16*r^48 by omega).trans h₀.1) 23
  · by_contra he
    have h₁ : 0 < (r:ℝ)^3 := by have := hy.pos; positivity
    unfold plentiful at ha
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero,mul_zero] at ha
    exact h₁.not_ge ha
  intro p hp
  obtain ⟨hp,hs⟩ := mem_filter.mp hp
  exact ⟨hs.build (by omega) (mem_primes.mp hp).2.2 hw,fun _ _ g => g.force hw hm hy (by omega) hf⟩

#print axioms outside

end
end A262954.Shorten
