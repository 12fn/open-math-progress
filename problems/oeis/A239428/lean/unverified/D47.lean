import D46
namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


theorem orientation (g : Gate A N Y v) (hp : P=5*N) (t : ZMod P) :
    (differences A t).card ≤ (rows A t.val).card ∨
    (differences A t).card ≤ (rows A (-t).val).card := by
  by_cases ht : t.val ≤ 2*N
  · exact Or.inl (small_side g hp ht)
  right
  rcases (differences A t).eq_empty_or_nonempty with he|⟨⟨x,y⟩,hx⟩
  · simp [he]
  have hn : (-t).val ≤ 2*N := by
    obtain ⟨h,he⟩ := mem_filter.mp hx
    obtain ⟨hx,hy⟩ := mem_product.mp h
    change (x:ZMod P)-y=t at he
    have := pairs_small g hx
    have := pairs_small g hy
    rcases le_total y x with h'|h'
    · rw [← Nat.cast_sub h'] at he
      rw [← he,ZMod.val_natCast_of_lt (by omega)] at ht
      omega
    · rw [← he,neg_sub,← Nat.cast_sub h',ZMod.val_natCast_of_lt (by omega)]
      omega
  apply le_trans _ (small_side g hp hn)
  apply card_le_card_of_injOn Prod.swap
  · rintro ⟨x,y⟩ h
    obtain ⟨h,he⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,by rw [← he,neg_sub];rfl⟩
  · exact Prod.swap_injective.injOn

theorem transport (g : Gate A N Y v) (hp : P=5*N) (f : ℕ → ℝ)
    (hf : Monotone f) (h₀ : ∀ x, 0 ≤ f x) :
    (∑ t : ZMod P, f (differences A t).card) ≤ 2*∑ d ∈ Icc 0 (5*N), f (rows A d).card := by
  let F := fun t : ZMod P => f (rows A t.val).card
  have ht (t : ZMod P) (_ : t ∈ univ) : f (differences A t).card ≤ F t + F (-t) := by
    rcases orientation g hp t with h|h
    · exact (hf h).trans (le_add_of_nonneg_right (h₀ _))
    · exact (hf h).trans (le_add_of_nonneg_left (h₀ _))
  apply (sum_le_sum ht).trans
  have he : (∑ t, F (-t)) = ∑ t, F t := Equiv.sum_comp (Equiv.neg (ZMod P)) F
  rw [sum_add_distrib,he,← two_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hs : univ.image (ZMod.val : ZMod P → ℕ) ⊆ Icc 0 (5*N) := by
    intro x hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨by omega,by have := t.val_lt;omega⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => h₀ _))
  rw [sum_image (ZMod.val_injective P).injOn]

end

end A239428.Spectrum
