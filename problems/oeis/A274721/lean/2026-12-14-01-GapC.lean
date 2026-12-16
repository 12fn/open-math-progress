import GapB
namespace OMA.A274721.Gap
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Interpolation.PrimeFactor
open OMA.A274721.Bands (Rows E Cell index e_inj inj_index group place rows_card integral
  numerator common shared pay numerator_prod)
open OMA.A274721.Rotation (card_col)
variable {K Q p n : ℕ}

def scale (c : GaussianInt) (r : Rows Q) (v : Bool) : GaussianInt :=
  if v then numerator c r else 1

theorem split_integral (c : GaussianInt) (f : Col K ↪ Rows Q) :
    ((integral Q K c).submatrix f id).det =
      ∑ b : Col K → Bool, (∏ i, scale c (f i) (b i)) * (block (E ∘ f) b).det := by
  apply split_rows _ (fun i => half K (E (f i))) (fun i => scale c (f i))
  intro i
  rw [Fintype.sum_bool]
  funext j
  cases j <;> simp [integral,half,side,order,scale]

theorem scalar_factor (hq : 800000 ≤ Q) (hk : K+72=36*Q)
    (c : GaussianInt) (f : Col K ↪ Rows Q) (b : Col K → Bool)
    (hne : (block (E ∘ f) b).det ≠ 0) :
    common Q K c ∣ ∏ i, scale c (f i) (b i) := by
  rw [Matrix.det_apply'] at hne
  obtain ⟨σ,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hr (i : Fin K) : b (σ (Sum.inr i)) = true := by
    have h := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hs).2 (Sum.inr i) (Finset.mem_univ _)
    cases e : b (σ (Sum.inr i))
    · simp [block,half,side,e] at h
    · rfl
  rw [← Equiv.prod_comp σ (fun i => scale c (f i) (b i)),Fintype.prod_sum_type]
  apply dvd_mul_of_dvd_right
  let g : Fin K ↪ Rows Q := Function.Embedding.inr.trans (σ.toEmbedding.trans f)
  simp only [scale,hr,if_true]
  exact numerator_prod hq hk c g

theorem joint_factor (hq : 800000 ≤ Q) (hk : K+72=36*Q)
    (c : GaussianInt) (f : Col K ↪ Rows Q) (t : Finset ℕ) (w : ℕ → ℕ)
    (ht : ∀ p ∈ t, p.Prime)
    (hs : ∀ p ∈ t, ∃ s, w p ≤ gain p (E ∘ f) s) :
    common Q K c * (↑(∏ p ∈ t, p^(w p)) : GaussianInt) ∣
      ((integral Q K c).submatrix f id).det := by
  rw [split_integral]
  apply Finset.dvd_sum
  intro b _
  by_cases e : (block (E ∘ f) b).det = 0
  · rw [e,mul_zero]; exact dvd_zero _
  apply mul_dvd_mul (scalar_factor hq hk c f b e)
  simp only [Nat.cast_prod,Nat.cast_pow]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq' h
    exact (cop (ht p hp) (ht q hq') h).pow
  · intro p hp
    obtain ⟨s,h⟩ := hs p hp
    exact (pow_dvd_pow _ h).trans (block_factor (ht p hp) _ _ _)

end
end OMA.A274721.Gap
