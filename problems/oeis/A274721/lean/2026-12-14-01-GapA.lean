import Check12
namespace OMA.A274721.Gap
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Interpolation.PrimeFactor
open OMA.A274721.Bands (Rows E Cell index e_inj inj_index group place rows_card integral
  numerator common shared pay numerator_prod)
open OMA.A274721.Rotation (card_col)
variable {K Q p n : ℕ}

def order : Col K → ℕ := Sum.elim Fin.val Fin.val
def side : Col K → Bool := Sum.elim (fun _ => false) (fun _ => true)

theorem pair_inj {i j : Col K} (h : side i = side j) (ho : order i = order j) : i = j := by
  cases i <;> cases j <;> simp_all [order,side,Fin.ext_iff]

theorem order_lt (j : Col K) : order j < K := by cases j <;> exact Fin.isLt _

theorem few_high (p : ℕ) (s : Finset (Col K)) (σ : Equiv.Perm (Col K)) :
    (s.filter fun i => ¬ order (σ i) < p).card ≤ 2*(K-p) := by
  let t := (Finset.univ : Finset Bool) ×ˢ Finset.range (K-p)
  have h : (s.filter fun i => ¬ order (σ i) < p).card ≤ t.card := by
    apply Finset.card_le_card_of_injOn (fun i => (side (σ i), order (σ i) - p))
    · intro i hi
      have := (Finset.mem_filter.mp hi).2
      have := order_lt (σ i)
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr (by dsimp;omega)⟩
    · intro i hi j hj eq
      have := (Finset.mem_filter.mp hi).2
      have := (Finset.mem_filter.mp hj).2
      apply σ.injective
      apply pair_inj (congrArg Prod.fst eq)
      have e : order (σ i) - p = order (σ j) - p := congrArg Prod.snd eq
      omega
  simpa [t] using h

theorem residual_factor {M : Matrix (Col K) (Col K) GaussianInt} (p : ℕ)
    (s : Finset (Col K)) (h : ∀ i ∈ s, ∀ j, order j < p → (p:GaussianInt) ∣ M i j) :
    (p:GaussianInt)^(s.card-2*(K-p)) ∣ M.det := by
  rw [← Matrix.det_transpose,Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  let u := s.filter fun i => order (σ i) < p
  have hc : s.card-2*(K-p) ≤ u.card := by
    have := few_high p s σ
    have ha := Finset.card_filter_add_card_filter_not (s:=s) (fun i => order (σ i) < p)
    unfold u
    omega
  apply (pow_dvd_pow (p:GaussianInt) hc).trans
  rw [← Finset.prod_const]
  apply dvd_trans _ (Finset.prod_dvd_prod_of_subset u Finset.univ _ (Finset.subset_univ _))
  apply Finset.prod_dvd_prod_of_dvd
  intro i hi
  exact h i (Finset.mem_filter.mp hi).1 _ (Finset.mem_filter.mp hi).2

def half (K e : ℕ) (b : Bool) (j : Col K) : GaussianInt :=
  if side j = b then (e.choose (order j) : GaussianInt) else 0

theorem half_sub (hp : p.Prime) (e : ℕ) (b : Bool) (j : Col K) (hj : order j < p) :
    (p:GaussianInt) ∣ half K e b j - half K (e%p) b j := by
  obtain ⟨U,h⟩ := residue_binomial hp e
  unfold half
  split
  · rw [h _ hj,add_sub_cancel_left]
    exact dvd_mul_right _ _
  · simp

end
end OMA.A274721.Gap
