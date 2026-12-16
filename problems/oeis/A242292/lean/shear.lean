import planeCount
namespace PrimeCollision.Plane
open Polynomial Finset ZeroGrid
open scoped Polynomial.Bivariate
noncomputable section

def shear (c : ℚ) (t : Point) : Point := (t.1+c*t.2,t.2)

theorem shear_exists (P : Finset Point) :
    ∃ c : ℚ, Set.InjOn (fun t : Point => t.1) ↑(P.image (shear c)) := by
  let S := (P ×ˢ P).image (fun t => (t.2.1-t.1.1)/(t.1.2-t.2.2))
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset S
  refine ⟨c,?_⟩
  intro s hs t ht he
  obtain ⟨s,hs1,rfl⟩ := mem_image.mp hs
  obtain ⟨t,ht1,rfl⟩ := mem_image.mp ht
  simp only [shear] at he
  apply Prod.ext he
  change s.2 = t.2
  by_contra h
  apply hc
  exact mem_image.mpr ⟨(s,t),mem_product.mpr ⟨hs1,ht1⟩,
    (div_eq_iff (sub_ne_zero.mpr h)).mpr (by linarith only [he])⟩

theorem shear_inj (c : ℚ) : Function.Injective (shear c) := by
  intro s t h
  simp only [shear,Prod.mk.injEq] at h
  exact Prod.ext (by linarith only [h.1,congrArg (c*·) h.2]) h.2

theorem shear_delta (P : Finset Point) (c : ℚ) :
    ((P.image (shear c)).offDiag.image delta).card ≤ (P.offDiag.image delta).card := by
  apply le_trans _ (card_image_le (s := P.offDiag.image delta) (f := shear c))
  apply card_le_card
  intro x hx
  obtain ⟨⟨s,t⟩,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨hs,ht,hne⟩ := mem_offDiag.mp hu
  obtain ⟨s',hs',es⟩ := mem_image.mp hs
  obtain ⟨t',ht',et⟩ := mem_image.mp ht
  change shear c s' = s at es
  change shear c t' = t at et
  subst s t
  have hne' : s' ≠ t' := fun he => hne (congrArg (shear c) he)
  refine mem_image.mpr ⟨delta (s',t'),mem_image.mpr ⟨(s',t'),
    mem_offDiag.mpr ⟨hs',ht',hne'⟩,rfl⟩,?_⟩
  ext <;> simp only [delta,shear,Prod.fst_sub,Prod.snd_sub]; ring

theorem shear_poly_ne (c : ℚ) {f : ℚ[X][Y]} (hf : f ≠ 0) :
    tx (C (-c)*X) f ≠ 0 := by
  intro h
  unfold tx at h
  have hh := (map_eq_zero_iff _ Bivariate.swap.injective).mp h
  rw [taylor_eq_zero] at hh
  exact hf ((map_eq_zero_iff _ Bivariate.swap.injective).mp hh)

def Aligned (s : Finset Point) : Prop :=
  (∃ a b : ℚ, ∀ t ∈ s, t.1 = a*t.2+b) ∨ (∃ b : ℚ, ∀ t ∈ s, t.2 = b)

theorem aligned_points {P : Finset Point} {H : ℕ} {f : ℚ[X][Y]}
    (hfew : (P.offDiag.image delta).card ≤ 8*P.card) (hbig : 128*H^2 ≤ P.card)
    (hf : f ≠ 0) (hdeg : 2*degX f + f.natDegree < H)
    (hz : ∀ t ∈ P, f.evalEval t.1 t.2 = 0) :
    ∃ s ⊆ P, H < s.card ∧ Aligned s := by
  obtain ⟨c,hc⟩ := shear_exists P
  have hcard := card_image_of_injective P (shear_inj c)
  have hdeg' : degX (tx (C (-c)*X) f) + (tx (C (-c)*X) f).natDegree < H := by
    have hu := tx_Y (C (-c)*X) f
    have hd := (natDegree_C_mul_le (-c) X).trans (natDegree_X_le)
    have he := Nat.mul_le_mul_left (degX f) hd
    rw [tx_X]
    omega
  have hz' : ∀ t ∈ P.image (shear c), (tx (C (-c)*X) f).evalEval t.1 t.2 = 0 := by
    intro t ht
    obtain ⟨t,ht1,rfl⟩ := mem_image.mp ht
    simp only [shear,tx_eval,eval_mul,eval_C,eval_X]
    rw [show t.1+c*t.2 + -c*t.2 = t.1 by ring]
    exact hz t ht1
  obtain ⟨a,b,hline⟩ := find_line hc (by rw [hcard]; exact (shear_delta P c).trans hfew)
    (by rwa [hcard]) (shear_poly_ne c hf) hdeg' hz'
  let Q := P.filter fun t => t.2 = a*(t.1+c*t.2)+b
  refine ⟨Q,filter_subset _ _,?_,?_⟩
  · rw [filter_image] at hline
    exact hline.trans_le card_image_le
  by_cases ha : a = 0
  · right
    refine ⟨b,fun t ht => ?_⟩
    simpa [ha] using (mem_filter.mp ht).2
  left
  refine ⟨1/a-c,-b/a,fun t ht => ?_⟩
  field_simp
  nlinarith only [(mem_filter.mp ht).2]



end
end PrimeCollision.Plane
