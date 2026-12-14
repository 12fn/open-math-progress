import D23
namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


theorem components (A : Finset ℕ) {m n : ℕ} (hm : m.Coprime n) :
    (support A (m*n)).card ≤ (support A m).card*(support A n).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun x => (x%m,x%n))
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨mem_image.mpr ⟨x,hx,(Nat.mod_mod_of_dvd _ (dvd_mul_right m n)).symm⟩,
      mem_image.mpr ⟨x,hx,(Nat.mod_mod_of_dvd _ (dvd_mul_left n m)).symm⟩⟩
  · intro x hx y hy he
    have hh := (Nat.modEq_and_modEq_iff_modEq_mul hm (a := x) (b := y)).mp
      ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    unfold Nat.ModEq at hh
    rwa [Nat.mod_mod,Nat.mod_mod] at hh

theorem product_support (A : Finset ℕ) {T : Finset ℕ} (ht : (T:Set ℕ).Pairwise Nat.Coprime) :
    (support A (∏ q ∈ T, q)).card ≤ ∏ q ∈ T, (support A q).card := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact (Nat.mod_one a).trans (Nat.mod_one b).symm
  | @insert q T h ih =>
    have hs : q.Coprime (∏ i ∈ T, i) := Nat.coprime_prod_right_iff.mpr fun i hi =>
      ht (mem_insert_self ..) (mem_insert_of_mem hi) (by rintro rfl;contradiction)
    rw [prod_insert h,prod_insert h]
    exact (components A hs).trans (Nat.mul_le_mul_left _
      (ih fun _ hx _ hy => ht (mem_insert_of_mem hx) (mem_insert_of_mem hy)))

theorem core_support (A : Finset ℕ) {T : Finset ℕ} (ht : (T:Set ℕ).Pairwise Nat.Coprime)
    (hb : ∀ q ∈ T, 4*(fat A T.card q).card ≤ 3*q) :
    4^T.card * (support (core A T) (∏ q ∈ T,q)).card ≤ 3^T.card*(∏ q ∈ T,q) := by
  have hs (q) (hq : q ∈ T) : 4*(support (core A T) q).card ≤ 3*q := by
    apply le_trans _ (hb q hq)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,he⟩ := mem_sdiff.mp hz
    by_contra hn
    exact he (mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨ha,hn⟩⟩)
  have h := Finset.prod_le_prod' hs
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const] at h
  exact (Nat.mul_le_mul_left _ (product_support _ ht)).trans h

end A239428.Classes
