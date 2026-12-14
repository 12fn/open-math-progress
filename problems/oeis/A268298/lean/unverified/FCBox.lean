import FCMain
open Finset OMA.S_oeis_a268298
namespace A268298

def fcInput (U C : ℕ) := U.divisors ×ˢ Icc 1 (18*C) ×ˢ Icc 1 (18*C)

def fcBox (U C : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  let S := fcInput U C
  S.image (fun z => (z.1,U/(z.1*z.2.1),z.2.2)) ∪
    S.image (fun z => (z.2.2,z.1,U/(z.1*z.2.1))) ∪
    S.image (fun z => (z.1,z.2.2,U/(z.1*z.2.1)))

lemma fc_box_card (U C : ℕ) :
    ((fcBox U C).card:ℝ) ≤ 3*(18*(C:ℝ))^2*U.divisors.card := by
  have hs : (fcInput U C).card = U.divisors.card * (18*C * (18*C)) := by
    simp [fcInput]
  unfold fcBox
  dsimp only
  apply le_trans (Nat.cast_le.mpr ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) card_image_le)))
  rw [hs]
  push_cast
  exact le_of_eq (by ring)

lemma fc_encode {U p C a b c j : ℕ} (hu : 0<U) (hp : 0<p) (hd : p ∣ j)
    (he : U*p=a*b*c*j) (hs : c*j ≤ 18*C*p) :
    (a,b,c) ∈ fcBox U C ∧ (c,a,b) ∈ fcBox U C ∧ (a,c,b) ∈ fcBox U C := by
  obtain ⟨l,rfl⟩ := hd
  have hu' : U = a*(c*l)*b := Nat.eq_of_mul_eq_mul_right hp (by rw [he];ring)
  have hc : 0<c*l := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right (hu' ▸ hu : 0<a*(c*l)*b))
  have ha : 0<a := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right (hu' ▸ hu : 0<a*(c*l)*b))
  have hl : 0<l := Nat.pos_of_mul_pos_left hc
  have h1 : c*l ≤ 18*C := (Nat.mul_le_mul_right_iff hp).mp (by rw [mul_assoc,mul_comm l];exact hs)
  have h2 : c ≤ 18*C := (Nat.le_mul_of_pos_right _ hl).trans h1
  have hd' : a ∣ U := by rw [hu',mul_assoc];exact dvd_mul_right _ _
  have h3 : (a,c*l,c) ∈ fcInput U C := mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd',hu.ne'⟩,
    mem_product.mpr ⟨mem_Icc.mpr ⟨hc,h1⟩,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_right hc,h2⟩⟩⟩
  have h4 : U/(a*(c*l))=b := by rw [hu',Nat.mul_div_cancel_left _ (by positivity)]
  unfold fcBox
  simp only [mem_union]
  refine ⟨.inl (.inl ?_),.inl (.inr ?_),.inr ?_⟩ <;>
    exact mem_image.mpr ⟨_,h3,by simp only [h4]⟩
