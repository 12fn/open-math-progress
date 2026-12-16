import TzFactor
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter

def tzInput (H : ℕ) := (Finset.range (H+1)) ×ˢ (Finset.range (H+1)) ×ˢ (Finset.range (H+1))

def tzBox (U H : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  let S := tzInput H
  S.image (fun z => (U/(z.1*z.2.1*z.2.2),z.1,z.2.1)) ∪
    S.image (fun z => (z.1,z.2.1,U/(z.1*z.2.1*z.2.2)))

lemma tz_box_card (U H : ℕ) :
    ((tzBox U H).card:ℝ) ≤ 2*((H:ℝ)+1)^3 := by
  have hs : (tzInput H).card = (H+1)*((H+1)*(H+1)) := by simp [tzInput]
  unfold tzBox
  dsimp only
  apply le_trans (Nat.cast_le.mpr ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)))
  rw [hs]
  push_cast
  exact le_of_eq (by ring)

lemma tz_encode {U p H a b c j : ℕ} (hu : 0<U) (hp : 0<p) (hd : p ∣ j)
    (he : U*p=a*b*c*j) (hs : a*j ≤ H*p) (ht : b*j ≤ H*p) :
    (c,a,b) ∈ tzBox U H ∧ (a,b,c) ∈ tzBox U H := by
  obtain ⟨l,rfl⟩ := hd
  have hu' : U = a*b*l*c := Nat.eq_of_mul_eq_mul_right hp (by rw [he];ring)
  have h0 := Nat.pos_of_mul_pos_right (hu' ▸ hu : 0<a*b*l*c)
  have ha := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right h0)
  have hl := Nat.pos_of_mul_pos_left h0
  have h1 : a*l ≤ H := (Nat.mul_le_mul_right_iff hp).mp (by rw [mul_assoc,mul_comm l];exact hs)
  have h2 : b*l ≤ H := (Nat.mul_le_mul_right_iff hp).mp (by rw [mul_assoc,mul_comm l];exact ht)
  have h3 : (a,b,l) ∈ tzInput H := by
    simp only [tzInput,mem_product,Finset.mem_range,Nat.lt_succ_iff]
    exact ⟨(Nat.le_mul_of_pos_right _ hl).trans h1,(Nat.le_mul_of_pos_right _ hl).trans h2,
      (Nat.le_mul_of_pos_left _ ha).trans h1⟩
  have h4 : U/(a*b*l)=c := by rw [hu',Nat.mul_div_cancel_left _ h0]
  unfold tzBox
  simp only [Finset.mem_union]
  refine ⟨.inl ?_,.inr ?_⟩ <;> exact mem_image.mpr ⟨_,h3,by simp only [h4]⟩
