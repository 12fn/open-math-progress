import BoxCriteria4
namespace FourSquareRefinement.Boxes
open Finset QuarticEdge
variable {p q K R D N : ℕ} {v : ZMod p} {x y a b u w : ℤ}

noncomputable def box (a b : ℤ) := Ioc a b ×ˢ Ioc a b
noncomputable def value (v : ZMod p) (z : ℤ × ℤ) := (z.1:ZMod p)-v*z.2
noncomputable def fiber (v r : ZMod p) (a b : ℤ) := (box a b).filter fun z => value v z=r
noncomputable def count (v : ZMod p) (K : ℕ) := #(fiber v 0 0 K)

lemma box_card (a b : ℤ) : #(box a b)=(b-a).toNat^2 := by
  rw [box,card_product,Int.card_Ioc,sq]

lemma translate (h : covers v D) {c d : ℤ} (h₁ : c+D≤a) (h₂ : b+D≤d) (r s : ZMod p) :
    #(fiber v r a b) ≤ #(fiber v s c d) := by
  obtain ⟨x,y,hx,hy,he⟩ := h (s-r)
  rw [abs_le] at hx hy
  apply card_le_card_of_injOn (fun z => (z.1+x,z.2+y))
  · rintro ⟨i,j⟩ hz
    change (i,j) ∈ fiber v r a b at hz
    change (i+x,j+y) ∈ fiber v s c d
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hz).1
    have he' : (i:ZMod p)-v*j=r := (mem_filter.mp hz).2
    have hi := mem_Ioc.mp hi
    have hj := mem_Ioc.mp hj
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr (by dsimp at *;omega),mem_Ioc.mpr (by dsimp at *;omega)⟩,?_⟩
    simp only [value,Int.cast_add]
    linear_combination he+he'
  rintro ⟨i,j⟩ _ ⟨k,l⟩ _ h
  simpa using h

lemma total [NeZero p] (v : ZMod p) (a b : ℤ) :
    ∑ r : ZMod p, #(fiber v r a b)= (b-a).toNat^2 := by
  unfold fiber
  rw [sum_card_fiberwise_eq_card_filter]
  simp [box_card]

lemma upper [NeZero p] (h : covers v D) (K : ℕ) :
    p*count v K ≤ (K+2*D)^2 := by
  have hh := sum_le_sum (s:=univ) (fun r _ =>
    translate (a:=0) (b:=K) (c:=-(D:ℤ)) (d:=K+D) h (by omega) le_rfl 0 r)
  rw [total,sum_const,card_univ,ZMod.card,smul_eq_mul] at hh
  unfold count
  rwa [show ((K:ℤ)+D- -D).toNat=K+2*D by omega] at hh

lemma lower [NeZero p] (h : covers v D) (K : ℕ) :
    (K-2*D)^2 ≤ p*count v K := by
  have hh := sum_le_sum (s:=univ) (fun r _ =>
    translate (a:=D) (b:=(K:ℤ)-D) (c:=0) (d:=K) h (by omega) (by omega) r 0)
  rw [total,sum_const,card_univ,ZMod.card,smul_eq_mul] at hh
  unfold count
  rwa [show ((K:ℤ)-D-D).toNat=K-2*D by omega] at hh


end FourSquareRefinement.Boxes
