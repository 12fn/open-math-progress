import RectDisc4
namespace FourSquareRefinement.BoxCount
open Finset
variable {L M R x y : ℕ}

def support (L : ℕ) : Finset (ℤ × ℤ) :=
  insert (0,1) (insert (1,0)
    ((univ ×ˢ slots L).image fun t : Bool × ℕ × ℕ =>
      ((t.2.1:ℤ)+1,Sieve.chooseSign t.1 ((t.2.2:ℤ)+1))))

lemma support_size (L : ℕ) : 7*(2 * #(support L)) ≤ 18*L^2+84 := by
  let v : Bool × ℕ × ℕ → ℤ × ℤ := fun t =>
    ((t.2.1:ℤ)+1,Sieve.chooseSign t.1 ((t.2.2:ℤ)+1))
  let U := (univ ×ˢ slots L).image v
  have hi : #U≤2 * #(slots L) := by
    apply card_image_le.trans
    rw [card_product,card_univ,Fintype.card_bool]
  have h1 := card_insert_le (1,0) U
  have h2 := card_insert_le (0,1) (insert (1,0) U)
  change #(support L) ≤ _ at h2
  have ht := slots_bound L
  omega

lemma enter {a b : ℤ} (ha : 0<a) (hb : b≠0) (hr : a^2+b^2≤(R:ℤ))
    (h2 : ¬(2 ∣ a ∧ 2 ∣ b)) (h3 : ¬(3 ∣ a ∧ 3 ∣ b)) :
    (a,b) ∈ support R.sqrt := by
  obtain ⟨i,hi⟩ : ∃ i : ℕ, a=(i:ℤ)+1 := ⟨a.natAbs-1,by omega⟩
  obtain ⟨j,hj⟩ : ∃ j : ℕ, |b|=(j:ℤ)+1 := ⟨b.natAbs-1,by rw [← Int.natCast_natAbs]; omega⟩
  have hs : (i,j) ∈ slots R.sqrt := by
    apply in_slots
    · zify; rw [← hi,← hj,sq_abs]; exact hr
    · rcases abs_choice b with h|h <;> omega
    rcases abs_choice b with h|h <;> omega
  have hv : ∃ t : Bool, Sieve.chooseSign t ((j:ℤ)+1)=b := by
    rcases abs_choice b with he|he
    · exact ⟨true,by simp [Sieve.chooseSign,← hj,he]⟩
    exact ⟨false,by simp [Sieve.chooseSign,← hj,he]⟩
  obtain ⟨t,ht⟩ := hv
  exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr
    ⟨(t,i,j),mem_product.mpr ⟨mem_univ _,hs⟩,Prod.ext hi.symm ht⟩))


end FourSquareRefinement.BoxCount
