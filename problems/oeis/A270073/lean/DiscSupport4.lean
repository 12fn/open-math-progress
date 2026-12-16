import DiscTile4
namespace FourSquareRefinement.Disc
open Finset
variable {L M R x y : ℕ}

def support (L : ℕ) : Finset (ℤ × ℤ) :=
  insert (0,1) (insert (1,0)
    ((univ ×ˢ tiles L).image fun t : Bool × ℕ × ℕ =>
      ((t.2.1:ℤ)+1,Sieve.chooseSign t.1 ((t.2.2:ℤ)+1))))

lemma support_size (L : ℕ) : 2 * #(support L) ≤ 4* #(tiles L)+4 := by
  let v : Bool × ℕ × ℕ → ℤ × ℤ := fun t =>
    ((t.2.1:ℤ)+1,Sieve.chooseSign t.1 ((t.2.2:ℤ)+1))
  let U := (univ ×ˢ tiles L).image v
  have hi : #U≤2 * #(tiles L) := by
    apply card_image_le.trans
    rw [card_product,card_univ,Fintype.card_bool]
  have h1 := card_insert_le (1,0) U
  have h2 := card_insert_le (0,1) (insert (1,0) U)
  change #(support L) ≤ _ at h2
  omega

lemma enter {a b : ℤ} (ha : 0<a) (hb : b≠0) (hr : a^2+b^2≤(R:ℤ))
    (h2 : ¬(2 ∣ a ∧ 2 ∣ b)) (h3 : ¬(3 ∣ a ∧ 3 ∣ b)) (h5 : ¬(5 ∣ a ∧ 5 ∣ b)) :
    (a,b) ∈ support R := by
  obtain ⟨i,hi⟩ : ∃ i : ℕ, a=(i:ℤ)+1 := ⟨a.natAbs-1,by omega⟩
  obtain ⟨j,hj⟩ : ∃ j : ℕ, |b|=(j:ℤ)+1 := ⟨b.natAbs-1,by rw [← Int.natCast_natAbs]; omega⟩
  have hs : (i,j) ∈ tiles R := by
    apply tile_mem
    · zify; rw [← hi,← hj,sq_abs]; exact hr
    · rcases abs_choice b with h|h <;> omega
    · rcases abs_choice b with h|h <;> omega
    rcases abs_choice b with h|h <;> omega
  have hv : ∃ t : Bool, Sieve.chooseSign t ((j:ℤ)+1)=b := by
    rcases abs_choice b with he|he
    · exact ⟨true,by simp [Sieve.chooseSign,← hj,he]⟩
    exact ⟨false,by simp [Sieve.chooseSign,← hj,he]⟩
  obtain ⟨t,ht⟩ := hv
  exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr
    ⟨(t,i,j),mem_product.mpr ⟨mem_univ _,hs⟩,Prod.ext hi.symm ht⟩))


lemma normalize (c e : ℤ) (hr : c^2+e^2≤(R:ℤ)) :
    ∃ a b m : ℤ, (a,b) ∈ support R ∧ c=m*a ∧ e=m*b := by
  by_cases hc : c=0
  · exact ⟨0,1,e,by simp [support],by simp [hc],by simp⟩
  by_cases he : e=0
  · exact ⟨1,0,c,by simp [support],by simp,by simp [he]⟩
  obtain ⟨m,a,b,u,v,hc',he',hu⟩ := Spin.splitPair c e
  rw [hc'] at hc
  rw [he'] at he
  have hm := left_ne_zero_of_mul hc
  have ha := right_ne_zero_of_mul hc
  have hb := right_ne_zero_of_mul he
  have hp : 1≤ m^2 := by have := sq_pos_of_ne_zero hm; omega
  have hh : a^2+b^2≤(R:ℤ) := by
    rw [hc',he',mul_pow,mul_pow] at hr
    nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg a),mul_le_mul_of_nonneg_right hp (sq_nonneg b)]
  obtain ⟨h₂,h₃⟩ := BoxCount.units hu
  have h₅ : ¬(5 ∣ a ∧ 5 ∣ b) := by
    rintro ⟨ha,hb⟩
    have he : (5:ℤ) ∣ 1 := hu ▸ dvd_add (dvd_mul_of_dvd_right ha u) (dvd_mul_of_dvd_right hb v)
    exact (by decide : ¬(5:ℤ) ∣ 1) he
  rcases lt_or_gt_of_ne ha with hn|hn
  · exact ⟨-a,-b,-m,enter (by omega) (by omega) (by simpa using hh)
      (by simpa using h₂) (by simpa using h₃) (by simpa using h₅),by simpa using hc',by simpa using he'⟩
  exact ⟨a,b,m,enter hn hb hh h₂ h₃ h₅,hc',he'⟩


end FourSquareRefinement.Disc
