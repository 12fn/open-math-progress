import RectBase4
namespace FourSquareRefinement.BoxCount
open Finset
variable {L M R x y : ℕ}

def slots (L : ℕ) :=
  let h := (4*L+3)/5
  let m := (3*L+2)/5
  (rect h h ∪ rect m L) ∪ rect L m

lemma P_symm (x y : ℤ) : P x y=P y x := by unfold P; ring

lemma union_size {h m : ℕ} (hm : m≤h) (hh : h≤L) :
    (#((rect h h ∪ rect m L) ∪ rect L m):ℤ)=P h h+2*P m L-2*P m h := by
  have ha : rect h h ∩ rect m L = rect m h := by
    ext ⟨i,j⟩
    simp only [clean,mem_inter]
    omega
  have hb : (rect h h ∪ rect m L) ∩ rect L m=rect h m := by
    ext ⟨i,j⟩
    simp only [clean,mem_inter,mem_union]
    omega
  have he := card_union_add_card_inter (rect h h) (rect m L)
  have he' := card_union_add_card_inter (rect h h ∪ rect m L) (rect L m)
  rw [ha] at he
  rw [hb] at he'
  have he1 : (#(rect h m):ℤ)=P m h := by rw [rect_size,P_symm]
  have he2 : (#(rect L m):ℤ)=P m L := by rw [rect_size,P_symm]
  have hu := rect_size h h
  have hv := rect_size m L
  have hw := rect_size m h
  omega

lemma slots_bound (L : ℕ) : 7*(4 * #(slots L)+4)≤18*L^2+84 := by
  have hu := union_size (L:=L) (m:=(3*L+2)/5) (h:=(4*L+3)/5) (by omega) (by omega)
  change (#(slots L):ℤ)=_ at hu
  rw [show (((3*L+2)/5:ℕ):ℤ)=low L by unfold low; omega,
    show (((4*L+3)/5:ℕ):ℤ)=high L by unfold high; omega] at hu
  have hv := gap_nonneg L
  unfold gap at hv
  rw [← hu] at hv
  zify
  linarith

lemma in_slots {i j : ℕ} (hr : (i+1)^2+(j+1)^2 ≤ R)
    (h2 : ¬(2 ∣ i+1 ∧ 2 ∣ j+1)) (h3 : ¬(3 ∣ i+1 ∧ 3 ∣ j+1)) :
    (i,j) ∈ slots R.sqrt := by
  have hl := Nat.lt_succ_sqrt' R
  have hi : i<R.sqrt := by by_contra! h; nlinarith
  have hj : j<R.sqrt := by by_contra! h; nlinarith
  have ht : i<(4*R.sqrt+3)/5 ∨ j<(3*R.sqrt+2)/5 := by
    by_contra! hn
    have h1 : 4*(R.sqrt+1)≤5*(i+1) := by omega
    have h4 : 3*(R.sqrt+1)≤5*(j+1) := by omega
    nlinarith [Nat.pow_le_pow_left h1 2,Nat.pow_le_pow_left h4 2]
  have ht' : j<(4*R.sqrt+3)/5 ∨ i<(3*R.sqrt+2)/5 := by
    by_contra! hn
    have h1 : 4*(R.sqrt+1)≤5*(j+1) := by omega
    have h4 : 3*(R.sqrt+1)≤5*(i+1) := by omega
    nlinarith [Nat.pow_le_pow_left h1 2,Nat.pow_le_pow_left h4 2]
  simp only [slots,mem_union,clean]
  tauto


end FourSquareRefinement.BoxCount
