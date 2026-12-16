import TightDir
namespace FourSquareRefinement.Sieve
open Finset

noncomputable def halfChart (p : ℕ) [Fact p.Prime] (q L : ℕ) : Finset (ZMod p) :=
  (univ ×ˢ (Icc (0:ℤ) (L.sqrt:ℤ) ×ˢ interval L)).image fun a : Bool × ℤ × ℤ =>
    let u := (generator q).1
    let w := chooseSign a.1 (generator q).2
    ((u*a.2.1-w*a.2.2:ℤ):ZMod p)/((w*a.2.1+u*a.2.2:ℤ):ZMod p)

lemma halfChart_bound (p : ℕ) [Fact p.Prime] (q L : ℕ) :
    #(halfChart p q (7*L/6)) ≤ 5*L+34 := by
  let R := 7*L/6
  refine le_trans card_image_le ?_
  rw [card_product,card_product,card_univ,Fintype.card_bool]
  have hc : #(interval R) = 2*R.sqrt+1 := by rw [interval,Int.card_Icc]; omega
  have hd : #(Icc (0:ℤ) (R.sqrt:ℤ)) = R.sqrt+1 := by rw [Int.card_Icc]; omega
  rw [hc,hd]
  have hk : 6*(R.sqrt*R.sqrt) ≤ 7*L :=
    (Nat.mul_le_mul_left 6 (Nat.sqrt_le R)).trans (Nat.mul_div_le _ _)
  have ht : 42*R.sqrt ≤ 2*(R.sqrt*R.sqrt)+222 := by
    rcases le_total (2*R.sqrt) 21 with h|h <;> nlinarith
  nlinarith

variable {p : ℕ} [Fact p.Prime]

lemma chartMem {q L : ℕ} (b : Bool) (c e : ℤ) (h : c^2+e^2 ≤ (L:ℤ)) :
    let u := (generator q).1
    let w := chooseSign b (generator q).2
    ((u*c-w*e:ℤ):ZMod p)/((w*c+u*e:ℤ):ZMod p) ∈ halfChart p q L := by
  have hh (a d : ℤ) (ha : 0 ≤ a) (hs : a^2+d^2 ≤ (L:ℤ)) :
      (b,a,d) ∈ (univ ×ˢ (Icc (0:ℤ) (L.sqrt:ℤ) ×ˢ interval L)) := by
    have hm := (mem_Icc.mp (show a ∈ interval L from interval_mem
      (by nlinarith [sq_nonneg d]))).2
    exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_Icc.mpr ⟨ha,hm⟩,
      interval_mem (by nlinarith [sq_nonneg a])⟩⟩
  rcases le_total 0 c with hc|hc
  · exact mem_image.mpr ⟨(b,c,e),hh _ _ hc h,rfl⟩
  refine mem_image.mpr ⟨(b,-c,-e),hh _ _ (by omega) (by simpa),?_⟩
  dsimp only
  rw [show (generator q).1 * -c - chooseSign b (generator q).2 * -e =
    -((generator q).1*c-chooseSign b (generator q).2*e) by ring,
    show chooseSign b (generator q).2 * -c + (generator q).1 * -e =
    -(chooseSign b (generator q).2*c+(generator q).1*e) by ring]
  rw [Int.cast_neg,Int.cast_neg,neg_div_neg_eq]

end FourSquareRefinement.Sieve
