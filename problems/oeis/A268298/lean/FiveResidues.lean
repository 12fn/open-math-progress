import FiveRelative
open Finset OMA.S_oeis_a268298
namespace A268298

def fiveR (j : ℕ) (Y Z q : ℤ) : Prop :=
  ∀ m : Fin 3, (3:ℤ)^m.val ∣ q*(q-1)*(5*q+1) →
    (3:ℤ)^m.val ∣ Y*20*(5*q+1) → (3:ℤ)^m.val ∣ Z*4*(q-1) →
    (3:ℤ)^(j+1+m.val) ∣ q*(q-1)*(5*q+1)+Y*20*(5*q+1)+Z*4*(q-1)

lemma fiveR_test : ∀ a : Fin 81, ¬3 ∣ a.val →
    ¬fiveR 0 1 2 a.val ∧ ¬fiveR 1 (-3432) 7140 a.val ∧ ¬fiveR 1 (-3432) 7770 a.val := by
  unfold fiveR
  decide +kernel

lemma fiveR_reduce {q j : ℕ} {Y Z : ℤ} (hj : j ≤ 1) (h : fiveR j Y Z q) :
    fiveR j Y Z ↑(q%81) := by
  have he : (q:ℤ) ≡ ↑(q%81) [ZMOD (3:ℤ)^4] := by
    norm_num [Int.ModEq,Int.natCast_emod]
  have h1 := (he.mul (he.sub_right 1)).mul ((he.mul_left 5).add_right 1)
  have h2 := ((he.mul_left 5).add_right 1).mul_left (Y*20)
  have h3 := (he.sub_right 1).mul_left (Z*4)
  intro m hx hy hz
  have hd := pow_dvd_pow (3:ℤ) (show m.val ≤ 4 by omega)
  have hh := h m ((h1.of_dvd hd).dvd_iff.mpr hx) ((h2.of_dvd hd).dvd_iff.mpr hy)
    ((h3.of_dvd hd).dvd_iff.mpr hz)
  exact ((((h1.add h2).add h3).of_dvd (pow_dvd_pow _ (by omega : j+1+m.val≤4))).dvd_iff).mp hh
