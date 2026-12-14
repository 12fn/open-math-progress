import ReflectBase
open Finset OMA.S_oeis_a268298
namespace A268298


lemma reflect_eq {p b r i : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hi : 0 < i) (hb : i < p^b) :
    let x := p^(b+r)
    let y := p^b
    (p:ℤ)^(r+1) ∣ reflD x y i ∧
    (i:ℤ)*reflD x y i ≡ (p:ℤ)^(b+r) [ZMOD (p:ℤ)^(b+(r+1))] ∧
    (i:ℤ)*reflS x y i ≡ (p:ℤ)^b * reflD x y i [ZMOD (p:ℤ)^(b+(r+2))] ∧
    (p:ℤ)^(r+2) ∣ reflS x y i := by
  dsimp only
  have h := reflect_first hp hr hi hb
  have g := reflect_first (b:=b) hp hr (show 0 < p^b-i by omega) (by omega)
  rw [Nat.cast_sub hb.le,Nat.cast_pow] at g
  let u := reflD (p^(b+r)) (p^b) i
  let v := reflS (p^(b+r)) (p^b) i
  have hd : (p:ℤ)^(r+1) ∣ u := by
    apply Int.modEq_zero_iff_dvd.mp
    apply cancel_short (b:=b) hp (show 0 < p^b-i by omega) (by omega)
    rw [Nat.cast_sub hb.le,Nat.cast_pow,mul_zero]
    exact (g.of_dvd (pow_dvd_pow _ (by omega : b+r ≤ b+(r+2)))).trans
      (Int.modEq_zero_iff_dvd.mpr (dvd_neg.mpr (dvd_refl _)))
  have h1 : (i:ℤ)*v ≡ (p:ℤ)^b*u [ZMOD (p:ℤ)^(b+(r+2))] := by
    rw [Int.modEq_iff_dvd]
    rw [Int.modEq_iff_dvd] at h g
    convert! dvd_sub h g using 1
    unfold v reflS u reflD
    ring
  have h2 : (p:ℤ)^b*u ≡ 0 [ZMOD (p:ℤ)^(b+(r+1))] :=
    Int.modEq_zero_iff_dvd.mpr (by rw [pow_add];exact mul_dvd_mul_left _ hd)
  have h3 := (h1.of_dvd (pow_dvd_pow _ (by omega : b+(r+1) ≤ b+(r+2)))).trans h2
  refine ⟨hd,?_,h1,Int.modEq_zero_iff_dvd.mp (cancel_short (r:=r+1) hp hi hb (by rwa [mul_zero]))⟩
  have h4 := h.of_dvd (pow_dvd_pow _ (by omega : b+(r+1) ≤ b+(r+2)))
  convert! h3.sub h4 using 1
  · unfold v reflS;ring
  ring

