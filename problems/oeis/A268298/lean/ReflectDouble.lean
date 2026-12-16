import ReflectStep
open Finset OMA.S_oeis_a268298
namespace A268298


lemma refl_scale {p b r i j : ℕ} {x : ℤ} (h : 2*i ≡ j [MOD p^b]) (hd : (p:ℤ)^r ∣ x) :
    (i:ℤ)*(2*x) ≡ (j:ℤ)*x [ZMOD (p:ℤ)^(b+r)] := by
  have h' : 2*(i:ℤ) ≡ j [ZMOD (p:ℤ)^b] := by exact_mod_cast h
  rw [Int.modEq_iff_dvd,pow_add,show (j:ℤ)*x-i*(2*x)=(j-2*(i:ℤ))*x by ring]
  exact mul_dvd_mul (Int.modEq_iff_dvd.mp h') hd

lemma reflect_double {p b r i j : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hi : 0 < i) (hb : i < p^b)
    (hj : 0 < j) (hc : j < p^b) (hij : 2*i ≡ j [MOD p^b]) :
    reflS (p^(b+r)) (p^b) i ≡ 4*reflS (p^(b+r)) (p^b) j [ZMOD (p:ℤ)^(r+3)] := by
  obtain ⟨_,hi1,hi2,_⟩ := reflect_eq hp hr hi hb
  obtain ⟨hj0,hj1,hj2,hj3⟩ := reflect_eq hp hr hj hc
  have h := cancel_short hp hi hb (hi1.trans ((refl_scale hij hj0).trans hj1).symm)
  have h' := h.mul_left' (c:=(p:ℤ)^b)
  rw [← pow_add] at h'
  apply cancel_short (r:=r+2) hp hi hb
  apply (hi2.trans h').trans
  convert! (((refl_scale hij hj3).trans hj2).mul_left 2).symm using 1 <;> ring

