import QuadWeight
open Finset OMA.S_oeis_a268298
namespace A268298

lemma Leader.eight {P w a : ℕ} {n : ℤ} (h : Leader P 3 w a n) : 8 ∣ a := by
  obtain ⟨i,hi,he⟩ := h.index
  rw [he]
  exact dvd_mul_of_dvd_right (pow_dvd_pow 2 hi) _

lemma Leader.near {P w v a c L : ℕ} {n m : ℤ} (h : Leader P 3 w a n)
    (g : Leader P 3 v c m) (hs : 11520000 ≤ P) (hl : 512*L^2 ≤ P)
    (hn : n ≤ L*m) : 3*a < 4*c := by
  obtain ⟨z,rfl⟩ := h.eight
  have hz := h.size (b:=1200) (by omega)
  have hL : L ≤ z := by
    by_contra! hh
    nlinarith [h.hi]
  by_contra! hh
  have h1 := quad_mags (by omega : 150 ≤ z) (by omega : c ≤ 6*z)
    h.lo g.hi h.factor g.factor
  have h2 : 800*z*(mag P c : ℤ) < mag P (8*z) := by exact_mod_cast h1
  have h3 : n ≤ z*m := hn.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hL) g.pos.le)
  have h4 := mul_le_mul_of_nonneg_left g.upper (by positivity : (0:ℤ) ≤ z)
  linarith [h.lower]
#print axioms Leader.near
