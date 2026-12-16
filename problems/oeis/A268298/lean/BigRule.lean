import BlockFormula
open Finset OMA.S_oeis_a268298
namespace A268298

set_option exponentiation.threshold 4000 in
lemma exact_test_3591 {p d : ℕ} (hp : p ≡ 2 [MOD 3]) (hd : 0 < d) (hd' : d ≤ 5)
    (h : geoOddExact p hugeW 3591 ≡ 0 [ZMOD (3:ℤ)^12]) :
    bigValue (3^(7+d)) (p%3^d) % 3^(7+d) = 0 := by
  let q := p%3^d
  have hp3 : p%3=2 := hp
  have hq3 : q%3=2 := by
    unfold q
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 hd.ne'),hp3]
  have h1 : (p:ℤ)^2 ≡ 1 [ZMOD 3] :=
    ((show (p:ℤ) ≡ 2 [ZMOD 3] by exact_mod_cast hp).pow 2).trans (by decide)
  have h2 : (q:ℤ)^2 ≡ 1 [ZMOD 3] :=
    ((show (q:ℤ) ≡ 2 [ZMOD 3] by exact_mod_cast (show q ≡ 2 [MOD 3] from hq3)).pow 2).trans
      (by decide)
  have he : (p:ℤ) ≡ q [ZMOD (3:ℤ)^d] := by
    exact_mod_cast (Nat.mod_modEq p (3^d)).symm
  have hg := geo_transfer (W:=hugeW) (j:=7) (r:=3591) h1 h2 he hd (by decide) (by decide)
    (fun i hi hu => big_factor ⟨i,hu⟩ hi) (by decide)
  have hv := (long_value_mod (by omega : 0 < 7+d) h2 (by omega) hugeW 3591).mul_left ((p:ℤ)^3591)
  have h3 := (hv.trans hg.symm).trans
    ((h.of_dvd (pow_dvd_pow 3 (by omega : 7+d ≤ 12))).mul_left ((q:ℤ)^3591))
  rw [mul_zero,Int.modEq_zero_iff_dvd] at h3
  have h4 : 3^(7+d) ∣ p^3591*longValue (3^(7+d)) q hugeW 3591 := by exact_mod_cast h3
  have h5 := (((Nat.prime_three.coprime_iff_not_dvd.mpr
    (by omega : ¬3 ∣ p)).pow_left (7+d)).pow_right 3591).dvd_of_dvd_mul_left h4
  have hm := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 7+d ≤ 12)
  have hm' := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ 7+d)
  rw [big_value_eq (by omega) (by omega)]
  exact Nat.dvd_iff_mod_eq_zero.mp h5
#print axioms exact_test_3591

lemma big_nonzero {p : ℕ} (hp : p ≡ 2 [MOD 3]) :
    ¬geoOddExact p hugeW 3591 ≡ 0 [ZMOD (3:ℤ)^12] := by
  intro h
  have hp3 : p%3=2 := hp
  have h1 : p%9=5 := by
    have h2 : bigValue (3^9) (p%9) % 3^9=0 := exact_test_3591 (d:=2) hp (by decide) (by decide) h
    rcases (by omega : p%9=2 ∨ p%9=5 ∨ p%9=8) with hh|hh|hh
    · rw [hh] at h2
      exact (big_test_start.1 h2).elim
    · exact hh
    rw [hh] at h2
    exact (big_test_start.2 h2).elim
  have h2 : p%27=14 := by
    by_contra hh
    exact big_test_mid ⟨p%81,by omega⟩ (by dsimp;omega) (by dsimp;omega)
      (exact_test_3591 (d:=4) hp (by decide) (by decide) h)
  exact big_test_last ⟨p%243,by omega⟩ (by dsimp;omega)
    (exact_test_3591 (d:=5) hp (by decide) (by decide) h)
#print axioms big_nonzero
