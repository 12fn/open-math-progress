import UpperRange
open Finset OMA.S_oeis_a268298
namespace A268298

def liftTable (m p W r : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => liftTable m p W r i + p^(r-(i+1))*binaryGeom m (p^(i+1)) (W/(i+1))

def liftValue (m p W r : ℕ) :=
  liftTable m p W r (r-1) + (p^r-1)*binaryGeom m (p^(2*r)) (W/(2*r))

lemma lift_value_eq {m : ℕ} (hm : 2 < m) (hm' : 2*m ≤ 64^4) (p W r : ℕ) :
    liftValue m p W r = longValue m p W r := by
  have h (i : ℕ) : liftTable m p W r i = longTable m p W r i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [liftTable,longTable,ih,binary_geom_eq hm hm']
  rw [liftValue,longValue,h,binary_geom_eq hm hm']

lemma lift_test {p d r W j : ℕ} (hp : p ≡ 2 [MOD 3]) (hd : 0 < d) (hd' : j+d ≤ 11)
    (hj : 0 < j) (hw : 0 < W) (hW : 3^j ∣ W)
    (hi : ∀ i, 0 < i → i < r → i ∣ W) (hr : 2*r ∣ W)
    (h : geoOddExact p W r ≡ 0 [ZMOD (3:ℤ)^11]) :
    liftValue (3^(j+d)) (p%3^d) W r % 3^(j+d) = 0 := by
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
  have hg := geo_transfer h1 h2 he hd hw hW hi hr
  have hv := (long_value_mod (by omega : 0 < j+d) h2 (by omega) W r).mul_left ((p:ℤ)^r)
  have h3 := (hv.trans hg.symm).trans
    ((h.of_dvd (pow_dvd_pow 3 (by omega : j+d ≤ 11))).mul_left ((q:ℤ)^r))
  rw [mul_zero,Int.modEq_zero_iff_dvd] at h3
  have h4 : 3^(j+d) ∣ p^r*longValue (3^(j+d)) q W r := by exact_mod_cast h3
  have h5 := (((Nat.prime_three.coprime_iff_not_dvd.mpr
    (by omega : ¬3 ∣ p)).pow_left (j+d)).pow_right r).dvd_of_dvd_mul_left h4
  have hm := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : j+d ≤ 11)
  have hm' := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ j+d)
  rw [lift_value_eq (by omega) (by omega)]
  exact Nat.dvd_iff_mod_eq_zero.mp h5

def liftW16 : ℕ := 1441440

set_option maxRecDepth 6000 in
lemma lift_factor_16 : ∀ i : Fin 16, 0 < i.val → i.val ∣ liftW16 := by decide +kernel

def liftW423 : ℕ := 1726254535626991402141837030862017565327892043446089940314981195457969400079232433011388333892793982922217655863129953971168508558438239788035734077158184050253388128711313736844768000

set_option maxRecDepth 6000 in
lemma lift_factor_423 : ∀ i : Fin 423, 0 < i.val → i.val ∣ liftW423 := by decide +kernel
