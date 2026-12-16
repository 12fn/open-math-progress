import TallTwo
open Finset OMA.S_oeis_a268298
namespace A268298

lemma geom_tall {x : ℤ} {l n j : ℕ} (hx : (3:ℤ) ∣ x-1)
    (hn : 0 < l*n) (hw : 3^j ∣ l*n) :
    (∑ i ∈ range n, (x^l)^i) ≡ n [ZMOD (3:ℤ)^(j+1)] ∧
    (3:ℤ)^(j+1) ∣ (x^l-1)*n := by
  have h : j ≤ padicValNat 3 l + padicValNat 3 n := by
    rw [← padicValNat.mul (left_ne_zero_of_mul hn.ne') (right_ne_zero_of_mul hn.ne'),
      ← padicValNat_dvd_iff_le hn.ne']
    exact hw
  have h1 := geom_power_dvd hx (show 3^(padicValNat 3 l) ∣ l from pow_padicValNat_dvd)
  have h2 : 3^(padicValNat 3 n) ∣ n := pow_padicValNat_dvd
  have h3 := geom_tower (by omega : 0 < 1+padicValNat 3 l) h1 h2
  have hh : (3:ℤ)^(j+1) ∣ 3^(1+padicValNat 3 l + padicValNat 3 n) :=
    pow_dvd_pow 3 (by omega)
  refine ⟨h3.of_dvd hh,hh.trans ?_⟩
  rw [pow_add]
  exact mul_dvd_mul h1 (by exact_mod_cast h2)

lemma geom_tall_mul {x : ℤ} {l n j : ℕ} (hx : (3:ℤ) ∣ x-1)
    (hn : 0 < l*n) (hw : 3^j ∣ l*n) :
    (∑ i ∈ range n, (x^l)^i) ≡ n*x^l [ZMOD (3:ℤ)^(j+1)] := by
  obtain ⟨he,hd⟩ := geom_tall hx hn hw
  apply he.trans
  rw [Int.modEq_iff_dvd,show (n:ℤ)*x^l-n=(x^l-1)*n by ring]
  exact hd

lemma tall_last {p j W n : ℕ} (hp : p ≡ 2 [MOD 3]) (hn : Odd n) (hW : 0 < W)
    (hw : 3^j ∣ W) (hd : n ∣ W) :
    geoLast p (2*W) n ≡ (p:ℤ)^n*(2*↑(W/n : ℕ)) [ZMOD (3:ℤ)^(j+1)] := by
  have hx : (p:ℤ) ≡ -1 [ZMOD 3] := by
    have h : (p:ℤ) ≡ 2 [ZMOD 3] := by exact_mod_cast hp
    exact h.trans (by decide)
  have hx2 : (3:ℤ) ∣ (p:ℤ)^2-1 := by
    have hh := hx.pow 2
    rw [show (-1:ℤ)^2=1 by decide] at hh
    exact hh.symm.dvd
  have hx' : (3:ℤ) ∣ -(p:ℤ)-1 := by simpa using hx.neg.symm.dvd
  have h0 : 0 < n*(W/n) := by rwa [Nat.mul_div_cancel' hd]
  have h1 : 3^j ∣ n*(W/n) := by rwa [Nat.mul_div_cancel' hd]
  have he := (geom_tall hx2 h0 h1).1
  have hh := (geom_tall hx' h0 h1).2
  rw [hn.neg_pow] at hh
  rw [geoLast,geoWeight,Nat.mul_div_mul_left _ _ (by decide : 0 < 2),pow_mul]
  apply (he.mul_left _).trans
  rw [Int.modEq_iff_dvd]
  convert! dvd_neg.mpr hh using 1
  ring
#print axioms tall_last
