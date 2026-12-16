import TestGeom
open Finset OMA.S_oeis_a268298
namespace A268298

lemma long_nonzero {p W j r : ℕ} (hp : p ≡ 2 [MOD 3]) (hw : 0 < W) (hW : 3^j ∣ W)
    (hi : ∀ i, 0 < i → i < r → i ∣ W) (hr : 2*r ∣ W)
    (ht : ∀ x : Fin 9, x.val%3=2 → longValue (3^(j+2)) x.val W r % 3^(j+2) ≠ 0) :
    ¬geoOddExact p W r ≡ 0 [ZMOD (3:ℤ)^(j+2)] := by
  intro h
  let q := p%9
  have hp3 : p%3=2 := hp
  have hq3 : q%3=2 := by dsimp [q];omega
  have h1 : (p:ℤ)^2 ≡ 1 [ZMOD 3] :=
    ((show (p:ℤ) ≡ 2 [ZMOD 3] by exact_mod_cast hp).pow 2).trans (by decide)
  have h2 : (q:ℤ)^2 ≡ 1 [ZMOD 3] :=
    ((show (q:ℤ) ≡ 2 [ZMOD 3] by exact_mod_cast (show q ≡ 2 [MOD 3] from hq3)).pow 2).trans
      (by decide)
  have he : (p:ℤ) ≡ q [ZMOD (3:ℤ)^2] := by
    have h' : p ≡ q [MOD 3^2] := (Nat.mod_modEq p 9).symm
    exact_mod_cast h'
  have hg := geo_transfer h1 h2 he (by decide) hw hW hi hr
  have hv := (long_value_mod (by omega : 0 < j+2) h2 (by omega) W r).mul_left ((p:ℤ)^r)
  have h3 := (hv.trans hg.symm).trans (h.mul_left ((q:ℤ)^r))
  rw [mul_zero,Int.modEq_zero_iff_dvd] at h3
  have h4 : 3^(j+2) ∣ p^r*longValue (3^(j+2)) q W r := by exact_mod_cast h3
  have h5 := (((Nat.prime_three.coprime_iff_not_dvd.mpr
    (by omega : ¬3 ∣ p)).pow_left (j+2)).pow_right r).dvd_of_dvd_mul_left h4
  exact ht ⟨q,by unfold q;omega⟩ hq3 (Nat.dvd_iff_mod_eq_zero.mp h5)
#print axioms long_nonzero


lemma long_geo_term {p b W t i m j : ℕ} (hj : 0 < j) (hp : 1 < p) (hi : 0 < i) (hw : i ∣ W)
    (ht : t=3^(b+j)) (hl : p^i ≤ 3^b) :
    G (t*p^m) (p^i)*((p:ℤ)^W-1) ≡
      -((t:ℤ)*((p:ℤ)^m*geoWeight p W i)) [ZMOD (t:ℤ)*3^(j+1)] := by
  have hp0 : 0 < p := by omega
  have h1 := one_lt_pow₀ hp hi.ne'
  have h2 : p^i+1 < t*p^m := by
    apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (by positivity))
    have := Nat.pow_le_pow_right (by decide : 0 < 3) hj
    rw [ht,pow_add];nlinarith
  have h3 := front_shift h1 h2
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow] at h3
  rw [← geoWeight_eq hw p,mul_comm (geoWeight _ _ _),← mul_assoc,h3]
  have hh := alt_many (d:=t*p^m-1) (i:=p^i-2) (b:=b) (m:=j) Nat.prime_three
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ t*p^m),ht];exact dvd_mul_right _ _) (by omega)
  have h := ((hh.mul_left ((p:ℤ)^m*geoWeight p W i)).mul_left' (c:=(t:ℤ))).neg
  rw [Nat.cast_ofNat] at h
  convert! h using 1 <;> ring


lemma long_front {p b W t r j : ℕ} (hp : 1 < p) (hj : 0 < j) (ht : t=3^(b+j))
    (hr : 2 ≤ r) (hl : p^(r-1) ≤ 3^b) (hw : ∀ i, 0 < i → i < r → i ∣ W) :
    inner p (r-2) t 1 * ((p:ℤ)^W-1) ≡
      -((t:ℤ)*(∑ i ∈ range (r-1),(p:ℤ)^(r-(i+1))*geoWeight p W (i+1)))
        [ZMOD (t:ℤ)*3^(j+1)] := by
  rw [stride_inner hr,sum_mul,mul_sum,← sum_neg_distrib]
  apply Int.ModEq.sum
  intro i hi
  have h := mem_range.mp hi
  exact long_geo_term hj hp (by omega) (hw _ (by omega) (by omega)) ht
    ((Nat.pow_le_pow_right (by omega) h).trans hl)
#print axioms long_front
