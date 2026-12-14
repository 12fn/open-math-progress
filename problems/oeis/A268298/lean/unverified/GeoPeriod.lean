import GeoCalc
open Finset OMA.S_oeis_a268298
namespace A268298

def geom243 (x n : ℕ) := ∑ i ∈ range n, x^i

lemma quotient_geom_eq (x n : ℕ) : quotientGeom x n = geom243 (x+243) n := by
  have h := geom_sum_mul_add (x+242) n
  apply Nat.div_eq_of_eq_mul_left (by omega)
  unfold geom243
  rw [show x+243=x+242+1 by omega,← h,Nat.add_sub_cancel]

lemma quotient_geom_mod {x y : ℕ} (h : x ≡ y [MOD 243]) (n : ℕ) :
    quotientGeom (x%243) n ≡ geom243 y n [MOD 243] := by
  rw [quotient_geom_eq,geom243,geom243]
  have hh : x%243+243 ≡ y [MOD 243] := by unfold Nat.ModEq at *;omega
  exact Nat.ModEq.sum (fun i _ => hh.pow i)

lemma geom243_period {x : ℕ} (h : ¬3 ∣ x) (n k : ℕ) :
    geom243 x (n+486*k) ≡ geom243 x n [MOD 243] := by
  have h1 : geom243 x 486 ≡ 0 [MOD 243] := by
    apply (quotient_geom_mod (Nat.ModEq.refl x) 486).symm.trans
    exact geom_unit_test ⟨x%243,by omega⟩ (by dsimp;omega)
  induction k with
  | zero => simp;exact Nat.ModEq.refl _
  | succ k ih =>
    rw [Nat.mul_succ,← add_assoc]
    have he (m : ℕ) : geom243 x (m+486) = geom243 x m + x^m * geom243 x 486 := by
      unfold geom243
      rw [sum_range_add,mul_sum]
      simp only [pow_add]
    rw [he]
    simpa only [mul_zero,add_zero] using ih.add (h1.mul_left (x^(n+486*k)))

lemma short_geom {x y : ℕ} (h : ¬3 ∣ y) (hx : x ≡ y [MOD 243]) (n : ℕ) :
    shortGeom x n ≡ geom243 y n [MOD 243] := by
  have hh := geom243_period h (n%486) (n/486)
  rw [Nat.mod_add_div] at hh
  apply Nat.ModEq.trans _ hh.symm
  unfold shortGeom Nat.ModEq
  rw [Nat.mod_mod]
  exact quotient_geom_mod hx _
#print axioms short_geom

def geoWeight (p W i : ℕ) : ℤ := ∑ j ∈ range (W/i), ((p:ℤ)^i)^j

lemma geoWeight_eq {W i : ℕ} (hi : i ∣ W) (p : ℕ) :
    geoWeight p W i * ((p:ℤ)^i-1) = (p:ℤ)^W-1 := by
  rw [geoWeight,geom_sum_mul,← pow_mul,Nat.mul_div_cancel' hi]

lemma geoWeight_mod {x p : ℕ} (h : ¬3 ∣ p) (hx : x ≡ p [MOD 243]) (W i : ℕ) :
    (↑(shortGeom (x^i) (W/i)):ℤ) ≡ geoWeight p W i [ZMOD 243] := by
  have hh := short_geom (fun h' => h (Nat.prime_three.dvd_of_dvd_pow h')) (hx.pow i) (W/i)
  unfold geom243 at hh
  unfold geoWeight
  exact_mod_cast hh

lemma geoTable_mod {x p : ℕ} (h : ¬3 ∣ p) (hx : x ≡ p [MOD 243]) (W r n : ℕ) :
    (↑(geoTable x W r n):ℤ) ≡
    ∑ j ∈ range n, (p:ℤ)^(r-(j+1))*geoWeight p W (j+1) [ZMOD 243] := by
  induction n with
  | zero => rw [geoTable,sum_range_zero,Nat.cast_zero]
  | succ n ih =>
    rw [geoTable,sum_range_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
    have he : (x:ℤ) ≡ p [ZMOD 243] := by exact_mod_cast hx
    exact ih.add ((he.pow _).mul (geoWeight_mod h hx _ _))
#print axioms geoTable_mod

def geoExact (p W r : ℕ) : ℤ :=
  ((p:ℤ)^r+1)*(∑ j ∈ range (r-1), (p:ℤ)^(r-(j+1))*geoWeight p W (j+1)) + ((p:ℤ)^W-1)

lemma geoValue_mod {x p : ℕ} (h : ¬3 ∣ p) (hx : x ≡ p [MOD 243]) (hx' : 0 < x)
    (W r : ℕ) : (↑(geoValue x W r):ℤ) ≡ geoExact p W r [ZMOD 243] := by
  have he : (x:ℤ) ≡ p [ZMOD 243] := by exact_mod_cast hx
  have h1 := geoWeight_mod h hx W 1
  have h2 := geoWeight_eq (one_dvd W) p
  rw [pow_one,Nat.div_one] at h1
  rw [pow_one] at h2
  rw [geoValue,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
    Nat.cast_one,Nat.cast_sub hx',Nat.cast_one,geoExact,← h2,mul_comm (geoWeight _ _ _)]
  exact (((he.pow _).add_right 1).mul (geoTable_mod h hx _ _ _)).add ((he.sub_right 1).mul h1)

lemma geo_nonzero {p W r c : ℕ} (h : ¬3 ∣ p) (hc : p%3=c)
    (ht : ∀ x : Fin 243, x.val%3=c → geoValue (x.val+243) W r % 243 ≠ 0) :
    ¬geoExact p W r ≡ 0 [ZMOD 243] := by
  intro he
  have hh := (geoValue_mod (x:=p%243+243) h (by unfold Nat.ModEq;omega) (by omega) W r).trans he
  have hz : geoValue (p%243+243) W r ≡ 0 [MOD 243] := by exact_mod_cast hh
  exact ht ⟨p%243,by omega⟩ (by dsimp;omega) hz
#print axioms geo_nonzero
