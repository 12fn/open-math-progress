import GeoTransfer
open Finset OMA.S_oeis_a268298
namespace A268298

lemma geom_cycle {x B : ℕ} (hx : (x:ℤ)^2 ≡ 1 [ZMOD 3]) (n : ℕ) :
    geom243 x n ≡ geom243 x (n%(2*3^B)) [MOD 3^B] := by
  have h1 : (3:ℤ)^B ∣ ∑ i ∈ range (2*3^B), (x:ℤ)^i :=
    (geom_lift_even (d:=1) hx hx (Int.ModEq.refl _) (dvd_mul_left _ 2)
      (even_two.mul_right _)).1
  have h2 : geom243 x (2*3^B) ≡ 0 [MOD 3^B] := by
    rw [Nat.modEq_zero_iff_dvd,geom243]
    exact_mod_cast h1
  have h3 (j k : ℕ) : geom243 x (j+2*3^B*k) ≡ geom243 x j [MOD 3^B] := by
    induction k with
    | zero => rw [mul_zero,add_zero]
    | succ k ih =>
      rw [Nat.mul_succ,← add_assoc]
      have he (m : ℕ) : geom243 x (m+2*3^B) = geom243 x m + x^m * geom243 x (2*3^B) := by
        unfold geom243
        rw [sum_range_add,mul_sum]
        simp only [pow_add]
      rw [he]
      simpa only [mul_zero,add_zero] using ih.add (h2.mul_left (x^(j+2*3^B*k)))
  simpa only [Nat.mod_add_div] using h3 (n%(2*3^B)) (n/(2*3^B))

lemma test_geom_eq {x B : ℕ} (hb : 0 < B) (hx : (x:ℤ)^2 ≡ 1 [ZMOD 3]) (n : ℕ) :
    (↑(testGeom (3^B) x n):ℤ) ≡ ∑ i ∈ range n,(x:ℤ)^i [ZMOD (3:ℤ)^B] := by
  let m := 3^B
  let z := x%m+m
  have hm : 1 < m := one_lt_pow₀ (by decide) hb.ne'
  have hz : 1 < z := by unfold z;omega
  have he : z ≡ x [MOD m] := by
    unfold z Nat.ModEq
    rw [Nat.add_mod_right,Nat.mod_mod]
  have hh : testGeom m x n ≡ geom243 x n [MOD m] := by
    apply Nat.ModEq.trans _ (geom_cycle hx n (B:=B)).symm
    change (z^(n%(2*m))-1)/(z-1)%m ≡ geom243 x (n%(2*m)) [MOD m]
    rw [← geom_sum_mul_of_one_le hz.le,Nat.mul_div_cancel _ (by omega : 0 < z-1)]
    apply Nat.ModEq.trans (Nat.mod_modEq _ _)
    exact Nat.ModEq.sum fun i _ => he.pow i
  unfold geom243 m at hh
  exact_mod_cast hh
#print axioms test_geom_eq

lemma long_geom_weight {p B : ℕ} (hb : 0 < B) (hp : (p:ℤ)^2 ≡ 1 [ZMOD 3]) (W i : ℕ) :
    (↑(testGeom (3^B) (p^i) (W/i)):ℤ) ≡ geoWeight p W i [ZMOD (3:ℤ)^B] := by
  have hx : (↑(p^i:ℕ):ℤ)^2 ≡ 1 [ZMOD 3] := by
    rw [Nat.cast_pow,← pow_mul,mul_comm i,pow_mul];simpa using hp.pow i
  simpa only [Nat.cast_pow,geoWeight] using test_geom_eq hb hx (W/i)

lemma long_table_mod {p B : ℕ} (hb : 0 < B) (hp : (p:ℤ)^2 ≡ 1 [ZMOD 3]) (W r n : ℕ) :
    (↑(longTable (3^B) p W r n):ℤ) ≡ ∑ j ∈ range n, (p:ℤ)^(r-(j+1))*geoWeight p W (j+1)
      [ZMOD (3:ℤ)^B] := by
  induction n with
  | zero => rw [longTable,sum_range_zero,Nat.cast_zero]
  | succ n ih =>
    rw [longTable,sum_range_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
    exact ih.add ((long_geom_weight hb hp W _).mul_left _)

lemma long_value_mod {p B : ℕ} (hb : 0 < B) (hp : (p:ℤ)^2 ≡ 1 [ZMOD 3])
    (hp' : 0 < p) (W r : ℕ) :
    (↑(longValue (3^B) p W r):ℤ) ≡ geoOddExact p W r [ZMOD (3:ℤ)^B] := by
  rw [longValue,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (Nat.one_le_pow _ _ hp'),
    Nat.cast_pow,Nat.cast_one,geoOddExact,geoLast]
  exact (long_table_mod hb hp _ _ _).add ((long_geom_weight hb hp _ _).mul_left _)
#print axioms long_value_mod
