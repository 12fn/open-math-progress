import PairWeights
open Finset OMA.S_oeis_a268298
namespace A268298

lemma pair_last {p b t m i W : ℕ} (hp : 1 < p) (hi : 0 < i) (hd : i ∣ W)
    (hv : (3:ℤ)^3 ∣ geoWeight p W i)
    (ht : t=3^(b+7)) (hl : p^i ≤ 3^b) :
    G (t*p^m) (p^i)*((p:ℤ)^W-1) ≡
      -((t:ℤ)*((p:ℤ)^m*geoWeight p W i)) [ZMOD (t:ℤ)*3^11] := by
  have hp0 : 0 < p := by omega
  have h1 := one_lt_pow₀ hp (show i ≠ 0 by omega)
  have h2 : p^i+1 < t*p^m := by
    apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (by positivity))
    rw [ht,pow_add];omega
  have h3 := front_shift h1 h2
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow] at h3
  rw [← geoWeight_eq (hd) p,
    mul_comm (geoWeight _ _ _),← mul_assoc,h3]
  have hh := alt_many (d:=t*p^m-1) (i:=p^i-2) (b:=b) (m:=7) Nat.prime_three
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ t*p^m),ht];exact dvd_mul_right _ _) (by omega)
  rw [Int.modEq_iff_dvd]
  obtain ⟨u,hu⟩ := hh.dvd
  obtain ⟨v,hv⟩ := hv
  rw [Nat.cast_ofNat] at hu
  rw [hv]
  exact ⟨-((p:ℤ)^m*u*v),by linear_combination -27*(t:ℤ)*(p:ℤ)^m*v*hu⟩

lemma pair_front {p b t r W : ℕ} (hp : 6561 ≤ p) (hr : 2 ≤ r)
    (hw : ∀ i, 0 < i → i < r → i ∣ W) (hv : (3:ℤ)^3 ∣ geoWeight p W (r-1))
    (ht : t=3^(b+7)) (hl : p^(r-1) ≤ 3^b) :
    inner p (r-2) t 1 * ((p:ℤ)^W-1) ≡
      -((t:ℤ)*(∑ i ∈ range (r-1),(p:ℤ)^(r-(i+1))*geoWeight p W (i+1)))
        [ZMOD (t:ℤ)*3^11] := by
  have hp0 : 0 < p := by omega
  have hb : 3 ≤ b := by
    have hh := (Nat.le_self_pow (by omega : r-1 ≠ 0) p).trans hl
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : b ≤ 2)
    omega
  rw [stride_inner hr,sum_mul,mul_sum,← sum_neg_distrib]
  apply Int.ModEq.sum
  intro i hi
  have h := mem_range.mp hi
  by_cases he : i+1=r-1
  · rw [he];exact pair_last (by omega) (by omega) (hw _ (by omega) (by omega)) hv ht hl
  have hx : p^(i+1)*27 ≤ p^(r-1) := by
    apply (Nat.mul_le_mul_left (p^(i+1)) (show 27 ≤ p by omega)).trans
    rw [← pow_succ]
    exact Nat.pow_le_pow_right hp0 (by omega)
  have hb' : p^(i+1) ≤ 3^(b-3) := by
    have hh := hx.trans hl
    apply (Nat.mul_le_mul_right_iff (by decide : 0 < 27)).mp
    rwa [show (27:ℕ)=3^3 by decide,← pow_add,Nat.sub_add_cancel hb]
  exact long_geo_term (by decide : 0 < 10) (by omega) (by omega)
    (hw (i+1) (by omega) (by omega)) (by rw [ht,show b-3+10=b+7 by omega]) hb'
#print axioms pair_front
