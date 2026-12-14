import BigEnd
open Finset OMA.S_oeis_a268298
namespace A268298

lemma front_last_3591 {p b t m : ℕ} (hp : 1 < p) (hc : p ≡ 2 [MOD 3])
    (ht : t=3^(b+7)) (hl : p^3590 ≤ 3^b) :
    G (t*p^m) (p^3590)*((p:ℤ)^hugeW-1) ≡
      -((t:ℤ)*((p:ℤ)^m*geoWeight p hugeW 3590)) [ZMOD (t:ℤ)*3^12] := by
  have hp0 : 0 < p := by omega
  have h1 := one_lt_pow₀ hp (show 3590 ≠ 0 by decide)
  have h2 : p^3590+1 < t*p^m := by
    apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (by positivity))
    rw [ht,pow_add];omega
  have h3 := front_shift h1 h2
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow] at h3
  rw [← geoWeight_eq (by decide : 3590 ∣ hugeW) p,
    mul_comm (geoWeight _ _ _),← mul_assoc,h3]
  have hh := alt_many (d:=t*p^m-1) (i:=p^3590-2) (b:=b) (m:=7) Nat.prime_three
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ t*p^m),ht];exact dvd_mul_right _ _) (by omega)
  have hv := big_weight (i:=3590) hc (by decide) (by decide)
  rw [Int.modEq_iff_dvd]
  obtain ⟨u,hu⟩ := hh.dvd
  obtain ⟨v,hv⟩ := hv
  change geoWeight p hugeW 3590 = _ at hv
  rw [Nat.cast_ofNat] at hu
  rw [hv]
  exact ⟨-((p:ℤ)^m*u*v),by linear_combination -81*(t:ℤ)*(p:ℤ)^m*v*hu⟩
#print axioms front_last_3591

set_option exponentiation.threshold 4000 in
lemma front_3591 {p b t : ℕ} (hp : 6561 ≤ p) (hc : p ≡ 2 [MOD 3])
    (ht : t=3^(b+7)) (hl : p^3590 ≤ 3^b) :
    inner p (3591-2) t 1 * ((p:ℤ)^hugeW-1) ≡
      -((t:ℤ)*(∑ i ∈ range (3591-1),(p:ℤ)^(3591-(i+1))*geoWeight p hugeW (i+1)))
        [ZMOD (t:ℤ)*3^12] := by
  have hp0 : 0 < p := by omega
  have hb : 4 ≤ b := by
    have hh : 6561 ≤ 3^b := hp.trans ((Nat.le_self_pow (by decide : 3590 ≠ 0) p).trans hl)
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : b ≤ 3)
    omega
  rw [stride_inner (by decide),sum_mul,mul_sum,← sum_neg_distrib]
  apply Int.ModEq.sum
  intro i hi
  have h := mem_range.mp hi
  by_cases he : i+1=3590
  · rw [he];exact front_last_3591 (by omega) hc ht hl
  have h' := Nat.pow_le_pow_right hp0 (by omega : i+1 ≤ 3589)
  have hx : p^(i+1)*81 ≤ p^3590 := by
    rw [show (3590:ℕ)=3589+1 by decide,pow_succ p 3589]
    exact Nat.mul_le_mul h' (by omega)
  have hb' : p^(i+1) ≤ 3^(b-4) := by
    have hh := hx.trans hl
    apply (Nat.mul_le_mul_right_iff (by decide : 0 < 81)).mp
    rwa [show (81:ℕ)=3^4 by decide,← pow_add,Nat.sub_add_cancel hb]
  exact long_geo_term (by decide : 0 < 11) (by omega) (by omega)
    (big_factor ⟨i+1,by omega⟩ (by dsimp;omega))
    (by rw [ht,show b-4+11=b+7 by omega]) hb'
#print axioms front_3591
