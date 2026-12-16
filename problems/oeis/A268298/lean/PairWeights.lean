import PairCheck
open Finset OMA.S_oeis_a268298
namespace A268298

lemma pair_weight {p i W a : ℕ} (hc : p ≡ 2 [MOD 3]) (hi : Even i)
    (h : 3^a ∣ W/i) : (3:ℤ)^a ∣ geoWeight p W i := by
  obtain ⟨n,rfl⟩ := hi
  have h1 : (p:ℤ)^2 ≡ 1 [ZMOD 3] :=
    ((show (p:ℤ) ≡ 2 [ZMOD 3] by exact_mod_cast hc).pow 2).trans (by decide)
  have h2 : (p:ℤ)^(n+n) ≡ 1 [ZMOD 3] := by
    rw [← two_mul,pow_mul]
    simpa using h1.pow n
  exact (geom_lift (d:=1) h2 h2 (Int.ModEq.refl _) h).1

lemma pair_16_weights {p : ℕ} (hc : p ≡ 2 [MOD 3]) :
    (3:ℤ)^3 ∣ geoWeight p liftW16 15 ∧ (3:ℤ)^3 ∣ geoLast p liftW16 16 := by
  have h1 : (p:ℤ) ≡ 2 [ZMOD 3] := by exact_mod_cast hc
  constructor
  · have h2 : (p:ℤ)^15-1 ≡ 1 [ZMOD 3] := ((h1.pow 15).sub_right 1).trans (by decide)
    have h3 : (3:ℤ)^3 ∣ geoWeight p liftW16 15*((p:ℤ)^15-1) := by
      rw [geoWeight_eq (by decide)]
      have hh : (3:ℤ) ∣ (p:ℤ)^2-1 :=
        Int.modEq_zero_iff_dvd.mp (((h1.pow 2).sub_right 1).trans (by decide))
      have hd := geom_power_dvd (l:=liftW16/2) (a:=2) hh (by decide)
      rwa [← pow_mul,Nat.mul_div_cancel' (by decide : 2 ∣ liftW16)] at hd
    have hcop : IsCoprime (3:ℤ) ((p:ℤ)^15-1) := by
      obtain ⟨u,hu⟩ := h2.dvd
      exact ⟨u,1,by linear_combination -hu⟩
    exact hcop.pow_left.dvd_of_dvd_mul_right h3
  · have hd : (3:ℤ) ∣ (p:ℤ)^16-1 :=
      Int.modEq_zero_iff_dvd.mp (((h1.pow 16).sub_right 1).trans (by decide))
    rw [geoLast,pow_succ' (3:ℤ) 2]
    exact mul_dvd_mul hd (pair_weight hc (by decide) (by decide))

lemma pair_423_weights {p : ℕ} (hc : p ≡ 2 [MOD 3]) :
    (3:ℤ)^3 ∣ geoWeight p liftW423 422 ∧ (3:ℤ)^3 ∣ geoLast p liftW423 423 := by
  exact ⟨pair_weight hc (by decide) (by decide),
    dvd_mul_of_dvd_right (pair_weight hc (by decide) (by decide)) _⟩
#print axioms pair_16_weights
