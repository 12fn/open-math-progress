import NoDeep
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
variable {x y : ℕ}

theorem prime_div8 (hp : p.Prime) (h₂ : p ≠ 2) : ¬p ∣ 8 := by
  intro h
  have hh := hp.dvd_of_dvd_pow (show p ∣ 2^3 from h)
  exact h₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh)

theorem root_zero (hp : p.Prime) (h₂ : p ≠ 2) (hd : p∣d) (hv : p∣8*n+1)
    (hx : 8*x^4 ≡ 8*n+1 [MOD d]) : p ∣ x := by
  have h := (hx.dvd_iff hd).mpr hv
  exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp h).resolve_left (prime_div8 hp h₂))

theorem root_no_four (hw : shallow n X) (hm : d*p≤X) (hp : p.Prime) (h₂ : p ≠ 2)
    (hd : p∣d) (hv : p∣8*n+1) (hx : 8*x^4 ≡ 8*n+1 [MOD d]) : ¬p^4∣d := by
  intro ht
  have hh : 0<d := by
    by_contra! h
    rw [show d=0 by omega,Nat.ModEq,Nat.mod_zero,Nat.mod_zero] at hx
    omega
  have he : p^5 ≤ X := by
    rw [show p^5=p^4*p by ring]
    exact (Nat.mul_le_mul_right p (Nat.le_of_dvd hh ht)).trans hm
  exact hw p hp he ((hx.dvd_iff ht).mp
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (root_zero hp h₂ hd hv hx) 4) _))

theorem extend_dvd (hp : p.Prime) (h : ¬p^4∣d) (hx : d∣x) (he : p^4∣x) :
    d*p ∣ x := by
  obtain ⟨t,rfl⟩ := hx
  by_cases ha : p∣t
  · exact Nat.mul_dvd_mul_left _ ha
  exact (h (((hp.coprime_iff_not_dvd.mpr ha).pow_left 4).dvd_of_dvd_mul_right he)).elim

theorem root_congr (hw : shallow n X) (hm : d*p≤X) (hp : p.Prime) (h₂ : p ≠ 2)
    (hd : p∣d) (hv : p∣8*n+1) (hx : 8*x^4 ≡ 8*n+1 [MOD d])
    (hy : 8*y^4 ≡ 8*n+1 [MOD d]) : 8*x^4 ≡ 8*y^4 [MOD d*p] := by
  have ha : p^4∣8*x^4 :=
    dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (root_zero hp h₂ hd hv hx) 4) _
  have hb : p^4∣8*y^4 :=
    dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (root_zero hp h₂ hd hv hy) 4) _
  have hf := root_no_four hw hm hp h₂ hd hv hx
  rcases le_total (8*x^4) (8*y^4) with h|h
  · exact (Nat.modEq_iff_dvd' h).mpr (extend_dvd hp hf
      ((Nat.modEq_iff_dvd' h).mp (hx.trans hy.symm)) (Nat.dvd_sub hb ha))
  exact ((Nat.modEq_iff_dvd' h).mpr (extend_dvd hp hf
    ((Nat.modEq_iff_dvd' h).mp (hy.trans hx.symm)) (Nat.dvd_sub ha hb))).symm

end
end A262954.Wide
