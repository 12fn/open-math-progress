import ShortFactor
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}
theorem gcd_rest (hw : shallow n X) (hd : d≤X) (ho : d%2=1)
    (hx : 8*x^4 ≡ 8*n+1 [MOD d]) (he : d=g*e) (hg : g=d.gcd (8*n+1)) :
    e.Coprime (8*n+1) := by
  have h₀ : 0<g := by rw [hg];exact Nat.gcd_pos_of_pos_right _ (by omega)
  have h₁ : g∣8*n+1 := by rw [hg];exact Nat.gcd_dvd_right ..
  apply Nat.coprime_of_dvd
  intro p hp hpe hpm
  have h₂ : g*p∣d := he ▸ Nat.mul_dvd_mul_left _ hpe
  have h₃ : p∣d := dvd_trans (dvd_mul_left ..) h₂
  have h₄ : ¬p^4∣g := by
    intro h
    have hm : p^5 ≤ X := by
      rw [pow_succ]
      exact (Nat.le_of_dvd (by omega) (dvd_trans (mul_dvd_mul h (dvd_refl p)) h₂)).trans hd
    exact hw p hp hm (dvd_trans h h₁)
  have h₅ := root_zero hp (by intro h;subst p;omega) h₃ hpm hx
  have h₆ : g∣8*x^4 := (hx.dvd_iff (by rw [hg];exact Nat.gcd_dvd_left ..)).mpr h₁
  have h₇ : g*p∣8*x^4 := Wide.extend_dvd hp h₄ h₆
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h₅ 4) 8)
  have hh : g*p∣g := by
    conv_rhs => rw [hg]
    exact Nat.dvd_gcd h₂ ((hx.dvd_iff h₂).mp h₇)
  exact hp.not_dvd_one ((Nat.mul_dvd_mul_iff_left h₀).mp (by rwa [mul_one]))

theorem clean_roots (ho : e%2=1) (hc : e.Coprime (8*n+1)) :
    (blocked n e).card ≤ e.divisors.card^2 := by
  obtain ⟨s,hs,hm,hh⟩ := Repeat.split_root ho n
  have hv := (Nat.mem_divisors.mp hs).1
  have he : s=1 := by
    by_contra hn
    obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd hn
    exact hp.not_dvd_one ((hc.gcd_eq_one) ▸ (Nat.dvd_gcd (dvd_trans h hv) (hm p hp h)))
  subst s
  have h₀ := (Moment.height_spec (show 0<1 by decide)).1
  rw [mul_one] at hh
  exact (Nat.le_mul_of_pos_left _ h₀).trans hh

def charge (n d : ℕ) : ℝ := LogBound.tau d^4*(blocked n d).card/d

theorem charge_nn (n d : ℕ) : 0 ≤ charge n d := by unfold charge;positivity

theorem charge_mul (hg : 0<g) (he : 0<e) (hc : g.Coprime e) (n : ℕ) :
    charge n (g*e) = charge n g * charge n e := by
  unfold charge LogBound.tau
  rw [hc.card_divisors_mul,Local.blocked_mul hg he hc]
  push_cast;ring

theorem charge_clean (ho : e%2=1) (hc : e.Coprime (8*n+1)) :
    charge n e ≤ LogBound.tau e^6/e := by
  unfold charge
  rw [show LogBound.tau e^6=LogBound.tau e^4*LogBound.tau e^2 by ring]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (by unfold LogBound.tau;exact_mod_cast clean_roots ho hc)
    (by positivity)

end
end A262954.Window
