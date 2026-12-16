import FourthFactor
namespace RieselBatch

theorem fourth_prohibit (m j F C U k p q a : ℕ)
    (hF : F = 2^(j+2)) (hu : 0 < U) (huF : U ∣ F)
    (hk : 0 < k) (hC : C = k*U)
    (hα : 4*k*C < F) (hβ : 64*k*C^3 < F^2)
    (hp : 1 < p) (hpq : p ≤ q) (he : m = p*q) (hmod : (m+1)%3 = 2)
    (hnc : ∀ z : ℕ, m+1 ≠ z^3) (hm : m+1 = F^3*C)
    (h : F*a = p+1 ∨ F*a = p-1) : False := by
  have hc : 0 < C := by rw [hC]; positivity
  have hf : 4*C < F := by
    have := Nat.mul_le_mul_right C (Nat.mul_le_mul_left 4 hk)
    omega
  have hf' : 2 < F^2 := by nlinarith only [hc,hf]
  have digit : ∃ b, 0 < b ∧ F*C = a^2+b*p := by
    rcases h with h|h
    · apply second_digit m F p q C a (p+2) hf' hpq he hmod hm (le_refl _)
      rw [h]; ring
    · apply second_digit m F p q C a (p-2) hf' hpq he hmod hm (by omega)
      obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (show 2 ≤ p from hp)
      rw [h,hx, Nat.add_sub_cancel_left, show 2+x-1=x+1 by omega]
      ring
  obtain ⟨b,hb,he'⟩ := digit
  obtain ⟨ha,d,hab,hs⟩ := split_digits F C p a b hp hf h hb he'
  have hd : 0 < d := by
    by_contra! hn
    rw [show d=0 by omega, mul_zero] at hs
    have hb' : b = a^2 := by omega
    apply hnc (F*a)
    rw [hm,hab,show d=0 by omega,hb']
    ring
  have ⟨hd2,hb3⟩ := digit_bounds F U C k a b d hu hC hα hβ ha hb hd hab hs
  have ⟨heq,heq'⟩ := small_mod F U k a b d huF (hC.symm.trans hab) hb hs hd2 hb3
  have hle := Nat.mul_le_mul_left a hb
  rw [hF] at heq hf
  exact cube_square a b d j ha hb heq heq' (by omega)

end RieselBatch
#print axioms RieselBatch.fourth_prohibit
