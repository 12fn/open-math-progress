import Scratch

set_option maxHeartbeats 0

namespace FourPositiveCubes

-- Source: https://math.colgate.edu/~integers/y26/y26.pdf, identity (6).
-- Substitution t = -1/b and multiplication of the roots by b^6.
theorem sixth_powers (b : ℕ) (hb : 2≤b) : IsTerm (b^6) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hb
  refine ⟨t^6+12*t^5+60*t^4+157*t^3+222*t^2+156*t+43,
    3*t^3+18*t^2+36*t+21,
    2*t^5+20*t^4+80*t^3+157*t^2+148*t+52,
    t^5+10*t^4+40*t^3+80*t^2+80*t+32,
    by positivity, by positivity, by positivity, by positivity, by ring⟩

theorem sixth_power_divisor (b k : ℕ) (hb : 2≤b) (hk : 0<k)
    (hd : b^6 ∣ k) : IsTerm k := by
  obtain ⟨d,rfl⟩ := hd
  apply isTerm_mul (sixth_powers b hb)
  exact Nat.pos_of_mul_pos_left hk

theorem nonterm_sixth_power_free (k : ℕ) (hk : 0<k) (hn : ¬IsTerm k) :
    ∀ b : ℕ, 2≤b → ¬b^6 ∣ k := by
  intro b hb hd
  exact hn (sixth_power_divisor b k hb hk hd)

theorem higher_powers (b e : ℕ) (hb : 2≤b) (he : 6≤e) : IsTerm (b^e) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le he
  rw [pow_add]
  apply isTerm_mul (sixth_powers b hb)
  exact pow_pos (by omega) _

end FourPositiveCubes
