import FifthLarge
namespace RieselBatch

theorem factor_digits (m F C p q a : ℕ) (hc : 0 < C) (hf : 4*C < F)
    (hp : 1 < p) (hpq : p ≤ q) (he : m = p*q) (hmod : (m+1)%3 = 2)
    (hnc : ∀ z : ℕ, m+1 ≠ z^3) (hm : m+1 = F^3*C)
    (h : F*a = p+1 ∨ F*a = p-1) :
    ∃ b d, 0<a ∧ 0<b ∧ 0<d ∧ C=a*b+d ∧ (F*d=a^2+b ∨ a^2=F*d+b) := by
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
  exact ⟨b,d,ha,hb,hd,hab,hs⟩

theorem trace_factor (m s j : ℕ) (hm : 2 ≤ m) (ho : m % 2 = 1)
    (ht : loop m s j = 0) (hn : ¬m.Prime) :
    ∃ p q a, 1 < p ∧ p ≤ q ∧ m = p*q ∧ (2^(j+2)*a=p+1 ∨ 2^(j+2)*a=p-1) := by
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : m ≠ 1)
  have hd : p ∣ m := Nat.minFac_dvd _
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have pe := le_antisymm (Nat.le_of_dvd (by decide) hdiv) hp.two_le
    rw [pe] at hd
    omega
  have hx := (loop_mod m s j p hm hd).symm
  rw [ht, Nat.cast_zero] at hx
  have hh := v_separate p 1 (s : ZMod p)
  have h1 : v 1 (s : ZMod p) = s := by simp [v]
  rw [v_frob, h1, sub_self, zero_pow (by decide : 2 ≠ 0)] at hh
  have hpp := hp.one_lt
  have he : ∃ a, 2^(j+2)*a = p+1 ∨ 2^(j+2)*a = p-1 := by
    rcases mul_eq_zero.mp hh with h|h
    · obtain ⟨a, ha⟩ := v_dvd h2 j (p+1) _ hx (by push_cast; exact sub_eq_zero.mp h)
      exact ⟨a,.inl ha.symm⟩
    · obtain ⟨a, ha⟩ := v_dvd h2 j (p-1) _ hx (by
        rw [Nat.cast_sub hpp.le, Nat.cast_one]; exact sub_eq_zero.mp h)
      exact ⟨a,.inr ha.symm⟩
  let q := m/p
  have hmq : p*q = m := Nat.mul_div_cancel' hd
  have hpq : p ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    rw [hmq, ← sq]
    exact Nat.minFac_sq_le_self (by omega) hn
  obtain ⟨a, ha⟩ := he
  exact ⟨p,q,a,hpp,hpq,hmq.symm,ha⟩

end RieselBatch
#print axioms RieselBatch.factor_digits
#print axioms RieselBatch.trace_factor
