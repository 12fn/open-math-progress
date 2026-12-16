import FourthProhibit
namespace RieselBatch

theorem fourth_prime (m s j U k : ℕ) (hm : 2 ≤ m) (ho : m % 2 = 1)
    (hmod : (m+1)%3 = 2) (hnc : ∀ z : ℕ, m+1 ≠ z^3)
    (hu : 0 < U) (huF : U ∣ 2^(j+2)) (hk : 0 < k)
    (hα : 4*k*(k*U) < 2^(j+2)) (hβ : 64*k*(k*U)^3 < (2^(j+2))^2)
    (hM : m+1 = (2^(j+2))^3*(k*U)) (ht : loop m s j = 0) : m.Prime := by
  by_contra hn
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
  exact fourth_prohibit m j _ _ U k p q a rfl hu huF hk rfl hα hβ hpp hpq
    hmq.symm hmod hnc hM ha

def shortDepth (n : ℕ) := 3*n/11+7

theorem size_bounds (k u r : ℕ) (hk : k < 509203)
    (hu : 40+u < r) (hr : 82+3*u < 2*r) :
    4*k*(k*2^u) < 2^r ∧ 64*k*(k*2^u)^3 < (2^r)^2 := by
  have hk' : k ≤ 2^19 := by omega
  constructor
  · calc
      _ ≤ 4*2^19*(2^19*2^u) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hk') (Nat.mul_le_mul_right _ hk')
      _ = 2^(40+u) := by rw [pow_add]; ring
      _ < _ := Nat.pow_lt_pow_right (by decide) hu
  · calc
      _ ≤ 64*2^19*(2^19*2^u)^3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hk')
          (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hk') _)
      _ = 2^(82+3*u) := by rw [pow_add, pow_mul' _ 3 u]; ring
      _ < 2^(2*r) := Nat.pow_lt_pow_right (by decide) hr
      _ = _ := by rw [pow_mul']

end RieselBatch
#print axioms RieselBatch.fourth_prime
#print axioms RieselBatch.size_bounds
