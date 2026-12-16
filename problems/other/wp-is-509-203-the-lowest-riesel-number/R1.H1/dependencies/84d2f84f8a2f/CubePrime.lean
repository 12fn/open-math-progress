import CubeBase
namespace RieselBatch

theorem cube_prime (m s j : ℕ) (hm : 2 ≤ m) (ho : m % 2 = 1)
    (hmod : (m+1)%3 = 2) (hd2 : (2^(j+2))^2 ∣ m+1)
    (hs : 4*m < (2^(j+2))^3) (ht : loop m s j = 0) : m.Prime := by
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
  apply prohibit m (2^(j+2)) p q hpp hpq hmq.symm hmod hd2 hs
  rcases he with ⟨a, h|h⟩
  · exact .inl ⟨a, h.symm⟩
  · exact .inr ⟨a, h.symm⟩

def depth (n : ℕ) := n/3+6

theorem mod_three (k n : ℕ) : (k*2^n)%3 = (k*2^(n%2))%3 := by
  have h : (2:ℕ)^2 ≡ 1 [MOD 3] := by decide
  have he : 2^n = (2^2 : ℕ)^(n/2) * 2^(n%2) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [he]
  have eq := (((h.pow (n/2)).mul_right (2^(n%2))).mul_left k)
  rw [one_pow, one_mul] at eq
  exact eq

theorem cube_ok (k n s : ℕ) (hk : 1 ≤ k ∧ k < 509203) (hn : 60 ≤ n)
    (hr : (k*2^(n%2))%3 = 2) (h : fast k n s (depth n) = 0) : Success k := by
  have h2 : 2^21 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by omega)
  have hm := Nat.mul_le_mul_right (2^n) hk.1
  have h3 : 3 ≤ k*2^n := by omega
  rw [fast_eq _ _ _ _ h3] at h
  refine ⟨n, by omega, cube_prime _ _ _ (by omega) ?_ ?_ ?_ ?_ h⟩
  · have he : 2 ∣ k*2^n :=
      dvd_mul_of_dvd_right (dvd_pow_self _ (show n ≠ 0 by omega)) _
    omega
  · rw [Nat.sub_add_cancel (by omega), mod_three, hr]
  · rw [Nat.sub_add_cancel (by omega), ← pow_mul]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by unfold depth; omega)) _
  · rw [← pow_mul]
    calc
      _ < 4*(k*2^n) := by omega
      _ ≤ 2^21*2^n := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by unfold depth; omega)

end RieselBatch
#print axioms RieselBatch.cube_ok
