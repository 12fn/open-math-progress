import Resume
namespace RieselBatch

theorem between_cubes (k n u : ℕ)
    (h : u^3 < k*2^(n%3) ∧ k*2^(n%3) < (u+1)^3)
    (z : ℕ) : k*2^n ≠ z^3 := by
  intro he
  let t := 2^(n/3)
  have ht : 0 < t := by unfold t; positivity
  have he' : t^3*(k*2^(n%3)) = z^3 := by
    rw [← he]
    unfold t
    rw [← pow_mul, mul_left_comm, ← pow_add, Nat.div_add_mod' n 3]
  obtain ⟨w, hw⟩ := (Nat.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mp
    (show t^3 ∣ z^3 from ⟨_, he'.symm⟩)
  rw [hw, mul_pow] at he'
  rw [Nat.mul_left_cancel (by positivity) he', Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0),
      Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)] at h
  omega

theorem root_one (j t u : ℕ) (ht : 0 < t)
    (he : u^2 = 2^(j+2)*t+1) (h : 4*u < 2^(j+2)) : False := by
  rw [pow_add] at he h
  have hu : u % 2 = 1 := by
    have e := congrArg (· % 2) he
    rw [Nat.pow_mod] at e
    have : 2^j*2^2*t = 4*(2^j*t) := by ring
    rw [this] at e
    by_contra hn
    rw [show u%2 = 0 by omega] at e
    norm_num at e
    omega
  obtain ⟨w, hw⟩ := Nat.odd_iff.mpr hu
  have hw' : w*(w+1) = 2^j*t := by
    rw [hw] at he
    nlinarith only [he]
  have hw0 : 0 < w := by
    by_contra! hn
    rw [show w=0 by omega, zero_mul] at hw'
    exact (by positivity : 0 < 2^j*t).ne hw'
  have hd : 2^j ∣ w*(w+1) := ⟨_, hw'⟩
  by_cases hodd : w%2 = 1
  · have hc := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd)).pow_left j
    have := Nat.le_of_dvd (Nat.succ_pos _) (hc.dvd_of_dvd_mul_left hd)
    omega
  · have hc := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr
      (show (w+1)%2=1 by omega))).pow_left j
    have := Nat.le_of_dvd hw0 (hc.dvd_of_dvd_mul_right hd)
    omega

end RieselBatch
#print axioms RieselBatch.root_one
#print axioms RieselBatch.between_cubes
