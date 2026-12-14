
omit h in
theorem growth_estimate {d k m p : ℕ} (hp : 0 < p) (hd : d = Nat.log 2 p)
    (hk : k^4 ≤ p) (hm : 2*m+2*(d/4+1)+15 ≤ d) :
    12*(2^m*(12*k+31))^2 ≤ p := by
  let u := d/4+1
  have hu : k ≤ 2^u := by
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    rw [← pow_mul]
    exact hk.trans ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le.trans
      (Nat.pow_le_pow_right (by decide) (by unfold u; omega)))
  have ht : 12*k+31 ≤ 43*2^u := by
    have := Nat.two_pow_pos u
    omega
  calc
    _ ≤ 12*(2^m*(43*2^u))^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ht) _)
    _ = (12*43^2)*2^(2*m+2*u) := by
      rw [pow_add (2:ℕ) (2*m) (2*u), mul_comm 2 m, mul_comm 2 u, pow_mul, pow_mul]
      ring
    _ ≤ 2^15*2^(2*m+2*u) := Nat.mul_le_mul_right _ (by decide)
    _ = 2^(15+(2*m+2*u)) := (pow_add _ _ _).symm
    _ ≤ p := Nat.pow_le_of_le_log hp.ne' (by unfold u; omega)


theorem prime_by_growth (hd : 180 ≤ Nat.log 2 (X b))
    (hk : (K b n)^4 ≤ X b)
    (hg : 5*G b n ≤ Nat.log 2 (X b) ∨
          640000*G b n ≤ (Nat.log 2 (X b))^2) : (X n).Prime := by
  by_contra hc
  let d := Nat.log 2 (X b)
  have hp : 0 < X b := by unfold X; omega
  by_cases he : 5*G b n ≤ d
  · have hs := growth_estimate (m := G b n) hp rfl hk (by unfold d at he; omega)
    have hb' : (B b)^2 ≤ 12*X b := by
      rw [sq]
      apply (Nat.sqrt_le _).trans
      have := h.pos
      unfold X
      omega
    have hlarge := (h.oversized hc).1
    have hpos : 0 < B b := Nat.le_sqrt.mpr (by omega)
    have hh : 2^G b n * (12*K b n+31) * B b ≤ X b := by
      by_contra! hbad
      have hsq := Nat.mul_le_mul hs hb'
      nlinarith only [hsq,Nat.mul_lt_mul_of_lt_of_lt hbad hbad]
    exact (not_lt_of_ge (hh.trans hlarge)) (Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)) hpos)
  have hsq : 640000*G b n ≤ d^2 := hg.resolve_left he
  have hd' : 128000 < d := by
    by_contra! hh
    nlinarith only [hsq, Nat.mul_le_mul_left d hh,lt_of_not_ge he]
  let M := d/400+1
  have hs := growth_estimate (m := 80*M) hp (show d = Nat.log 2 (X b) by rfl)
    hk (by unfold M; omega)
  rw [show 2^(80*M) = (65536:ℕ)^(5*M) by
    rw [show 80*M = 16*(5*M) by omega,pow_mul]; rfl] at hs
  have hh := h.absolute_quadratic (le_refl 65536) (h.scale_cost hc hs)
  have hm : d < 400*M := by unfold M; omega
  nlinarith only [hsq,hh,Nat.mul_lt_mul_of_lt_of_lt hm hm]

end Cycle

