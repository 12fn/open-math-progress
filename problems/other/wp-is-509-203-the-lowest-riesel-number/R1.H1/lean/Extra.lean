import Base

namespace RieselBatch
open Polynomial
variable {F : Type} [Field F]

theorem v_dvd (h2 : (2 : F) ≠ 0) (j t : ℕ) (x : F)
    (hx : v (2^j) x = 0) (he : v t x = 2) : 2^(j+2) ∣ t := by
  induction j using Nat.strong_induction_on generalizing t x with
  | h j ih =>
  have hz : v t (0 : F) = 2 := by
    rw [← hx, ← v_mul, mul_comm, v_mul, he]
    simp [v, Chebyshev.C_eval_two]
  obtain ⟨a, ha⟩ : ∃ a : ℕ, t = a * 2 := by
    by_cases hp : t % 2 = 0
    · exact ⟨t/2, by omega⟩
    · rw [show (t : ℤ) = 2 * (↑(t/2) : ℤ) + 1 by omega, v_odd] at hz
      exact (h2 hz.symm).elim
  subst t
  cases j with
  | zero =>
    by_contra h
    have odd : a%2=1 := by norm_num at h; omega
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm, v_mul, v_two,
      show (a : ℤ) = 2 * (↑(a/2) : ℤ) + 1 by omega, v_odd, zero_pow (by decide : 2 ≠ 0),
      zero_sub] at hz
    exact (mul_ne_zero h2 h2) (by linear_combination -hz)
  | succ j =>
    rw [pow_succ, v_mul] at hx
    rw [Nat.cast_mul, Nat.cast_ofNat, v_mul] at he
    rw [pow_succ]
    exact mul_dvd_mul (ih j (by omega) a (v 2 x) hx he) dvd_rfl

theorem v_sum (a b : F) (hab : a*b = 1) (n : ℕ) : v n (a+b) = a^n+b^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [v]; ring
  | one => simp [v]
  | more n ih ih' =>
    unfold v at *
    rw [Nat.cast_add, Nat.cast_ofNat, Chebyshev.C_add_two, eval_sub, eval_mul,
      eval_X, ← Nat.cast_one (R := ℤ), ← Nat.cast_add, ih, ih', pow_succ a (n+1),
      pow_succ b (n+1), pow_succ, pow_succ]
    linear_combination (a^n + b^n)*hab

theorem v_frob (p : ℕ) [Fact p.Prime] (z : ZMod p) : v p z = z := by
  let L := AlgebraicClosure (ZMod p)
  let f := algebraMap (ZMod p) L
  let t := f z
  have hm : f (v p z) = v p t := by
    unfold v
    rw [← aeval_algebraMap_apply_eq_algebraMap_eval, Chebyshev.aeval_C]
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (X^2 - C t * X + 1 : L[X]) (by
    rw [show degree (X^2 - C t * X + 1 : L[X]) = 2 by compute_degree!]
    decide)
  simp only [IsRoot.def, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one] at ha
  have hab : a*(t-a) = 1 := by linear_combination -ha
  apply f.injective
  rw [hm]
  calc
    _ = v p (a+(t-a)) := by rw [add_sub_cancel]
    _ = (a+(t-a))^p := by rw [v_sum _ _ hab, add_pow_char]
    _ = f z := by rw [add_sub_cancel]; change (f z)^p = _; rw [← map_pow, ZMod.pow_card]


def factors (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => (q*(i+1)-1)*(q*(i+1)+1)*factors q i

theorem factors_dvd (q lim a p : ℕ) (ha : 1 ≤ a) (hb : a ≤ lim)
    (he : q*a = p+1 ∨ q*a = p-1) (hp : 1 < p) : p ∣ factors q lim := by
  induction lim with
  | zero => omega
  | succ lim ih =>
    rw [factors]
    by_cases h : a = lim+1
    · subst a
      apply dvd_mul_of_dvd_left
      rcases he with h|h
      · exact dvd_mul_of_dvd_left (dvd_of_eq (by omega)) _
      · exact dvd_mul_of_dvd_right (dvd_of_eq (by omega)) _
    · exact dvd_mul_of_dvd_right (ih (by omega)) _

theorem small_loop_prime (m s j lim : ℕ) (hm : 2 ≤ m) (ho : m % 2 = 1)
    (hb : m < (2^(j+2)*lim)^2) (ht : loop m s j = 0)
    (hg : Nat.gcd m (factors (2^(j+2)) lim) = 1) : m.Prime := by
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
  obtain ⟨a, ha⟩ := he
  have hlt : p < 2^(j+2)*lim := by
    by_contra! h
    exact (Nat.not_le.mpr hb) ((Nat.pow_le_pow_left h 2).trans
      (Nat.minFac_sq_le_self (by omega) hn))
  have hlo : 1 ≤ a := by
    by_contra! h
    rw [show a = 0 by omega, mul_zero] at ha
    omega
  have hhi : a ≤ lim := by
    by_contra! h
    have := Nat.mul_lt_mul_of_pos_left h (by positivity : 0 < 2^(j+2))
    omega
  have hdiv := Nat.dvd_gcd hd (factors_dvd _ _ _ _ hlo hhi ha hpp)
  rw [hg] at hdiv
  exact hp.ne_one (Nat.eq_one_of_dvd_one hdiv)
