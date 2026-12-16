import Gsupport
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def factorWeight (t : ℝ) (m : ℕ) :=
  tilt t m / tilt t (carmichael m) / m

lemma factorWeight_nn (t : ℝ) (m : ℕ) : 0 ≤ factorWeight t m := by
  unfold factorWeight tilt
  positivity

lemma tilt_succ {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/10) {q : ℕ} (hq : q.Prime) :
    tilt t q ≤ 2 * tilt t (q-1) := by
  have hx : 0 < q-1 := by have := hq.two_le; omega
  have hp := hq.pos
  have hu : q ≤ 2*(q-1) := by omega
  have he : tilt t q ≤ tilt t (2*(q-1)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (by exact_mod_cast hu)) ht)
  rw [tilt_mul t (by decide) hx] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  rw [tilt,Nat.cast_ofNat,← Real.le_log_iff_exp_le (by norm_num)]
  nlinarith [Real.log_two_gt_d9]

lemma factor_grow {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/10) {m q : ℕ} (hm : 0 < m)
    (hq : q.Prime) (ho : q ≠ 2) (hs : Squarefree (m*q)) :
    factorWeight t (m*q) ≤
      2 * factorWeight t m * (1/(q:ℝ) * tilt t ((q-1).gcd (carmichael m))) := by
  have hp := hq.pos
  have h1 : 0 < q-1 := by have := hq.two_le; omega
  have h2 := lam_pos hm
  have h3 := Nat.gcd_pos_of_pos_left (carmichael m) h1
  have h4 := lam_pos (Nat.mul_pos hm hp)
  have he : tilt t ((q-1).gcd (carmichael m)) * tilt t (carmichael (m*q)) =
      tilt t (carmichael m) * tilt t (q-1) := by
    rw [← tilt_mul t h3 h4,← tilt_mul t h2 h1,carmichael_mul (Nat.coprime_of_squarefree_mul hs),
      lam_prime hq ho,Nat.gcd_comm,Nat.gcd_mul_lcm]
  unfold factorWeight
  rw [tilt_mul t hm hp,Nat.cast_mul]
  have h5 : 0 < tilt t (carmichael m) := Real.exp_pos _
  have h6 : 0 < tilt t (carmichael (m*q)) := Real.exp_pos _
  have h7 : 0 < tilt t m := Real.exp_pos _
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left (tilt_succ ht ht' hq) h5.le]
#print axioms factor_grow

end OMA.A277312
