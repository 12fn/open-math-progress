import Mathlib

noncomputable section
namespace Nine
open Real
set_option maxHeartbeats 800000

/-- Number of perfect matchings. -/
def P : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n + 2 => (n + 1 : ℝ) * P n

lemma P_even (a : ℕ) : 0 < P (2*a) := by
  induction a with
  | zero => norm_num [P]
  | succ a ih =>
    rw [Nat.mul_succ, P]
    positivity

private def L (a : ℕ) := log (P (2*a)) - a * log a
private def Q (t : ℝ) := log (2*t+1) + t * log t - (t+1)*log (t+1)

private lemma Q_anti : AntitoneOn Q (Set.Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt Q (2/(2*x+1) - log (1+1/x)) x := by
    have hi := hasDerivAt_id' x
    have hj := hi.add_const 1
    have hk := ((hi.const_mul 2).add_const 1).log (by dsimp; positivity)
    have he := (hk.add (hi.mul (hi.log hx.ne'))).sub
      (hj.mul (hj.log (by dsimp; positivity)))
    convert! he using 1
    rw [show 1+1/x = (x+1)/x by field_simp, log_div (by positivity) hx.ne']
    field_simp
    ring
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => 2/(2*x+1) - log (1+1/x))
    (convex_Ioi 0)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    have h : 0 < x := interior_subset hx
    apply sub_nonpos.mpr
    convert le_log_one_add_of_nonneg (show 0 ≤ 1/x by positivity) using 1
    field_simp
    ring

private lemma L_step (a : ℕ) (ha : 1 ≤ a) : L (a+1) = L a + Q a := by
  unfold L Q
  rw [Nat.mul_succ, P, log_mul (by positivity) (P_even a).ne']
  push_cast
  ring

private lemma L_bound (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    L (a+b) - L a - L b ≤ log (3/4) := by
  induction b, hb using Nat.le_induction with
  | base =>
    rw [L_step a ha, add_sub_cancel_left]
    have h := Q_anti (show (1:ℝ) ∈ Set.Ioi 0 by norm_num)
      (show (a:ℝ) ∈ Set.Ioi 0 by rw [Set.mem_Ioi]; exact_mod_cast (show 0 < a by omega))
      (by exact_mod_cast ha)
    have h1 : Q 1 - L 1 = log (3/4) := by
      rw [log_div (by norm_num) (by norm_num), show (4:ℝ) = 2^2 by norm_num, log_pow]
      norm_num [L,Q,P]
    linarith
  | succ b hb ih =>
    rw [← Nat.add_assoc, L_step _ (by omega), L_step b hb]
    have h := Q_anti (show (b:ℝ) ∈ Set.Ioi 0 by rw [Set.mem_Ioi]; exact_mod_cast (show 0 < b by omega))
      (show ((a+b:ℕ):ℝ) ∈ Set.Ioi 0 by rw [Set.mem_Ioi]; exact_mod_cast (show 0 < a+b by omega))
      (by exact_mod_cast (show b ≤ a+b by omega))
    linarith

private lemma am (x : ℝ) (hx : 0 < x) (a n : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) :
    a * (log x + log n - log a) ≤ x * n - a := by
  have h : (0:ℝ) < a := by exact_mod_cast ha
  have h' : (0:ℝ) < n := by exact_mod_cast hn
  have ht := log_le_sub_one_of_pos (show 0 < x * n / a by positivity)
  rw [log_div (by positivity) h.ne', log_mul hx.ne' h'.ne'] at ht
  exact (mul_le_mul_of_nonneg_left ht h.le).trans_eq (by field_simp)

theorem moment (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hs : x+y = 1)
    (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    P (2*(a+b)) * (x^a * y^b) ≤ 3/4 * (P (2*a) * P (2*b)) := by
  have hp := P_even (a+b)
  have hu := P_even a
  have hv := P_even b
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul hp.ne' (by positivity), log_mul (by positivity) (by positivity), log_pow, log_pow,
      log_mul (by positivity) (by positivity), log_mul hu.ne' hv.ne']
  have h := L_bound a b ha hb
  unfold L at h
  have he := add_le_add (am x hx a (a+b) ha (by omega)) (am y hy b (a+b) hb (by omega))
  push_cast at *
  linarith [congrArg (fun z : ℝ => z * (a+b : ℝ)) hs]
end Nine
