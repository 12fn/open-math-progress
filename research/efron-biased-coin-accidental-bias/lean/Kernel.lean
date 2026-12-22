import Walk

noncomputable section
namespace Coin
variable {p : ℝ}

def coeff (p : ℝ) (s : ℤ) := if s = 1 ∨ s = -1 then p*(2*p-1) else 0

-- The two orders of marking a step agree except at distance one.
lemma comm (p : ℝ) (t : ℕ) (s : ℤ) :
    P p (A p (signAt p t)) s - A p (P p (signAt p t)) s =
    signAt p t 1 * coeff p s := by
  have b : signAt p t (-1) = -signAt p t 1 := oddSign p t 1
  simp only [P, A]
  rw [show s+1-1 = s by omega, show s-1+1 = s by omega]
  rcases lt_trichotomy s (-1) with h|h|h
  · simp [prob, coeff, show s < 0 by omega, show s+1 < 0 by omega,
      show s-1 < 0 by omega, show s ≠ 1 by omega, h.ne]
    ring
  · subst s; norm_num [prob, coeff, b]; ring
  by_cases z : s = 0
  · subst s; norm_num [prob, coeff, tie]
  by_cases u : s = 1
  · subst s; norm_num [prob, coeff]; ring
  simp [prob, coeff, show ¬s < 0 by omega, show ¬s+1 < 0 by omega,
    show ¬s-1 < 0 by omega, show s-1 ≠ 0 by omega, show s+1 ≠ 0 by omega,
    z, u, h.ne']
  ring

lemma coeff_pos (h : Valid p) (s : ℤ) : 0 ≤ coeff p s := by
  unfold coeff
  split
  · exact mul_nonneg (by linarith [h.lo]) (by linarith [h.lo])
  · exact le_rfl

-- This single-state bound controls every diagonal difference.
lemma budget (h : Valid p) (s : ℤ) : A p sg s + coeff p s ≤ 1 := by
  have b : p*(2*p-1) ≤ p := mul_le_of_le_one_right (by linarith [h.lo]) (by linarith [h.hi])
  rcases lt_trichotomy s (-1) with e|e|e
  · simp [A, sg, prob, coeff, show s < 0 by omega, show s+1 < 0 by omega,
      show s-1 < 0 by omega, show s ≠ 1 by omega, e.ne]
    linarith [h.lo]
  · subst s; norm_num [A,sg,prob,coeff]; linarith
  by_cases z : s = 0
  · subst s; norm_num [A,sg,prob,coeff]
  by_cases u : s = 1
  · subst s; norm_num [A,sg,prob,coeff]; linarith
  simp [A, sg, prob, coeff, show ¬s < 0 by omega, show ¬s+1 < 0 by omega,
    show ¬s-1 < 0 by omega, show s-1 ≠ 0 by omega, show s+1 ≠ 0 by omega,
    z, u, e.ne']
  linarith [h.lo]

-- Left difference of any upper triangle, with a zero row above it.
def diff (B : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => B 0 j
  | i+1, j => B (i+1) j - B i j

def mass (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => iter p i (coeff p) 0

lemma mass_pos (h : Valid p) (i : ℕ) : 0 ≤ mass p i := by
  cases i with
  | zero => exact zero_le_one
  | succ i =>
    have e := mono h i (coeff_pos h) 0
    rw [const] at e
    exact e

-- Factor an off-diagonal row difference into survival and mass.
lemma diff_eq (p : ℝ) (i j : ℕ) (h : i < j) :
    diff (K p) i j = signAt p (j-i-1) 1 * mass p i := by
  cases i with
  | zero =>
    simp only [diff,K,if_neg h.ne,pair,iter,A,mass]
    have a := oddSign p (j-0-1) 1
    norm_num [prob] at a ⊢
    rw [a]; ring
  | succ i =>
    let t := j-(i+1)-1
    have e : P p (A p (signAt p t)) = fun s =>
        A p (signAt p (t+1)) s + signAt p t 1 * coeff p s := by
      funext s
      change _ = A p (P p (signAt p t)) s + _
      linarith [comm p t s]
    simp only [diff,K,if_neg h.ne,if_neg (show i ≠ j by omega),pair,mass,
      show j-i-1 = t+1 by omega,next p i]
    rw [e, linear]; ring

lemma capacity (h : Valid p) (i : ℕ) : mass p i ≤ diff (K p) i i := by
  cases i with
  | zero => simp [mass,diff,K]
  | succ i =>
    have b (s : ℤ) : A p sg s + 1 * coeff p s ≤ 1 := by simpa using budget h s
    have e := mono h i b 0
    rw [linear,const] at e
    simp [mass,diff,K,pair,signAt,iter]
    linarith

lemma drop_pos (h : Valid p) (i j : ℕ) (e : i ≤ j) : 0 ≤ diff (K p) i j := by
  rcases e.eq_or_lt with a|a
  · subst j; exact le_trans (mass_pos h i) (capacity h i)
  · rw [diff_eq p i j a]
    exact mul_nonneg (survival h _ 1 (by decide)).1 (mass_pos h i)

lemma drop_decr (h : Valid p) (i j : ℕ) (e : i ≤ j) :
    diff (K p) i (j+1) ≤ diff (K p) i j := by
  rw [diff_eq p i (j+1) (by omega)]
  rcases e.eq_or_lt with a|a
  · subst j
    simpa [signAt,iter,sg] using (show signAt p 0 1 * mass p i ≤ diff (K p) i i by
      norm_num [signAt,iter,sg]; exact capacity h i)
  · rw [diff_eq p i j a, show j+1-i-1 = j-i-1+1 by omega]
    exact mul_le_mul_of_nonneg_right (survival h _ 1 (by decide)).2 (mass_pos h i)

lemma same (p : ℝ) (i : ℕ) :
    K p (min i 0) (max i 0) = K p (min i 1) (max i 1) := by
  have b : K p 0 1 = 1 := by norm_num [K,pair,iter,A,signAt,prob,sg]
  rcases lt_trichotomy i 1 with e|e|e
  · rw [show i=0 by omega]; simp [b,show K p 0 0=1 by simp [K]]
  · subst i; simp [b,show K p 1 1=1 by simp [K]]
  · have a := diff_eq p 1 i e
    norm_num [diff,mass,iter,coeff] at a
    rw [min_eq_right e.le, max_eq_left e.le, min_eq_right (Nat.zero_le i),
      max_eq_left (Nat.zero_le i)]
    linarith
end Coin
