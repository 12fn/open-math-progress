import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval

-- q s is the probability of the positive assignment at signed imbalance s.
namespace Inward
noncomputable section
open Finset

structure Rule where
  q : ℤ → ℝ
  lo : ∀ s, 0 ≤ q s
  hi : ∀ s, q s ≤ 1
  sym : ∀ s, q (-s) = 1 - q s
  inward : ∀ s, 0 < s → q s ≤ 1/2

variable (r : Rule)

def P (f : ℤ → ℝ) (s : ℤ) := r.q s * f (s+1) + (1-r.q s) * f (s-1)
def A (f : ℤ → ℝ) (s : ℤ) := r.q s * f (s+1) - (1-r.q s) * f (s-1)

def iter : ℕ → (ℤ → ℝ) → ℤ → ℝ
  | 0, f => f
  | n+1, f => P r (iter n f)

lemma last (n : ℕ) (f : ℤ → ℝ) : iter r (n+1) f = iter r n (P r f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter, ih]; rfl

lemma linear (a b : ℝ) (n : ℕ) (f g : ℤ → ℝ) :
    iter r n (fun x => a*f x + b*g x) = fun x => a*iter r n f x + b*iter r n g x := by
  induction n with
  | zero => rfl
  | succ n ih => funext s; simp only [iter, ih, P]; ring

def Good (f : ℤ → ℝ) := (∀ s, f (-s) = -f s) ∧ ∀ s, 0 < s → 0 ≤ f s

lemma Good.zero {f : ℤ → ℝ} (h : Good f) : f 0 = 0 := by
  have a := h.1 0
  rw [neg_zero] at a
  linarith

lemma good_iter {f : ℤ → ℝ} (h : Good f) (n : ℕ) : Good (iter r n f) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [iter]
    constructor
    · intro s
      unfold P
      rw [r.sym, show -s+1 = -(s-1) by omega, show -s-1 = -(s+1) by omega, ih.1, ih.1]
      ring
    · intro s hs
      have h' : 0 ≤ iter r n f (s-1) := by
        rcases (show 0 ≤ s-1 by omega).eq_or_lt with a|a
        · rw [← a, ih.zero]
        · exact ih.2 _ a
      exact add_nonneg (mul_nonneg (r.lo s) (ih.2 _ (by omega)))
        (mul_nonneg (sub_nonneg.mpr (r.hi s)) h')

def point (k s : ℤ) : ℝ := if k = s then 1 else 0
def mass (n : ℕ) (k : ℤ) := iter r n (point k) 0
def marked (n : ℕ) (k : ℤ) := iter r n (A r (point k)) 0
def flow (n : ℕ) (k : ℤ) :=
  mass r n (k-1)*r.q (k-1)*r.q k - mass r n (k+1)*(1-r.q (k+1))*(1-r.q k)

lemma mass_rec (n : ℕ) (k : ℤ) :
    mass r (n+1) k = r.q (k-1)*mass r n (k-1) + (1-r.q (k+1))*mass r n (k+1) := by
  have h : P r (point k) = fun s =>
      r.q (k-1)*point (k-1) s + (1-r.q (k+1))*point (k+1) s := by
    funext s
    unfold P point
    by_cases h : k = s+1
    · subst k; simp [show s+1+1 ≠ s by omega, show s+1 ≠ s-1 by omega]
    by_cases g : k = s-1
    · subst k; simp [h,show s-1-1 ≠ s by omega]
    simp [h,g,show k-1 ≠ s by omega, show k+1 ≠ s by omega]
  unfold mass
  rw [last, h, linear]

lemma marked_rec (n : ℕ) (k : ℤ) :
    marked r n k = r.q (k-1)*mass r n (k-1) - (1-r.q (k+1))*mass r n (k+1) := by
  have h : A r (point k) = fun s =>
      r.q (k-1)*point (k-1) s + (-(1-r.q (k+1)))*point (k+1) s := by
    funext s
    unfold A point
    by_cases h : k = s+1
    · subst k; simp [show s+1+1 ≠ s by omega, show s+1 ≠ s-1 by omega]
    by_cases g : k = s-1
    · subst k; simp [h,show s-1-1 ≠ s by omega]
    simp [h,g,show k-1 ≠ s by omega, show k+1 ≠ s by omega]
  unfold marked mass
  rw [h, linear]
  ring

lemma mass_pos (n : ℕ) (k : ℤ) : 0 ≤ mass r n k := by
  induction n generalizing k with
  | zero => simp [mass,iter,point]; split <;> norm_num
  | succ n ih =>
    rw [mass_rec]
    exact add_nonneg (mul_nonneg (r.lo _) (ih _))
      (mul_nonneg (sub_nonneg.mpr (r.hi _)) (ih _))

lemma mass_sym (n : ℕ) (k : ℤ) : mass r n (-k) = mass r n k := by
  induction n generalizing k with
  | zero => simp [mass,iter,point]
  | succ n ih =>
    rw [mass_rec, mass_rec, show -k-1 = -(k+1) by omega, show -k+1 = -(k-1) by omega,
      r.sym, r.sym, ih, ih]
    ring

lemma flow_rec (n : ℕ) (k : ℤ) :
    flow r (n+1) k = r.q k * flow r n (k-1) + (1-r.q k) * flow r n (k+1) := by
  simp only [flow, mass_rec, sub_add_cancel, add_sub_cancel_right]
  ring

lemma flow_pos (n : ℕ) (k : ℤ) (hk : 0 ≤ k) : 0 ≤ flow r n k := by
  induction n generalizing k with
  | zero =>
    simp only [flow,mass,iter,point,if_neg (show k+1 ≠ 0 by omega),zero_mul,sub_zero]
    exact mul_nonneg (mul_nonneg (by split <;> norm_num) (r.lo _)) (r.lo _)
  | succ n ih =>
    by_cases h : k = 0
    · subst k
      have e := r.sym 0
      rw [neg_zero] at e
      have e' : r.q 0 = 1/2 := by linarith
      rw [flow,zero_sub,zero_add,mass_sym,r.sym,e']
      exact le_of_eq (by ring)
    rw [flow_rec]
    exact add_nonneg (mul_nonneg (r.lo _) (ih _ (by omega)))
      (mul_nonneg (sub_nonneg.mpr (r.hi _)) (ih _ (by omega)))

lemma marked_sign (n : ℕ) : Good (marked r n) := by
  constructor
  · intro k
    rw [marked_rec, marked_rec, show -k-1 = -(k+1) by omega, show -k+1 = -(k-1) by omega,
      r.sym, r.sym, mass_sym, mass_sym]
    ring
  · intro k hk
    have h := add_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (flow_pos r n k hk.le))
      (mul_nonneg (show 0 ≤ 1-2*r.q k by linarith [r.inward k hk]) (mass_pos r (n+1) k))
    rw [marked_rec]
    rw [flow,mass_rec] at h
    linarith only [h]

lemma iter_congr {f g : ℤ → ℝ} (n : ℕ) (s : ℤ)
    (e : ∀ t : ℤ, s-n ≤ t → t ≤ s+n → f t = g t) :
    iter r n f s = iter r n g s := by
  induction n generalizing s with
  | zero => exact e s (by simp) (by simp)
  | succ n ih =>
    rw [iter,iter,P,P,ih (s+1) (by intro t h k; apply e <;> omega),
      ih (s-1) (by intro t h k; apply e <;> omega)]

lemma iter_sum (n : ℕ) (s : ℤ) (I : Finset ℤ) (f : ℤ → ℝ) :
    iter r n (fun x => ∑ k ∈ I, f k * A r (point k) x) s =
    ∑ k ∈ I, f k * iter r n (A r (point k)) s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [iter,P,ih,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro _ _; ring

theorem sign_test {f : ℤ → ℝ} (h : Good f) (n : ℕ) :
    0 ≤ iter r n (A r f) 0 := by
  let I := Icc (-(n:ℤ)-1) ((n:ℤ)+1)
  have e : iter r n (A r f) 0 = ∑ k ∈ I, f k * marked r n k := by
    unfold marked
    rw [← iter_sum]
    apply iter_congr
    intro s a b
    have g (x : ℤ) (hx : x ∈ I) : ∑ k ∈ I, f k * point k x = f x := by
      simp [point,hx]
    have l := g (s-1) (by apply mem_Icc.mpr; constructor <;> omega)
    have u := g (s+1) (by apply mem_Icc.mpr; constructor <;> omega)
    unfold A
    rw [← l,← u,mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro _ _; ring
  rw [e]
  apply sum_nonneg
  intro k _
  rcases lt_trichotomy k 0 with a|a|a
  · have b := mul_nonneg (h.2 (-k) (by omega)) ((marked_sign r n).2 (-k) (by omega))
    rwa [h.1,(marked_sign r n).1,neg_mul_neg] at b
  · simp [a,h.zero]
  · exact mul_nonneg (h.2 _ a) ((marked_sign r n).2 _ a)

end
end Inward
