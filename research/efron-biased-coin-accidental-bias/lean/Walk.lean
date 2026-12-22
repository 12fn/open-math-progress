import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Coin
-- Probability of the positive assignment at signed imbalance s.
def prob (p : ℝ) (s : ℤ) : ℝ := if s < 0 then p else if s = 0 then 1/2 else 1-p
def sg (s : ℤ) : ℝ := if s < 0 then -1 else if s = 0 then 0 else 1

def P (p : ℝ) (f : ℤ → ℝ) (s : ℤ) : ℝ :=
  prob p s * f (s+1) + (1-prob p s) * f (s-1)

-- One step weighted by the assignment itself.
def A (p : ℝ) (f : ℤ → ℝ) (s : ℤ) : ℝ :=
  prob p s * f (s+1) - (1-prob p s) * f (s-1)

def iter (p : ℝ) : ℕ → (ℤ → ℝ) → ℤ → ℝ
  | 0, f => f
  | n+1, f => P p (iter p n f)

def signAt (p : ℝ) (t : ℕ) := iter p t sg

structure Valid (p : ℝ) : Prop where
  lo : 1/2 ≤ p
  hi : p ≤ 1

variable {p : ℝ}

lemma bounds (h : Valid p) (s : ℤ) : 0 ≤ prob p s ∧ prob p s ≤ 1 := by
  unfold prob
  split_ifs <;> constructor <;> linarith [h.lo,h.hi]

lemma mono (h : Valid p) (t : ℕ) {f g : ℤ → ℝ} (e : ∀ s, f s ≤ g s) :
    ∀ s, iter p t f s ≤ iter p t g s := by
  induction t with
  | zero => exact e
  | succ t ih =>
    intro s
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _) (bounds h s).1)
      (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr (bounds h s).2))

lemma linear (p c : ℝ) (n : ℕ) (f g : ℤ → ℝ) :
    iter p n (fun s => f s + c * g s) = fun s => iter p n f s + c * iter p n g s := by
  induction n with
  | zero => rfl
  | succ n ih => funext s; simp only [iter, ih, P]; ring

lemma scale (p c : ℝ) (n : ℕ) (f : ℤ → ℝ) :
    iter p n (fun s => c * f s) = fun s => c * iter p n f s := by
  induction n with
  | zero => rfl
  | succ n ih => funext s; simp only [iter, ih, P]; ring

lemma const (p c : ℝ) (n : ℕ) : iter p n (fun _ => c) = fun _ => c := by
  induction n with
  | zero => rfl
  | succ n ih => funext s; simp only [iter, ih, P]; ring

lemma next (p : ℝ) (n : ℕ) (f : ℤ → ℝ) : iter p (n+1) f = iter p n (P p f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter, ih]; rfl

lemma oddSign (p : ℝ) (n : ℕ) (s : ℤ) : signAt p n (-s) = -signAt p n s := by
  induction n generalizing s with
  | zero =>
    change sg (-s) = -sg s
    unfold sg
    split_ifs <;> first | omega | ring
  | succ n ih =>
    change P p (signAt p n) (-s) = -P p (signAt p n) s
    have e : prob p (-s) = 1 - prob p s := by
      unfold prob
      split_ifs <;> first | omega | ring
    unfold P
    rw [e, show -s+1 = -(s-1) by omega, show -s-1 = -(s+1) by omega, ih, ih]
    ring

lemma tie (p : ℝ) (n : ℕ) : signAt p n 0 = 0 := by
  have e := oddSign p n 0
  rw [neg_zero] at e
  linarith

-- On nonnegative states, the expected sign decreases with time and stays nonnegative.
lemma survival (h : Valid p) (n : ℕ) (s : ℤ) (hs : 0 ≤ s) :
    0 ≤ signAt p n s ∧ signAt p (n+1) s ≤ signAt p n s := by
  induction n generalizing s with
  | zero =>
    by_cases z : s = 0
    · subst s; simp [tie]
    change 0 ≤ sg s ∧ P p sg s ≤ sg s
    have : sg s = 1 := by simp [sg,hs.not_gt,z]
    rw [this]
    have up (u : ℤ) : sg u ≤ 1 := by unfold sg; split_ifs <;> norm_num
    have e := mono h 1 up s
    rw [const] at e
    exact ⟨zero_le_one,e⟩
  | succ n ih =>
    by_cases z : s = 0
    · subst s; simp [tie]
    obtain ⟨a,b⟩ := ih (s+1) (by omega)
    obtain ⟨c,d⟩ := ih (s-1) (by omega)
    have e := (bounds h s).1
    have f := sub_nonneg.mpr (bounds h s).2
    exact ⟨add_nonneg (mul_nonneg e a) (mul_nonneg f c),
      add_le_add (mul_le_mul_of_nonneg_left b e) (mul_le_mul_of_nonneg_left d f)⟩

-- A path is padded with zeros after the last trial.
abbrev Path := ℕ → ℝ
def push (u : ℝ) (x : Path) : Path
  | 0 => u
  | i+1 => x i

def avg (p : ℝ) : ℕ → ℤ → (Path → ℝ) → ℝ
  | 0, _, F => F (fun _ => 0)
  | n+1, s, F =>
    prob p s * avg p n (s+1) (fun x => F (push 1 x)) +
    (1-prob p s) * avg p n (s-1) (fun x => F (push (-1) x))

lemma avg_const (p c : ℝ) (n : ℕ) (s : ℤ) : avg p n s (fun _ => c) = c := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [avg, ih]; ring

lemma avg_neg (p : ℝ) (n : ℕ) (s : ℤ) (F : Path → ℝ) :
    avg p n s (fun x => -F x) = -avg p n s F := by
  induction n generalizing s F with
  | zero => rfl
  | succ n ih => rw [avg, avg, ih, ih]; ring

lemma mean (p : ℝ) (n i : ℕ) (hi : i < n) (s : ℤ) :
    avg p n s (fun x => x i) = -(2*p-1) * signAt p i s := by
  induction n generalizing i s with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [avg, push, avg_const, signAt, iter, sg, prob]
      split_ifs <;> ring
    | succ i =>
      simp only [avg, push, ih i (by omega), signAt, iter, P]
      ring

lemma diag (p : ℝ) (n i : ℕ) (hi : i < n) (s : ℤ) :
    avg p n s (fun x => x i * x i) = 1 := by
  induction n generalizing i s with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp only [avg, push, avg_const]; ring
    | succ i => simp only [avg, push, ih i (by omega)]; ring

-- The first marked assignment has index i. There are t intervening trials.
def pair (p : ℝ) (i t : ℕ) := iter p i (A p (signAt p t))

lemma cross (p : ℝ) (n i t : ℕ) (hi : i+t+1 < n) (s : ℤ) :
    avg p n s (fun x => x i * x (i+t+1)) = -(2*p-1) * pair p i t s := by
  induction n generalizing i s with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [zero_add, avg, push, one_mul, neg_one_mul, avg_neg, mean p n t (by omega),
        pair, iter, A]
      ring
    | succ i =>
      rw [show i+1+t+1 = (i+t+1)+1 by omega]
      simp only [avg, push, ih i (by omega), pair, iter, P]
      ring

def cov (p : ℝ) (n i j : ℕ) :=
  avg p n 0 (fun x => x i * x j) -
    avg p n 0 (fun x => x i) * avg p n 0 (fun x => x j)

def K (p : ℝ) (i j : ℕ) := if i = j then 1 else pair p i (j-i-1) 0

lemma cov_formula (p : ℝ) (n i j : ℕ) (hi : i < n) (hj : j < n) :
    cov p n i j = (if i = j then 2*p else 0) - (2*p-1) * K p (min i j) (max i j) := by
  simp only [cov, mean p n i hi, mean p n j hj, tie, mul_zero, sub_zero]
  have e (a b : ℕ) (ab : a < b) (bn : b < n) :
      avg p n 0 (fun x => x a * x b) = -(2*p-1) * K p a b := by
    have u := cross p n a (b-a-1) (by omega) 0
    rw [show a+(b-a-1)+1=b by omega] at u
    simpa [K,ab.ne] using u
  rcases lt_trichotomy i j with a|a|a
  · rw [min_eq_left a.le,max_eq_right a.le,e i j a hj,if_neg a.ne]; ring
  · subst j; simp [diag p n i hi, K]
  · rw [min_eq_right a.le,max_eq_left a.le,if_neg a.ne']
    rw [show (fun x : Path => x i * x j) = (fun x => x j * x i) by funext x; exact mul_comm _ _]
    rw [e j i a hi]; ring

end Coin
