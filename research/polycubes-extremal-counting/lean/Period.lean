import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! Fixed-dimension counting. Period two in the quotient q.
The coefficient sequences are defined by positive-part recurrences. -/
namespace Extremal.Period

abbrev Seq := ℕ → ℚ

def shift (f : Seq) (s : ℕ) : Seq := fun a => f (a+s)
def diff (f : Seq) : Seq := fun a => f (a+2) - f a

def delta : ℕ → Seq → Seq
  | 0, f => f
  | n+1, f => delta n (diff f)

/-- The kth forward difference with step two vanishes throughout a ≥ 1. -/
def Vanish (k : ℕ) (f : Seq) : Prop := ∀ a, 1 ≤ a → delta k f a = 0

variable {f g : Seq} {k m n : ℕ}

theorem Vanish.add (hf : Vanish k f) (hg : Vanish k g) :
    Vanish k (fun a => f a + g a) := by
  induction k generalizing f g with
  | zero =>
    intro a ha
    change f a + g a = 0
    exact (congrArg₂ (· + ·) (hf a ha) (hg a ha)).trans (add_zero _)
  | succ k ih =>
    change Vanish k (diff _)
    rw [show diff (fun a => f a + g a) = (fun a => diff f a + diff g a) by
      funext a; simp only [diff]; ring]
    exact ih hf hg

theorem Vanish.shifted (hf : Vanish k f) (s : ℕ) : Vanish k (shift f s) := by
  induction k generalizing f with
  | zero => exact fun a ha => hf (a+s) (by omega)
  | succ k ih =>
    change Vanish k (diff _)
    rw [show diff (shift f s) = shift (diff f) s by
      funext a; simp [diff,shift,Nat.add_right_comm a s 2]]
    exact ih hf

theorem Vanish.more (hf : Vanish k f) : Vanish (k+1) f := by
  induction k generalizing f with
  | zero =>
    intro a ha
    change f (a+2) - f a = 0
    have h0 : f a = 0 := hf a ha
    have h1 : f (a+2) = 0 := hf (a+2) (by omega)
    rw [h0,h1,sub_zero]
  | succ k ih => exact ih (f:=diff f) hf

theorem Vanish.weaken (hf : Vanish k f) (h : k ≤ n) : Vanish n f := by
  induction n, h using Nat.le_induction with
  | base => exact hf
  | succ _ _ ih => exact ih.more

private theorem zero_mul (hf : Vanish 0 f) (g : Seq) (n : ℕ) :
    Vanish n (fun a => f a * g a) :=
  Vanish.weaken (k:=0) (f:=fun a => f a * g a)
    (fun a ha => by
      have hz : f a = 0 := hf a ha
      simp [delta,hz]) (Nat.zero_le n)

/-- Product rule for sequences of degree at most m and n on both parities. -/
theorem Vanish.mul (hf : Vanish (m+1) f) (hg : Vanish (n+1) g) :
    Vanish (m+n+1) (fun a => f a * g a) := by
  induction m generalizing n f g with
  | zero =>
    induction n generalizing g f with
    | zero =>
      intro a ha
      have hf' : f (a+2)-f a = 0 := hf a ha
      have hg' : g (a+2)-g a = 0 := hg a ha
      change f (a+2) * g (a+2) - f a * g a = 0
      rw [sub_eq_zero.mp hf',sub_eq_zero.mp hg',sub_self]
    | succ n ih =>
      change Vanish (0+(n+1)) (diff _)
      rw [show diff (fun a => f a * g a) =
            (fun a => diff f a * g a + shift f 2 a * diff g a) by
            funext a; simp only [diff,shift]; ring]
      have hleft := zero_mul (f:=diff f) hf g (0+(n+1))
      have hright := ih (g:=diff g) (hf.shifted 2) hg
      exact hleft.add hright
  | succ m ih =>
    induction n generalizing g f with
    | zero =>
      change Vanish (m+1+0) (diff _)
      rw [show diff (fun a => f a * g a) =
            (fun a => diff f a * g a + diff g a * shift f 2 a) by
            funext a; simp only [diff,shift]; ring]
      exact (ih (f:=diff f) hf hg).add (zero_mul hg _ _)
    | succ n jh =>
      change Vanish (m+1+(n+1)) (diff _)
      rw [show diff (fun a => f a * g a) =
            (fun a => diff f a * g a + shift f 2 a * diff g a) by
            funext a; simp only [diff,shift]; ring]
      have hleft := ih (f:=diff f) hf hg
      rw [show m+1+(n+1) = m+(n+1)+1 by omega]
      exact hleft.add (by
        rw [show m+(n+1)+1 = m+1+n+1 by omega]
        exact jh (hf.shifted 2) hg)


/-- Add a positive part of weight one or two respectively. -/
def onePart (f : Seq) : Seq
  | 0 => 0
  | n+1 => f n + onePart f n

def twoPart (f : Seq) : Seq
  | 0 => 0
  | 1 => 0
  | n+2 => f n + twoPart f n

/-- For a list of orbit weights (false = 1, true = 2), the coefficient
function of the product of the corresponding positive geometric series. -/
def coeff : List Bool → Seq
  | [] => fun a => if a = 0 then 1 else 0
  | false :: ws => onePart (coeff ws)
  | true :: ws => twoPart (coeff ws)

theorem coeff_order (ws : List Bool) : Vanish ws.length (coeff ws) := by
  induction ws with
  | nil =>
    intro a ha
    simp [delta,coeff,show a ≠ 0 by omega]
  | cons w ws ih =>
    change Vanish ws.length (diff (coeff (w::ws)))
    cases w
    · rw [show diff (coeff (false::ws)) =
           (fun a => shift (coeff ws) 1 a + coeff ws a) by
             funext a; simp only [diff,coeff,onePart,shift]; ring]
      exact (ih.shifted 1).add ih
    · rw [show diff (coeff (true::ws)) = coeff ws by
            funext a; simp only [diff,coeff,twoPart]; ring]
      exact ih

/-- A nonempty list of orbit weights for one colour cycle and the offset
of its assigned width from q (in the application 0 or 1). -/
structure Factor where
  head : Bool
  tail : List Bool
  offset : ℕ

def value (x : Factor) : Seq := shift (coeff (x.head :: x.tail)) x.offset
def term : List Factor → Seq
  | [] => fun _ => 1
  | x :: xs => fun a => value x a * term xs a
def degree : List Factor → ℕ
  | [] => 0
  | x :: xs => x.tail.length + degree xs

theorem term_order (xs : List Factor) : Vanish (degree xs + 1) (term xs) := by
  induction xs with
  | nil => intro a _; simp [delta,degree,diff,term]
  | cons x xs ih =>
    have hv : Vanish (x.tail.length+1) (value x) :=
      (coeff_order (x.head :: x.tail)).shifted _
    exact hv.mul ih

/-- A fixed count or Burnside sum after distributing sums and products. -/
def weighted : List (ℚ × List Factor) → Seq
  | [] => fun _ => 0
  | (w,xs)::ts => fun a => w * term xs a + weighted ts a

theorem weighted_order (ts : List (ℚ × List Factor)) (d : ℕ)
    (bound : ∀ t ∈ ts, degree t.2 ≤ d) :
    Vanish (d+1) (weighted ts) := by
  induction ts with
  | nil =>
    exact Vanish.weaken (k:=0) (f:=weighted []) (by intro a _; rfl) (Nat.zero_le _)
  | cons t ts ih =>
    rcases t with ⟨w,xs⟩
    have hc : Vanish (0+1) (fun _ => w) := by intro a _; exact sub_self w
    have hw := hc.mul (term_order xs)
    have h := bound (w,xs) List.mem_cons_self
    change degree xs ≤ d at h
    exact (hw.weaken (n:=d+1) (by omega)).add (ih fun t ht => bound _ (List.mem_cons_of_mem _ ht))

/-- Newton's formula from the first positive argument of either parity.
The integer d+1 is the number of values needed on that progression. -/
theorem newton (d : ℕ) (hf : Vanish (d+1) f) {b : ℕ} (hb : 1 ≤ b) (m : ℕ) :
    f (b+2*m) = ∑ j ∈ Finset.range (d+1), delta j f b * (m.choose j : ℚ) := by
  induction d generalizing f m with
  | zero =>
    simp only [Nat.zero_add,Finset.sum_range_one,delta,Nat.choose_zero_right,Nat.cast_one,mul_one]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show b+2*(m+1) = b+2*m+2 by omega]
      exact (sub_eq_zero.mp (hf (b+2*m) (by omega))).trans ih
  | succ d ih =>
    induction m with
    | zero =>
      simp [Nat.choose_eq_zero_of_lt, Finset.sum_range_succ',delta]
    | succ m jh =>
      have step := ih (f:=diff f) hf m
      have rhs (n : ℕ) :
          (∑ j ∈ Finset.range (d+1+1), delta j f b * (n.choose j : ℚ)) =
          (∑ j ∈ Finset.range (d+1), delta j (diff f) b * (n.choose (j+1) : ℚ)) + f b := by
        rw [Finset.sum_range_succ']
        simp only [delta,Nat.choose_zero_right,Nat.cast_one,mul_one]
      rw [rhs] at jh
      rw [rhs, show b+2*(m+1) = b+2*m+2 by omega]
      simp only [Nat.choose_succ_succ, Nat.cast_add, mul_add, Finset.sum_add_distrib]
      rw [← step, add_assoc (diff f (b+2*m)), ← jh]
      simp only [diff,sub_add_cancel]

theorem formula (ts : List (ℚ × List Factor)) (d : ℕ)
    (bound : ∀ t ∈ ts, degree t.2 ≤ d) {b : ℕ} (hb : 1 ≤ b) (m : ℕ) :
    weighted ts (b+2*m) =
      ∑ j ∈ Finset.range (d+1), delta j (weighted ts) b * (m.choose j : ℚ) :=
  newton d (weighted_order ts d bound) hb m

#print axioms formula
end Extremal.Period
