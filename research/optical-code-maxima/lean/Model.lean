import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

namespace OOC

/-- A second representation of the difference from b to a. -/
structure Q where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
deriving DecidableEq, Repr

variable {k v : ℕ} {x : ℕ → ZMod v} {q r : Q}

def Q.form (k : ℕ) (q : Q) : Bool :=
  q.a < k && q.b < k && q.c < k && q.d < k &&
  q.a != q.b && q.c != q.d && q.a != q.c && q.b != q.d &&
  (q.a != q.d || q.b != q.c)

theorem form_iff : q.form k = true ↔
    q.a < k ∧ q.b < k ∧ q.c < k ∧ q.d < k ∧
    q.a ≠ q.b ∧ q.c ≠ q.d ∧ q.a ≠ q.c ∧ q.b ≠ q.d ∧
    (q.a ≠ q.d ∨ q.b ≠ q.c) := by
  simp [Q.form, and_assoc]

def RealQ (k : ℕ) (x : ℕ → ZMod v) (q : Q) : Prop :=
  q.form k ∧ x q.a - x q.b = x q.c - x q.d

def Exc (a b : ℕ) : Prop := a < 2 ∧ b < 2

structure Good (k : ℕ) (x : ℕ → ZMod v) : Prop where
  bound : 2 ≤ k ∧ k ≤ 7
  inj : ∀ i j, i < k → j < k → x i = x j → i = j
  unique : ∀ {q r}, RealQ k x q → RealQ k x r → q.a = r.a → q.b = r.b → q = r
  rich : ∀ a b, a < k → b < k → a ≠ b →
    (¬ Exc a b ↔ ∃ c d, RealQ k x ⟨a,b,c,d⟩)
  spread : ∀ g : ℕ, g.gcd v < k*(k-1)/2 →
    (∀ i, i < k → (g : ZMod v) * (x i - x 0) = 0) → False

def num (a b : ℕ) := 8*a+b

def edge (a b : ℕ) : ℕ := 2^num a b ||| 2^num b a

def Q.mask (q : Q) :=
  edge q.a q.b ||| edge q.c q.d ||| edge q.a q.c ||| edge q.b q.d

theorem Q.first (q : Q) : q.mask.testBit (num q.a q.b) := by
  simp [Q.mask, edge, Nat.testBit_or, Nat.testBit_two_pow]

def Q.rev (q : Q) : Q := ⟨q.b,q.a,q.d,q.c⟩
def Q.exch (q : Q) : Q := ⟨q.c,q.d,q.a,q.b⟩
def Q.tr (q : Q) : Q := ⟨q.a,q.c,q.b,q.d⟩

theorem RealQ.rev (h : RealQ k x q) : RealQ k x q.rev := by
  obtain ⟨ha,hb,hc,hd,hab,hcd,hac,hbd,he⟩ := form_iff.mp h.1
  exact ⟨form_iff.mpr ⟨hb,ha,hd,hc,hab.symm,hcd.symm,hbd,hac,he.symm⟩,
    by simp only [Q.rev, ← neg_sub (x q.a), ← neg_sub (x q.c), h.2]⟩

theorem RealQ.exch (h : RealQ k x q) : RealQ k x q.exch := by
  obtain ⟨ha,hb,hc,hd,hab,hcd,hac,hbd,he⟩ := form_iff.mp h.1
  exact ⟨form_iff.mpr ⟨hc,hd,ha,hb,hcd,hab,hac.symm,hbd.symm,
      he.symm.imp Ne.symm Ne.symm⟩, h.2.symm⟩

theorem RealQ.tr (h : RealQ k x q) : RealQ k x q.tr := by
  obtain ⟨ha,hb,hc,hd,hab,hcd,hac,hbd,he⟩ := form_iff.mp h.1
  exact ⟨form_iff.mpr ⟨ha,hc,hb,hd,hac,hbd,hab,hcd,he.imp id Ne.symm⟩,
     by simp only [Q.tr]; linear_combination h.2⟩

@[simp] theorem mask_rev (q : Q) : q.rev.mask = q.mask := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Q.mask,Q.rev,edge,Nat.testBit_or]
  ac_rfl

@[simp] theorem mask_exch (q : Q) : q.exch.mask = q.mask := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Q.mask,Q.exch,edge,Nat.testBit_or]
  ac_rfl

@[simp] theorem mask_tr (q : Q) : q.tr.mask = q.mask := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Q.mask,Q.tr,Nat.testBit_or]
  ac_rfl

theorem RealQ.atBit (h : RealQ k x q) {i} (hi : q.mask.testBit i) :
    ∃ r, RealQ k x r ∧ r.mask = q.mask ∧ num r.a r.b = i := by
  simp only [Q.mask, edge, Nat.testBit_or, Bool.or_eq_true,
    Nat.testBit_two_pow, decide_eq_true_eq] at hi
  rcases hi with (((e|e)|(e|e))|(e|e))|(e|e)
  · exact ⟨q,h,rfl,e⟩
  · exact ⟨_,h.rev,by simp,e⟩
  · exact ⟨_,h.exch,by simp,e⟩
  · exact ⟨_,h.exch.rev,by simp,e⟩
  · exact ⟨_,h.tr,by simp,e⟩
  · exact ⟨_,h.tr.rev,by simp,e⟩
  · exact ⟨_,h.tr.exch,by simp,e⟩
  · exact ⟨_,h.tr.exch.rev,by simp,e⟩

abbrev State := List Q
def used : State → ℕ
  | [] => edge 0 1
  | q::s => q.mask ||| used s

def Holds (k : ℕ) (x : ℕ → ZMod v) (s : State) := ∀ q ∈ s, RealQ k x q

theorem new_mask (G : Good k x) {s} (S : Holds k x s) (h : RealQ k x q)
    (free : (used s).testBit (num q.a q.b) = false) :
    q.mask &&& used s = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : q.mask.testBit i = true
  · obtain ⟨r,hr,erm,eri⟩ := h.atBit hi
    obtain ⟨ha,hb,_,_,hab,_⟩ := form_iff.mp hr.1
    have hk := G.bound
    simp only [hi, Bool.true_and]
    induction s with
    | nil =>
      have hn := (G.rich r.a r.b ha hb hab).mpr ⟨_,_,hr⟩
      simp only [used, edge, Nat.testBit_or, Nat.testBit_two_pow]
      unfold Exc at hn
      unfold num at *
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      omega
    | cons t s ih =>
      simp only [used,Nat.testBit_or,Bool.or_eq_false_iff] at free ⊢
      refine ⟨?_, ih (fun p hp => S p (by simp [hp])) free.2⟩
      by_contra! hc
      obtain ⟨u,hu,eum,eui⟩ := (S t (by simp)).atBit (i := i) (by simpa using hc)
      obtain ⟨hua,hub,_⟩ := form_iff.mp hu.1
      unfold num at eri eui
      have re := G.unique hr hu (by omega) (by omega)
      rw [← re,erm] at eum
      have := free.1
      rw [← eum,q.first] at this
      contradiction
  · simp [hi]

end OOC
