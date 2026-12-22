import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! §2. Ordinals of leaves in the smaller-first order start at 0.
The block of x has index x/m. -/
namespace Reversal
open Finset

inductive Shape where
  | leaf
  | fork (l r : Shape)

def size : Shape → ℕ
  | .leaf => 1
  | .fork l r => size l + size r

/-- Necessary triple constraint on an agreeing set: if x is a left leaf
and y,z are distinct right leaves, x peels first in the host, so its
block must come first on the opponent comb. -/
inductive Compatible (m : ℕ) : Shape → ℕ → Finset ℕ → Prop where
  | tip {o S} : (∀ x ∈ S, x = o) → Compatible m .leaf o S
  | node {l r o L R} : size l ≤ size r →
      Compatible m l o L → Compatible m r (o+size l) R →
      (∀ x ∈ L, ∀ y ∈ R, ∀ z ∈ R, y ≠ z → y/m < x/m) →
      Compatible m (.fork l r) o (L ∪ R)

theorem inside {m T o S} (h : Compatible m T o S) :
    ∀ x ∈ S, o ≤ x ∧ x < o + size T := by
  induction h with
  | tip ht =>
    intro x hx
    rw [ht x hx, size]
    omega
  | node _ _ _ _ il ir =>
    intro x hx
    rw [size]
    rcases mem_union.mp hx with l|r
    · have b := il x l
      omega
    · have b := ir x r
      omega

def Transversal (m : ℕ) (S : Finset ℕ) :=
  ∀ x ∈ S, ∀ y ∈ S, x/m = y/m → x = y

lemma short {m o T S} (pos : 0 < m) (h : Compatible m T o S)
    (tr : Transversal m S) (small : size T ≤ m) : S.card ≤ 2 := by
  have sub (x : ℕ) (hx : x ∈ S) : x/m ∈ ({o/m,o/m+1} : Finset ℕ) := by
    obtain ⟨a,b⟩ := inside h x hx
    have c : o/m ≤ x/m := Nat.div_le_div_right a
    have d : x/m < o/m + 2 := by
      rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm]
      have e := Nat.lt_mul_div_succ o pos
      rw [show o/m + 2 = o/m + 1 + 1 by omega, Nat.mul_add, Nat.mul_one]
      omega
    simp only [mem_insert,mem_singleton]
    omega
  refine (card_le_card_of_injOn (fun x => x/m) sub ?_).trans card_le_two
  exact fun x hx y hy => tr x hx y hy

theorem reverseBound {m T o S} (pos : 0 < m) (h : Compatible m T o S)
    (tr : Transversal m S) (k : ℕ) (lim : size T ≤ 2^k*m) : S.card ≤ k+2 := by
  induction h generalizing k with
  | tip ht =>
    have le : Finset.card _ ≤ 1 := card_le_one.mpr
      (fun x hx y hy => (ht x hx).trans (ht y hy).symm)
    omega
  | @node l r o L R sm hl hr peel il ir =>
    have left : Transversal m L := fun x hx y hy =>
      tr x (mem_union_left _ hx) y (mem_union_left _ hy)
    have right : Transversal m R := fun x hx y hy =>
      tr x (mem_union_right _ hx) y (mem_union_right _ hy)
    rw [size] at lim
    rcases L.eq_empty_or_nonempty with he|⟨x,hx⟩
    · rw [he,empty_union]
      exact ir right k (by omega)
    have one : R.card ≤ 1 := by
      apply card_le_one.mpr
      intro y hy z hz
      by_contra yz
      have xy := (inside hl x hx).2.le.trans (inside hr y hy).1
      exact (peel x hx y hy z hz yz).not_ge (Nat.div_le_div_right xy)
    cases k with
    | zero =>
      simp only [pow_zero,one_mul] at lim
      exact short pos (.node sm hl hr peel) tr (by rw [size]; omega)
    | succ k =>
      rw [Nat.pow_succ', Nat.mul_assoc] at lim
      have b := il left k (by omega)
      exact (card_union_le L R).trans (by omega)

/-- A varying sequence of step sizes. A single child pair of scores
bounds all children at that step. -/
inductive Cost (F : ℕ) (B : ℕ → ℕ) : ℕ → ℕ → ℕ → Prop where
  | start : Cost F B 0 1 1
  | graft {i r u R A} : Cost F B i r u → R ≤ F*r → A ≤ u+B i*r →
      Cost F B (i+1) R A

theorem budget {F D K i r u : ℕ} {B : ℕ → ℕ}
    (scale : ∀ j < D, (2*D)*(B j*F^j) ≤ K)
    (h : Cost F B i r u) (lim : i ≤ D) :
    r ≤ F^i ∧ (2*D)*u ≤ 2*D+i*K := by
  induction h with
  | start => simp
  | @graft i r u R A _ hr ha ih =>
    obtain ⟨pr,pu⟩ := ih (by omega)
    constructor
    · rw [Nat.pow_succ']
      exact hr.trans (Nat.mul_le_mul_left F pr)
    · have paid := (Nat.mul_le_mul_left (2*D) (Nat.mul_le_mul_left (B i) pr)).trans
        (scale i (by omega))
      have total := Nat.mul_le_mul_left (2*D) ha
      rw [Nat.mul_add] at total
      rw [Nat.succ_mul i K]
      omega

#print axioms Reversal.reverseBound
#print axioms Reversal.budget
end Reversal
