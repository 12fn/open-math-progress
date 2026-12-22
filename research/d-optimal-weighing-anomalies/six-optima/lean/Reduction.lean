import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
open Finset
namespace Weighing
variable {V : Type} [Fintype V] (E : V → V → Prop) [DecidableRel E]

def weight (x v : V) : ℕ := if E x v then 1 else 0
def degree (x : V) : ℕ := ∑ v, weight E x v
def shares (a x : V) : Prop := ∃ z, E a z ∧ E x z

variable (sym : ∀ {x y}, E x y → E y x)
  (tf : ∀ {x y z}, E x y → E y z → E z x → False)
  (high : ∀ x, 2 * Fintype.card V < 5 * degree E x)

omit [Fintype V] in
include sym tf in
lemma pair {x y : V} (h : E x y) (v : V) : weight E x v + weight E y v ≤ 1 := by
  unfold weight
  split
  · rename_i hx
    split
    · rename_i hy
      exact (tf h hy (sym hx)).elim
    · decide
  · split <;> decide

omit [Fintype V] in
lemma separate {x y : V} (h : ¬shares E x y) (v : V) :
    weight E x v + weight E y v ≤ 1 := by
  unfold weight
  split
  · rename_i hx
    split
    · rename_i hy
      exact (h ⟨v,hx,hy⟩).elim
    · decide
  · split <;> decide

include sym tf high in
lemma noFive {a b c d e : V} (ab : E a b) (bc : E b c) (cd : E c d)
    (de : E d e) (ea : E e a) : False := by
  have H : degree E a + degree E b + degree E c + degree E d + degree E e ≤
      ∑ _ : V, (2 : ℕ) := by
    unfold degree
    simp only [← sum_add_distrib]
    apply sum_le_sum
    intro v _
    have p := pair E sym tf ab v
    have q := pair E sym tf bc v
    have r := pair E sym tf cd v
    have s := pair E sym tf de v
    have t := pair E sym tf ea v
    omega
  simp at H
  have ha := high a
  have hb := high b
  have hc := high c
  have hd := high d
  have he := high e
  omega

include sym tf high in
lemma covers {a b : V} (ab : E a b) (x : V) : shares E a x ∨ shares E b x := by
  by_contra h
  have H : degree E a + degree E b + degree E x ≤ ∑ _ : V, (1 : ℕ) := by
    unfold degree
    simp only [← sum_add_distrib]
    apply sum_le_sum
    intro v _
    have p := pair E sym tf ab v
    have q := separate E (x:=a) (y:=x) (fun t => h (.inl t)) v
    have r := separate E (x:=b) (y:=x) (fun t => h (.inr t)) v
    omega
  simp at H
  have ha := high a
  have hb := high b
  have hx := high x
  omega

include sym tf high in
lemma independent {a x y : V} (edge : E x y) (hx : shares E a x) (hy : shares E a y) : False := by
  obtain ⟨u,au,xu⟩ := hx
  obtain ⟨v,av,yv⟩ := hy
  exact noFive E sym tf high au (sym xu) edge yv (sym av)

include sym tf high in
theorem bipartite : ∃ S : V → Prop, ∀ x y, E x y → (S x ↔ ¬ S y) := by
  by_cases h : ∃ a b, E a b
  · obtain ⟨a,b,ab⟩ := h
    refine ⟨shares E a, ?_⟩
    intro x y e
    constructor
    · exact independent E sym tf high e
    · intro hy
      exact (covers E sym tf high ab x).resolve_right fun hx =>
        independent E sym tf high e hx ((covers E sym tf high ab y).resolve_left hy)
  · exact ⟨fun _ => False, fun x y e => (h ⟨x,y,e⟩).elim⟩

#print axioms bipartite
end Weighing

namespace Weighing

-- Apply to the two Gram matrices on a common side of the bipartition.
theorem shift {R : Type} [Ring R] {A B C : R}
    (ca : Commute C A) (cb : Commute C B) (l : C*A = C*B)
    (k : ℕ) : (A+C)^k - (B+C)^k = A^k - B^k := by
  have right : ∀ i : ℕ, A^i*C = B^i*C := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, mul_assoc, ← ca.eq, ← mul_assoc, ih, mul_assoc, l,
          cb.eq, ← mul_assoc, ← pow_succ]
  have vanish : ∀ i : ℕ, ((B+C)^i - B^i) * (A-B) = 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have h : (B+C)^i.succ - B^i.succ = B*((B+C)^i - B^i) + (B+C)^i*C := by
        rw [pow_succ', pow_succ', add_mul, (cb.add_right (Commute.refl C)).pow_right i |>.eq]
        rw [mul_sub]
        abel
      rw [h, add_mul, mul_assoc, ih, mul_zero, zero_add, mul_assoc, mul_sub C,
          l, sub_self, mul_zero]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ, pow_succ]
    have h := vanish k
    have x : (A+C)^k = A^k - B^k + (B+C)^k := sub_eq_iff_eq_add.mp ih
    rw [x]
    have z : (A^k-B^k)*C = 0 := by rw [sub_mul, right, sub_self]
    calc
      _ = A^k*A - B^k*B + ((B+C)^k - B^k)*(A-B) + (A^k-B^k)*C := by noncomm_ring
      _ = _ := by rw [h,z,add_zero,add_zero]

def firstForm (p d t q : ℤ) : ℤ := 4*p^2*(t+1)*((p*t+2*d)*q)^2
def secondForm (p d t q : ℤ) : ℤ := 4*p*(p*t+2*d)*q

theorem eq3 (p d t q : ℤ) :
    t^2 * firstForm p d t q = 4*(t+1)*(((p*t+d)^2-d^2)*q)^2 := by
  unfold firstForm
  ring

theorem eq8 (p d t q : ℤ) :
    (t-1)*(p*(t+1)+2*d) * secondForm p d t q =
      4*(p*t+2*d)*(((p*t+d)^2-(p+d)^2)*q) := by
  unfold secondForm
  ring
#print axioms shift
#print axioms eq3
#print axioms eq8
end Weighing
