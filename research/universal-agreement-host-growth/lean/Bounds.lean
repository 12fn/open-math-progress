import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Hosts
open Finset

/-- The two successive grafts of §3.3, allowing the singleton case at
any budget. A child gives simultaneous majorants r,a for the blocks. -/
inductive Opponent (F J B : ℕ) : ℕ → ℕ → ℕ → Prop where
  | leaf (j) : Opponent F J B j 1 1
  | graft {j r a gr ga R A} :
      Opponent F J B j r a →
      gr ≤ J * r → ga ≤ a + (J-1) * r →
      R ≤ F * gr → A ≤ ga + (B-1) * gr →
      Opponent F J B (j+1) R A

theorem cost {F J B j R A : ℕ} (hf : 1 ≤ F) (hj : 1 ≤ J) (hb : 1 ≤ B)
    (c : Opponent F J B j R A) :
    R ≤ (F*J)^j ∧ A ≤ 1 + B*J * ∑ i ∈ range j, (F*J)^i := by
  induction c with
  | leaf j =>
    exact ⟨Nat.one_le_pow j _ (by nlinarith), Nat.le_add_right _ _⟩
  | @graft j r a gr ga R A _ hgr hga hR hA ih =>
    have slope : (J-1)*r + (B-1)*(J*r) ≤ B*J*r := by
      calc
        _ ≤ J*r + (B-1)*(J*r) := by gcongr; omega
        _ = (1+(B-1))*(J*r) := by ring
        _ = _ := by rw [show 1+(B-1)=B by omega]; ring
    constructor
    · rw [pow_succ']
      exact hR.trans ((Nat.mul_le_mul_left F hgr).trans
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ ih.1))
    · rw [sum_range_succ, Nat.mul_add, ← Nat.add_assoc]
      apply hA.trans
      calc
        _ ≤ (a + (J-1)*r) + (B-1)*(J*r) :=
          Nat.add_le_add hga (Nat.mul_le_mul_left _ hgr)
        _ = a + ((J-1)*r + (B-1)*(J*r)) := Nat.add_assoc _ _ _
        _ ≤ _ := Nat.add_le_add ih.2 (slope.trans (Nat.mul_le_mul_left _ ih.1))

/-- Abstract density steps for (6). A join takes a nonempty family of
rooted scores and a bound on their sum. -/
inductive Growth (b : ℕ) : ℕ → ℕ → ℕ → Prop where
  | leaf (h) : Growth b 0 h 1
  | denser {d h s r} : Growth b d h s → s ≤ r → Growth b (d+1) (h+1) r
  | join {d h r} (I : Finset ℕ) (f : ℕ → ℕ) :
      b^9 ≤ I.card → (∀ i ∈ I, Growth b d (h+8) (f i)) →
      (∑ i ∈ I, f i) ≤ r → Growth b (d+1) h r

theorem density {b d h r : ℕ} (hb : 1 ≤ b) (s : Growth b d h r) :
    b^d ≤ b^h * r := by
  induction s with
  | leaf h => simpa using Nat.one_le_pow h b hb
  | @denser d h s r _ le ih =>
    rw [pow_succ, pow_succ]
    calc
      _ ≤ (b^h * r) * b := Nat.mul_le_mul_right _ (ih.trans (Nat.mul_le_mul_left _ le))
      _ = _ := by ring
  | @join d h r I f size _ le ih =>
    have step : b^9 * b^d ≤ b^(h+8) * r := by
      calc
        _ ≤ I.card * b^d := Nat.mul_le_mul_right _ size
        _ = ∑ _i ∈ I, b^d := by rw [sum_const]; rfl
        _ ≤ ∑ i ∈ I, b^(h+8) * f i := sum_le_sum ih
        _ = b^(h+8) * ∑ i ∈ I, f i := by rw [Finset.mul_sum]
        _ ≤ _ := Nat.mul_le_mul_left _ le
    apply Nat.le_of_mul_le_mul_left _ (show 0 < b^8 from Nat.pow_pos hb)
    calc
      _ = b^9 * b^d := by rw [pow_succ]; ring
      _ ≤ _ := step
      _ = _ := by rw [pow_add]; ring

theorem full {b d r K : ℕ} (hb : 1 ≤ b) (depth : K ≤ b^d)
    (s : Growth b d 0 r) : K ≤ r := by
  simpa using depth.trans (density hb s)

#print axioms Hosts.cost
#print axioms Hosts.density
#print axioms Hosts.full
end Hosts
