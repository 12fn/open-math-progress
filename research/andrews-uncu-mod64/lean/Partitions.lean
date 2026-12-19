import Literal
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace Literal
open Finset

/-- Positive parts ≤ cap in nonincreasing order. Every even part
    has only strictly smaller even parts after it. -/
def Valid (n cap : ℕ) (evenOnly : Bool) (l : List ℕ) : Prop :=
  l.sum = n ∧
  (∀ x ∈ l, 0 < x ∧ x ≤ cap ∧ (evenOnly = true → x % 2 = 0)) ∧
  l.Pairwise (fun x y => y ≤ x ∧ (x % 2 = 0 → y < x ∧ y % 2 = 0))

def nextCap (c : ℕ) := if c % 2 = 0 then c-1 else c
def nextEven (c : ℕ) := decide (c % 2 = 0)
def allowed (n c : ℕ) (e : Bool) := c ≤ n ∧ (e = true → c % 2 = 0)

lemma take (n c : ℕ) (e : Bool) (l : List ℕ) (hc : 0 < c) :
    Valid n c e (c :: l) ↔
    allowed n c e ∧ Valid (n-c) (nextCap c) (nextEven c) l := by
  simp only [Valid, List.sum_cons, List.pairwise_cons, List.forall_mem_cons,
    allowed, nextCap, nextEven, decide_eq_true_eq]
  constructor
  · rintro ⟨sum, ⟨⟨_, _, ok⟩, vl⟩, rel, pw⟩
    refine ⟨⟨by omega, ok⟩, by omega, ?_, pw⟩
    intro x hx
    have vx := vl x hx
    have rx := rel x hx
    split <;> omega
  · rintro ⟨⟨cle, ok⟩, sum, vl, pw⟩
    refine ⟨by omega, ⟨⟨hc, le_rfl, ok⟩, ?_⟩, ?_, pw⟩
    · intro x hx
      have vx := vl x hx
      refine ⟨vx.1, ?_, fun hh => vx.2.2 (ok hh)⟩
      split at vx <;> omega
    · intro x hx
      have vx := vl x hx
      split at vx <;> omega

lemma split_valid (n c : ℕ) (e : Bool) (l : List ℕ) (hc : 0 < c) :
    Valid n c e l ↔ Valid n (c-1) e l ∨
      (allowed n c e ∧ ∃ u, Valid (n-c) (nextCap c) (nextEven c) u ∧ c :: u = l) := by
  constructor
  · intro h
    cases l with
    | nil => exact Or.inl ⟨h.1, by simp, h.2.2⟩
    | cons x xs =>
      by_cases eq : x = c
      · subst x
        obtain ⟨ok, hv⟩ := (take n c e xs hc).mp h
        exact Or.inr ⟨ok, xs, hv, rfl⟩
      left
      refine ⟨h.1, ?_, h.2.2⟩
      have vx := h.2.1 x (by simp)
      intro y hy
      have vy := h.2.1 y hy
      refine ⟨vy.1, ?_, vy.2.2⟩
      rcases List.mem_cons.mp hy with eq' | mem
      · omega
      · have le := ((List.pairwise_cons.mp h.2.2).1 y mem).1
        omega
  · rintro (h | ⟨ok, u, hu, rfl⟩)
    · refine ⟨h.1, ?_, h.2.2⟩
      intro x hx
      have vx := h.2.1 x hx
      exact ⟨vx.1, by omega, vx.2.2⟩
    · exact (take n c e u hc).mpr ⟨ok, hu⟩

theorem enumerate (fuel n c : ℕ) (e : Bool) (h : n+c ≤ fuel) :
    ∃ S : Finset (List ℕ), (∀ l, l ∈ S ↔ Valid n c e l) ∧ S.card = count fuel n c e := by
  induction fuel generalizing n c e with
  | zero =>
    have hn : n = 0 := by omega
    have hc : c = 0 := by omega
    subst n c
    refine ⟨{[]}, ?_, by simp [count]⟩
    intro l
    cases l <;> simp [Valid]
    intros
    omega
  | succ t ih =>
    by_cases hn : n = 0
    · subst n
      refine ⟨{[]}, ?_, by simp [count]⟩
      intro l
      cases l with
      | nil => simp [Valid]
      | cons x xs =>
        simp only [mem_singleton, List.cons_ne_nil, false_iff]
        intro hv
        have pos := (hv.2.1 x (by simp)).1
        have sum := hv.1
        rw [List.sum_cons] at sum
        omega
    by_cases hz : c = 0
    · subst c
      refine ⟨∅, ?_, by simp [count, hn]⟩
      intro l
      cases l <;> simp [Valid] <;> intros <;> omega
    have hc : 0 < c := by omega
    obtain ⟨S, hs, cs⟩ := ih n (c-1) e (by omega)
    by_cases ok : allowed n c e
    · have le := ok.1
      obtain ⟨T, ht, ct⟩ := ih (n-c) (nextCap c) (nextEven c)
        (by unfold nextCap; split <;> omega)
      refine ⟨S ∪ T.image (List.cons c), ?_, ?_⟩
      · intro l
        simp only [mem_union, mem_image, hs, ht, split_valid n c e l hc, ok, true_and]
      · have dis : Disjoint S (T.image (List.cons c)) := by
          rw [Finset.disjoint_left]
          intro l hl ht'
          obtain ⟨u, _, rfl⟩ := mem_image.mp ht'
          have cl := ((hs _).mp hl).2.1 c (by simp)
          omega
        rw [card_union_of_disjoint dis, card_image_of_injective _ (fun _ _ eq =>
          (List.cons.inj eq).2), cs, ct]
        simp only [count, beq_iff_eq, if_neg hn, if_neg hz, if_neg (show ¬c > n by omega)]
        by_cases even : c%2 = 0
        · simp [nextCap, nextEven, even]
        · have he : e = false := by cases e <;> simp_all [allowed]
          simp [nextCap, nextEven, even, he]
    · refine ⟨S, ?_, ?_⟩
      · intro l
        simp only [split_valid n c e l hc, ok, false_and, or_false, hs]
      · simp only [cs, count, beq_iff_eq, if_neg hn, if_neg hz]
        by_cases gt : c > n
        · simp [gt]
        have ev : c%2 ≠ 0 := fun eq => ok ⟨by omega, fun _ => eq⟩
        have he : e = true := by cases e <;> simp_all [allowed]
        simp [gt, ev, he]

theorem literal_card (n : ℕ) :
    ∃ S : Finset (List ℕ), (∀ l, l ∈ S ↔ Valid n n false l) ∧ S.card = L n :=
  enumerate (2*n) n n false (by omega)

#print axioms literal_card

theorem literal_6_1_false :
    ¬ (∀ n k r : ℕ, 1 ≤ r → r ≤ 10 →
      L (2*11^(2*k+2)*n + 2*11^(2*k+1)*r + (11^(2*k+2)-1)/6) ≡ 0 [MOD 16]) := by
  intro h
  have bad := h 0 0 1 (by decide) (by decide)
  rw [show 2*11^(2*0+2)*0 + 2*11^(2*0+1)*1 + (11^(2*0+2)-1)/6 = 42 by decide,
      counts.2.2.2.2] at bad
  exact (by decide : ¬1768 ≡ 0 [MOD 16]) bad

theorem literal_6_2_false :
    ¬ (∀ n k p r : ℕ, Nat.Prime p → 3 < p → p % 4 = 3 → 1 ≤ r → r ≤ p-1 →
      L (2*p^(2*k+2)*n + 2*p^(2*k+1)*r + (p^(2*k+2)-1)/6) ≡ 0 [MOD 64]) := by
  intro h
  have bad := h 0 0 7 1 counterexamples.1 (by decide) (by decide) (by decide) (by decide)
  rw [show 2*7^(2*0+2)*0 + 2*7^(2*0+1)*1 + (7^(2*0+2)-1)/6 = 22 by decide,
      counts.2.2.2.1] at bad
  exact (by decide : ¬118 ≡ 0 [MOD 64]) bad

theorem literal_6_3_false :
    ¬ (∀ n k p : ℕ, Nat.Prime p → 3 < p → p % 4 = 3 →
      L (2*p^(2*k)*n + (p^(2*k)-1)/6) ≡ (p^2+3*p+3)^k * L (2*n) [MOD 64]) := by
  intro h
  have bad := h 0 1 11 counterexamples.2.1 (by decide) (by decide)
  rw [show 2*11^(2*1)*0 + (11^(2*1)-1)/6 = 20 by decide,
      counts.2.2.1, show 2*0 = 0 by decide, counts.1] at bad
  exact (by decide : ¬87 ≡ (11^2+3*11+3)^1*1 [MOD 64]) bad

#print axioms literal_6_1_false
#print axioms literal_6_2_false
#print axioms literal_6_3_false
end Literal
