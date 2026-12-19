import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Dedup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Schur

def Hit (relaxed : Bool) (k l n : ℕ) (c : ℕ → Bool) : Prop :=
  ∃ xs : List ℕ, xs.length = k ∧
    (if relaxed then l ≤ xs.toFinset.card else xs.toFinset.card = l) ∧
    xs.sum ≤ n ∧ ∀ x ∈ xs, 0 < x ∧ c x = c xs.sum

def Forces (relaxed : Bool) (k l n : ℕ) := ∀ c, Hit relaxed k l n c

def C (l : ℕ) := l * (l-1) / 2
def A (k l : ℕ) := k + C l
def N (k l : ℕ) := k * A k l + C l + (A k l - l)
def Y (k l s : ℕ) := (l-s)*(A k l+k*s) + C (s+1) + (k-l) + C (l-s)

theorem weaken {k l n : ℕ} (h : Forces false k l n) (b : Bool) : Forces b k l n := by
  intro c
  obtain ⟨xs,hl,hc,hr⟩ := h c
  exact ⟨xs,hl,by cases b <;> simp_all,hr⟩

end Schur
