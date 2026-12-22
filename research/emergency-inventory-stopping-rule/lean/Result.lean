import Values

namespace Inventory

/-- Inequality (22), with attained minima. -/
def Stop (S : ℕ) : Prop :=
  ∃ c d, Best S c ∧ Best (S+1) d ∧ c ≤ d

def First (S : ℕ) : Prop :=
  0 < S ∧ Stop S ∧ ∀ n, 0 < n → n < S → ¬ Stop n

def Global (S : ℕ) : Prop :=
  ∃ c, Feasible S c ∧ ∀ n u, Feasible n u → c ≤ u

theorem no_stop {S : ℕ} {c d : ℚ} (a : Best S c) (b : Best (S+1) d)
    (lt : d < c) : ¬ Stop S := by
  rintro ⟨x,y,hx,hy,hxy⟩
  exact lt.not_ge ((a.2 x hx.1).trans (hxy.trans (hy.2 d b.1)))

theorem first_five : First 5 := by
  refine ⟨by decide,⟨v5,v6,best5,best6,lt5_6.le⟩,?_⟩
  intro n hn hn'
  have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · exact no_stop best1 best2 lt2_1
  · exact no_stop best2 best3 lt3_2
  · exact no_stop best3 best4 lt4_3
  · exact no_stop best4 best5 lt5_4

theorem counterexample : First 5 ∧ ¬ Global 5 := by
  refine ⟨first_five, ?_⟩
  rintro ⟨u,hu,hmin⟩
  exact lt11_5.not_ge ((best5.2 u hu).trans (hmin 11 _ feas11))

theorem conjecture_false : ¬ (∀ S, First S → Global S) :=
  fun h => counterexample.2 (h 5 counterexample.1)

#print axioms counterexample
#print axioms conjecture_false
