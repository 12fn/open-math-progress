import Rows
import GHZ
import Contractions
namespace Bell
noncomputable section

universe u

-- Normalization, upper bound for arbitrary commuting sites, and explicit qubit family.
def Exact (n : ℕ) (s : ℝ) : Prop :=
  (∀ (A : Type u) [CStarAlgebra A] (X : Fin 4 → ℕ → A),
    (∀ i j, j < 2 → IsSelfAdjoint (X i j) ∧ ‖X i j‖ ≤ 1) →
    (∀ i k, i ≠ k → ∀ j l, j < 2 → l < 2 → Commute (X i j) (X k l)) →
    ‖op (table n) X‖ / 16 ≤ s) ∧
  ∃ (Y : Fin 4 → ℂ) (t : ℂ), (∀ i, ‖Y i‖ = 1) ∧ ‖t‖ = 1 ∧
    (∀ i j, star (acts Y i j) = acts Y i j ∧ acts Y i j * acts Y i j = 1) ∧
    ghz (table n) (acts Y) t = ↑s

def Solved (n : ℕ) (I : Set ℝ) (f a b : ℝ → ℝ) : Prop :=
  (∃ r ∈ I, f r = 0) ∧ ∀ r ∈ I, f r = 0 → Exact.{u} n (score a b r)

lemma finish {n : ℕ} {I : Set ℝ} {f a b : ℝ → ℝ} (c : Certified n I f a b) :
    Solved.{u} n I f a b := by
  refine ⟨c.1,fun r hr e => ?_⟩
  have opt := c.2 r hr e
  exact ⟨fun _ _ => contractionBound opt, lower opt⟩

theorem allFour :
    Solved.{u} 22 I22 f22 a22 b22 ∧ Solved.{u} 279 I279 f279 a279 b22 ∧
    Solved.{u} 319 I319 f319 a319 b319 ∧ Solved.{u} 360 I360 f360 a360 b360 :=
  ⟨finish row22,finish row279,finish row319,finish row360⟩

#print axioms allFour
end
end Bell
