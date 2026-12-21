import G1_2
import G2_6
import G1_6
import G2_10

namespace Fullerene

def SumAt (D : Nat → Nat → Nat) (i k h l : Nat) : Prop :=
  D (i+h) (k*i+l*h) = D i (k*i) + D h (l*h) + 1

-- Even if all other entries of the table are arbitrary, the four indicated
-- sums at first index n cannot all hold. No assumption on large graphs.
theorem forced (D : Nat → Nat → Nat)
    (known : ∀ i j d, (i,j) ∈ [(1,2),(2,6),(1,6),(2,10)] →
      Diameter (goldberg i j) d → D i j = d) (n : Nat) (hn : 3 ≤ n) :
    ¬ (SumAt D 1 2 (n-1) 4 ∧ SumAt D 2 3 (n-2) 4 ∧
       SumAt D 1 6 (n-1) 4 ∧ SumAt D 2 5 (n-2) 4) := by
  have h₁ := known 1 2 14 (by decide) G1_2.result
  have h₂ := known 2 6 39 (by decide) G2_6.result
  have h₃ := known 1 6 37 (by decide) G1_6.result
  have h₄ := known 2 10 63 (by decide) G2_10.result
  rintro ⟨a,b,c,d⟩
  unfold SumAt at a b c d
  rw [show 1+(n-1) = 2+(n-2) by omega,
      show 2*1+4*(n-1) = 3*2+4*(n-2) by omega] at a
  rw [show 1+(n-1) = 2+(n-2) by omega,
      show 6*1+4*(n-1) = 5*2+4*(n-2) by omega] at c
  simp only [Nat.reduceMul, h₁, h₂, h₃, h₄] at a b c d
  omega
end Fullerene
#print axioms Fullerene.forced
