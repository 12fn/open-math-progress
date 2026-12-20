import Theorem
import ExtraTable
namespace HexTree

def forks : Tree → Nat
  | .tip => 0
  | .one _ t => forks t
  | .fork l r => forks l + forks r + 1

theorem extraOne : ∀ z a b,
    8 * (I.compact.one z b).2 + q (G.compact.one z a).1 (I.compact.one z b).1 ≤
    8 * (G.compact.one z a).2 + q a b + 2 := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem extraFork : ∀ a b c d,
    8 * (I.compact.fork b d).2 + 3 +
      q (G.compact.fork a c).1 (I.compact.fork b d).1 ≤
    8 * (G.compact.fork a c).2 + q a b + q c d + 2 := by decide +kernel

theorem extra (t : Tree) :
    8 * (run I.compact t).2 + 3 * forks t + q (run G.compact t).1 (run I.compact t).1 ≤
    8 * (run G.compact t).2 + 2 * t.size := by
  induction t with
  | tip => decide +kernel
  | one z t ih =>
    have h := extraOne z (run G.compact t).1 (run I.compact t).1
    simp only [run,Tree.size,forks]
    omega
  | fork l r hl hr =>
    have h := extraFork (run G.compact l).1 (run I.compact l).1
      (run G.compact r).1 (run I.compact r).1
    simp only [run,Tree.size,forks]
    omega

-- The root is a leaf with its free edge opposite the child.
theorem cap (t : Tree) :
    G.value (.one 1 t) = (run G.compact t).2 + 3 ∧
    I.value (.one 1 t) = (run I.compact t).2 + 3 := by
  have g : ∀ a, (G.compact.one 1 a).2 + G.finalCost (G.compact.one 1 a).1 = 3 := by
    decide +kernel
  have j : ∀ a, (I.compact.one 1 a).2 + I.finalCost (I.compact.one 1 a).1 = 3 := by
    decide +kernel
  simp [System.value, run, Nat.add_assoc, g, j]

open Drawing
theorem branchBound {V : Type} [Fintype V] {A : V → V → Prop} {t : Tree}
    (R : Realizes (.one 1 t) A) :
    ∃ g j, GraphNumber A false g ∧ GraphNumber A true j ∧
      8*j + 3*forks t ≤ 8*g + 2*t.size := by
  refine ⟨_,_,graphExact R (exactNumber ordinary _),graphExact R (exactNumber independent _),?_⟩
  rw [(cap t).1,(cap t).2]
  have h := extra t
  omega

def arm (s : Bool) (t : Tree) := if s then Tree.fork .tip t else Tree.fork t .tip

def cluster (s : Bool) (t : Tree) :=
  Tree.one 1 (arm s (.one 1 (.one 1 (arm s t))))

def comb : Bool → Nat → Tree
  | _, 0 => .tip
  | s, r+1 => cluster s (comb (!s) r)

theorem combValues (s : Bool) (r : Nat) :
    (comb s r).size = 7*r+1 ∧ forks (comb s r) = 2*r ∧
    run G.compact (comb s r) = (if r=0 then 0 else if s then 2 else 1,8*r) ∧
    run I.compact (comb s r) = (0,9*r) := by
  induction r generalizing s with
  | zero => cases s <;> exact ⟨rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨sz,b,g,j⟩ := ih (!s)
    rw [comb]
    refine ⟨?_,?_,?_,?_⟩
    · cases s <;> simp only [cluster,arm,Tree.size,sz,Bool.false_eq_true,↓reduceIte] <;> omega
    · cases s <;> simp only [cluster,arm,forks,b,Bool.false_eq_true,↓reduceIte] <;> omega
    · cases s <;> simp only [cluster,arm,run,g,Bool.false_eq_true,↓reduceIte,Nat.mul_succ,
        Nat.zero_add,Nat.add_zero] <;> cases n <;> rfl
    · cases s <;> simp only [cluster,arm,run,j,Bool.false_eq_true,↓reduceIte,Nat.mul_succ,
        Nat.zero_add,Nat.add_zero] <;> rfl

theorem graphComb {V : Type} [Fintype V] {A : V → V → Prop} {s r}
    (R : Realizes (comb s r) A) :
    (comb s r).size = 7*r+1 ∧ forks (comb s r) = 2*r ∧
    GraphNumber A false (8*r+2) ∧ GraphNumber A true (9*r+2) := by
  obtain ⟨sz,b,g,j⟩ := combValues s r
  have eg : G.value (comb s r) = 8*r+2 := by
    unfold System.value
    rw [g]
    cases r <;> cases s <;> rfl
  have ej : I.value (comb s r) = 9*r+2 := by
    unfold System.value
    rw [j]
    rfl
  rw [← eg,← ej]
  exact ⟨sz,b,graphExact R (exactNumber ordinary _),graphExact R (exactNumber independent _)⟩

#print axioms HexTree.branchBound
#print axioms HexTree.graphComb
end HexTree
