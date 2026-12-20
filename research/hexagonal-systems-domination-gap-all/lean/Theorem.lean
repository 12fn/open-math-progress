import Checks
import Graph
namespace HexTree

theorem determined (t : Tree) :
    Exact t false (G.value t) ∧ Exact t true (I.value t) ∧
    7 * I.value t + 1 ≤ 7 * G.value t + t.size :=
  ⟨exactNumber ordinary t, exactNumber independent t, global prices t⟩

theorem unique {t i a b} (ha : Exact t i a) (hb : Exact t i b) : a = b := by
  obtain ⟨f,hf,rfl⟩ := ha.1
  obtain ⟨g,hg,rfl⟩ := hb.1
  exact Nat.le_antisymm (ha.2 g hg) (hb.2 f hf)

theorem upper {t : Tree} {g j : Nat} (hg : Exact t false g) (hj : Exact t true j) :
    j - g ≤ (t.size - 1) / 7 := by
  have h := determined t
  have eg := unique hg h.1
  have ej := unique hj h.2.1
  have eq := h.2.2
  omega

-- The outer S becomes the initial leaf when the tree is closed.
-- Each extra block prepends S A R S S A R to the previous turns.
def block (t : Tree) := Tree.one 1 (.one 0 (.one 2 (.one 1 (.one 1 (.one 0 (.one 2 t))))))

def line : Nat → Tree
  | 0 => .tip
  | n+1 => .one 1 (line n)

def chain (d : Nat) : Nat → Tree
  | 0 => line d
  | r+1 => block (chain d r)

theorem lineValues (d : Nat) :
    (line d).size = d + 1 ∧ run G.compact (line d) = (0,d) ∧
    run I.compact (line d) = (0,d) := by
  induction d with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    simp only [line, Tree.size, ih.1, run, ih.2.1, ih.2.2]
    exact ⟨trivial,rfl,rfl⟩

def next {α : Type} (m : Machine α) (z : Turn) (a : α × Nat) : α × Nat :=
  ((m.one z a.1).1, a.2 + (m.one z a.1).2)

def cycle7 {α : Type} (m : Machine α) (a : α × Nat) : α × Nat :=
  next m 1 (next m 0 (next m 2 (next m 1 (next m 1 (next m 0 (next m 2 a))))))

theorem addBlock {α : Type} (m : Machine α) (t : Tree) :
    run m (block t) = cycle7 m (run m t) := by
  simp only [block, run, cycle7, next]

theorem cycleCost {α : Type} (m : Machine α) (a : α) (h : Nat) :
    cycle7 m (a,h) = ((cycle7 m (a,0)).1,h + (cycle7 m (a,0)).2) := by
  simp only [cycle7,next,Nat.zero_add,Nat.add_assoc]

theorem gblock : cycle7 G.compact (0,0) = (2,8) ∧ cycle7 G.compact (2,0) = (2,8) := by
  decide +kernel

theorem iblock : cycle7 I.compact (0,0) = (0,9) := by
  decide +kernel

theorem chainValues (d r : Nat) :
    (chain d r).size = d + 7*r + 1 ∧
    run G.compact (chain d r) = (if r = 0 then 0 else 2, d + 8*r) ∧
    run I.compact (chain d r) = (0,d + 9*r) := by
  induction r with
  | zero => simpa only [chain, Nat.mul_zero, Nat.add_zero, ↓reduceIte] using lineValues d
  | succ n ih =>
    rw [chain]
    refine ⟨?_,?_,?_⟩
    · simp only [block, Tree.size, ih.1]
      omega
    · rw [addBlock, ih.2.1, cycleCost]
      cases n <;> simp [gblock.1, gblock.2, Nat.mul_succ, Nat.add_assoc]
    · rw [addBlock, ih.2.2, cycleCost, iblock]
      simp [Nat.mul_succ, Nat.add_assoc]

theorem attain (d r : Nat) :
    (chain d r).size = d + 7*r + 1 ∧ Exact (chain d r) false (d + 8*r + 2) ∧
    Exact (chain d r) true (d + 9*r + 2) := by
  have h := chainValues d r
  have e := determined (chain d r)
  have eg : G.value (chain d r) = d + 8*r + 2 := by
    unfold System.value
    rw [h.2.1]
    cases r <;> rfl
  have ej : I.value (chain d r) = d + 9*r + 2 := by
    unfold System.value
    rw [h.2.2]
    rfl
  rw [eg,ej] at e
  exact ⟨h.1,e.1,e.2.1⟩

theorem sharp (n : Nat) (hn : 1 ≤ n) :
    (∀ t : Tree, t.size = n → ∀ g j, Exact t false g → Exact t true j →
      j - g ≤ (n-1)/7) ∧
    (∃ t : Tree, t.size = n ∧ ∃ g j, Exact t false g ∧ Exact t true j ∧
      j - g = (n-1)/7) := by
  constructor
  · rintro t rfl g j hg hj
    exact upper hg hj
  · obtain ⟨sz,hg,hj⟩ := attain ((n-1)%7) ((n-1)/7)
    exact ⟨_,by omega,_,_,hg,hj,by omega⟩

open Drawing

theorem graphBound {V : Type} [Fintype V] {A : V → V → Prop} {t : Tree}
    (R : Realizes t A) :
    ∃ g j, GraphNumber A false g ∧ GraphNumber A true j ∧ 7*j + 1 ≤ 7*g + t.size :=
  ⟨_,_,graphExact R (exactNumber ordinary t),graphExact R (exactNumber independent t),
   global prices t⟩

theorem graphChain {V : Type} [Fintype V] {A : V → V → Prop} {d r : Nat}
    (R : Realizes (chain d r) A) :
    (chain d r).size = d + 7*r + 1 ∧
    GraphNumber A false (d + 8*r + 2) ∧ GraphNumber A true (d + 9*r + 2) :=
  ⟨(attain d r).1, graphExact R (attain d r).2.1, graphExact R (attain d r).2.2⟩

#print axioms HexTree.sharp
#print axioms HexTree.graphBound
#print axioms HexTree.graphChain
end HexTree
