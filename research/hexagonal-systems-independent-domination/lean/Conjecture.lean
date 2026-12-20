import Lattice

namespace Hex

def ConjectureTwo : Prop :=
  ∀ (n : Nat) (H : Graph n), Catacondensed H →
    (¬ Induced H hOne ∧ ¬ Induced H hTwo ∧ ¬ Induced H bat) →
    ∀ a b, exactNumber H false a → exactNumber H true b → a = b

theorem refutation : ¬ ConjectureTwo := by
  intro claim
  have isSystem : Catacondensed fork := ⟨forkCells, forkLabels, forkGeometry⟩
  have bad : 10 = 11 := claim 34 fork isSystem eight.1 10 11 eight.2.1 eight.2.2
  exact (by decide : (10:Nat) ≠ 11) bad

theorem certificates :
    ¬ ConjectureTwo ∧
    (treeOrder forkCells ∧ realizes fork forkCells forkLabels) ∧
    (treeOrder exampleGCells ∧ realizes exampleG exampleGCells exampleGLabels) ∧
    (treeOrder hOneCells ∧ realizes hOne hOneCells hOneLabels) ∧
    (treeOrder hTwoCells ∧ realizes hTwo hTwoCells hTwoLabels) ∧
    (treeOrder batCells ∧ realizes bat batCells batLabels) :=
  ⟨refutation, forkGeometry, exampleGGeometry, hOneGeometry, hTwoGeometry, batGeometry⟩

#print axioms refutation
#print axioms certificates

end Hex
