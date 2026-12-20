import Exclusion
import Minimum

namespace Hex

def ordinarySet (v : Fin 38) : Bool :=
  [0,4,7,11,15,16,22,25,28,31,35].contains v

def independentSet (v : Fin 38) : Bool :=
  [0,4,6,8,12,16,18,22,25,28,31,35].contains v

theorem ordinaryOK : valid exampleG false ordinarySet ∧ weight ordinarySet = 11 := by
  unfold valid
  decide +kernel

theorem independentOK : valid exampleG true independentSet ∧ weight independentSet = 12 := by
  unfold valid
  decide +kernel

theorem counterexample :
    (¬ Contains exampleG hOne ∧ ¬ Contains exampleG hTwo ∧ ¬ Contains exampleG bat) ∧
    exactNumber exampleG false 11 ∧ exactNumber exampleG true 12 :=
  ⟨free, ⟨⟨ordinarySet, ordinaryOK⟩, lower false⟩,
    ⟨⟨independentSet, independentOK⟩, lower true⟩⟩

#print axioms counterexample
#print axioms interpretation
end Hex
