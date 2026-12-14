import ExampleProperties
import ExamplePropertiesTwo
import Structure
namespace OMA.A198014Work
open OMA.S_oeis_a198014

def firstClass : Classes (boundary 1) := Quot.mk _ ⟨patchOne,isPatchOne⟩
def secondClass : Classes (boundary 1) := Quot.mk _ ⟨patchTwo,isPatchTwo⟩

theorem firstClass_ne_secondClass : firstClass ≠ secondClass := by
  intro hh
  have hc := congrArg (classSize (boundary 1)) hh
  have h40 : classSize (boundary 1) firstClass = 40 := rfl
  have h46 : classSize (boundary 1) secondClass = 46 := rfl
  omega

instance first_classes_nontrivial : Nontrivial (Classes (boundary 1)) :=
  ⟨⟨firstClass,secondClass,firstClass_ne_secondClass⟩⟩

theorem first_count_lower_bound [Finite (Classes (boundary 1))] :
    2 ≤ Nat.card (Classes (boundary 1)) := by
  let f : Fin 2 → Classes (boundary 1) := fun i => if i=0 then firstClass else secondClass
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f,firstClass_ne_secondClass,Ne.symm firstClass_ne_secondClass]
  simpa using Nat.card_le_card_of_injective f hf

end OMA.A198014Work
