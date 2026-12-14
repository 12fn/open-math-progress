import Chirality
import CountReduction
namespace OMA.A198014Work
open OMA.S_oeis_a198014

def firstOriented : OrientedClasses (boundary 1) := Quotient.mk _ ⟨patchOne,isPatchOne⟩
def secondOriented : OrientedClasses (boundary 1) := Quotient.mk _ ⟨patchTwo,isPatchTwo⟩

theorem firstOriented_chiral : firstOriented ≠ reflectClass (boundary 1) firstOriented := by
  intro hh
  exact patchOne_chiral (Quotient.exact hh)

theorem firstOriented_ne_second : firstOriented ≠ secondOriented := by
  intro hh
  exact firstClass_ne_secondClass (congrArg (forgetOrientation (boundary 1)) hh)

theorem reflectedFirst_ne_second : reflectClass (boundary 1) firstOriented ≠ secondOriented := by
  intro hh
  have hh' := congrArg (forgetOrientation (boundary 1)) hh
  rw [forgetOrientation_reflect] at hh'
  exact firstClass_ne_secondClass hh'

theorem secondOriented_fixed : reflectClass (boundary 1) secondOriented=secondOriented :=
  Quotient.sound patchTwo_symmetric.symm

theorem first_oriented_count_lower_bound [Finite (OrientedClasses (boundary 1))] :
    3 ≤ Nat.card (OrientedClasses (boundary 1)) := by
  let f : Fin 3 → OrientedClasses (boundary 1) :=
    ![firstOriented,reflectClass (boundary 1) firstOriented,secondOriented]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [f,firstOriented_chiral,Ne.symm firstOriented_chiral,
        firstOriented_ne_second,Ne.symm firstOriented_ne_second,
        reflectedFirst_ne_second,Ne.symm reflectedFirst_ne_second]
  simpa using Nat.card_le_card_of_injective f hf

theorem first_reflection_count_lower_bound [Finite (OrientedClasses (boundary 1))] :
    1 ≤ Nat.card {c : OrientedClasses (boundary 1) // reflectClass (boundary 1) c=c} := by
  letI : Nonempty {c : OrientedClasses (boundary 1) // reflectClass (boundary 1) c=c} :=
    ⟨⟨secondOriented,secondOriented_fixed⟩⟩
  exact Nat.card_pos

end OMA.A198014Work
