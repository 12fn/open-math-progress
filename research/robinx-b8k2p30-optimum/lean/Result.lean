import Case0000
import Case0001
import Case0010
import Case0011
import Case0100
import Case0101
import Case0110
import Case0111
import Case1000
import Case1001
import Case1010
import Case1011
import Case1100
import Case1101
import Case1110
import Case1111
import Upper
namespace B8

theorem complete (i j k l : Bool) : ∃ book, launch i j k l book = true := by
  cases i <;> cases j <;> cases k <;> cases l
  · exact done0000
  · exact done0001
  · exact done0010
  · exact done0011
  · exact done0100
  · exact done0101
  · exact done0110
  · exact done0111
  · exact done1000
  · exact done1001
  · exact done1010
  · exact done1011
  · exact done1100
  · exact done1101
  · exact done1110
  · exact done1111

theorem optimum :
    (∃ r g, valid r g ∧ score r g = 10) ∧
    (∀ r g, valid r g → 10 ≤ score r g) :=
  ⟨⟨witness, games, upper⟩, lower complete⟩

#print axioms B8.optimum
end B8
