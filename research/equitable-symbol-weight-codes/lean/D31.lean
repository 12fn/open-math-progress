import Lift
import D31Data
open Lift
namespace D31

theorem optimal31 : IsGreatest {m | hasSize 31 154 4 m} 155 := by
  refine ⟨lift L ?_, ?_⟩
  · simp [testAll,row0,row1,row2,row3,row4]
  · intro m hm
    obtain ⟨C,h,_⟩ := hm
    exact upperFive (q:=31) (by decide) C h
#print axioms optimal31
end D31
