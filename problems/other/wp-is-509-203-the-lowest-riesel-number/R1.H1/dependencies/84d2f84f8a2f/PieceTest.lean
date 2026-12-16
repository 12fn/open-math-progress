import PieceCount
import Solo67_6
import Solo67_7
namespace RieselBatch
def testPieces : List (List Piece) :=
  [[],[(295680,55*896,scaled 114487 2198389 (atIndex mm67_6 0),scaled 114487 2198389 (atIndex mm67_6 55)),
    (344960,55*896,scaled 114487 2198389 (atIndex mm67_7 0),scaled 114487 2198389 (atIndex mm67_7 55))]]
def testInput : List TaskRow := [(110413,1591999,0,0,0),(114487,2198389,0,49280,0)]
set_option maxHeartbeats 0 in
theorem testLinks : Linked testInput testPieces :=
  ⟨True.intro,⟨ordered_cons (p:=295680) segment67_6 (by decide +kernel)
      (ordered_cons (p:=344960) segment67_7 (by decide +kernel) True.intro),True.intro⟩⟩
example : gapCount testInput testPieces = prefixRemainder testInput - 98560 := by decide +kernel
end RieselBatch
#print axioms RieselBatch.testLinks
