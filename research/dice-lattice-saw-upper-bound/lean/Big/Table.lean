import Moves
import Big.Data0
import Big.Data1
import Big.Data2
import Big.Data3
import Big.Data4
import Big.Data5
import Big.Data6
import Big.Data7
import Big.Data8
import Big.Data9
import Big.Data10
import Big.Data11
import Big.Data12
import Big.Data13
import Big.Data14
import Big.Data15
import Big.Data16
import Big.Data17
import Big.Data18
import Big.Data19
import Big.Data20
import Big.Data21
import Big.Data22
import Big.Data23
import Big.Data24
import Big.Data25
import Big.Data26
import Big.Data27
import Big.Data28
import Big.Data29
import Big.Data30
import Big.Data31
namespace Dice.Big
noncomputable def table : Tree :=
  .node
  (.node
   (.node
    (.node
     (.node
      (u0)
      (u16))
     (.node
      (u8)
      (u24)))
    (.node
     (.node
      (u4)
      (u20))
     (.node
      (u12)
      (u28))))
   (.node
    (.node
     (.node
      (u2)
      (u18))
     (.node
      (u10)
      (u26)))
    (.node
     (.node
      (u6)
      (u22))
     (.node
      (u14)
      (u30)))))
  (.node
   (.node
    (.node
     (.node
      (u1)
      (u17))
     (.node
      (u9)
      (u25)))
    (.node
     (.node
      (u5)
      (u21))
     (.node
      (u13)
      (u29))))
   (.node
    (.node
     (.node
      (u3)
      (u19))
     (.node
      (u11)
      (u27)))
    (.node
     (.node
      (u7)
      (u23))
     (.node
      (u15)
      (u31)))))
def p : Nat := 2794375 ^ 2 - 1
def q : Nat := 10^12

def Seg (a b : Nat) : Prop :=
  ∀ i, a ≤ i → i < b → valid moves table 48000 p q i

theorem joinSeg {a b c : Nat} (l : Seg a b) (r : Seg b c) : Seg a c := by
  intro i lo hi
  by_cases h : i < b
  · exact l i lo h
  · exact r i (by omega) hi

theorem singleSeg {a : Nat} (h : block moves table 48000 p q a 250) : Seg a (a+250) :=
  fun _ lo hi => of_block h lo hi

end Dice.Big
