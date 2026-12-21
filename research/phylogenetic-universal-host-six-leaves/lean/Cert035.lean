import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part700 := [
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part700 : Found part700 :=
  batch [
(f (f (f (l 2) (l 14)) (l 11)) (f (f (f (f (l 5) (f (f (f (l 13) (f (f (l 9) (l 0)) (l 7))) (f (l 16) (l 3))) (l 17))) (f (l 12) (l 8))) (f (f (l 1) (f (l 4) (l 10))) (l 15))) (l 6))),
(f (l 6) (f (f (f (l 8) (f (f (f (l 5) (l 17)) (f (f (l 0) (f (l 2) (l 14))) (l 9))) (f (l 16) (l 4)))) (f (f (f (l 15) (f (l 7) (f (l 10) (l 1)))) (f (l 12) (l 13))) (l 3))) (l 11))),
(f (f (f (l 7) (l 16)) (f (f (f (l 0) (l 15)) (f (l 9) (l 6))) (f (l 4) (l 13)))) (f (f (f (f (l 17) (f (l 1) (l 10))) (l 8)) (f (l 12) (f (l 5) (f (l 14) (l 3))))) (f (l 11) (l 2)))),
(f (l 2) (f (f (f (l 12) (f (f (f (f (f (f (f (l 6) (l 11)) (l 16)) (f (f (l 13) (l 5)) (l 3))) (l 7)) (l 8)) (f (f (l 9) (f (l 15) (l 4))) (f (l 1) (l 10)))) (l 17))) (l 0)) (l 14)))] (by decide +kernel)
def part704 := [
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (l 9) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (l 9) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (l 9) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part704 : Found part704 :=
  batch [
(f (f (f (f (f (l 15) (l 2)) (f (f (f (l 6) (f (l 11) (f (l 9) (f (l 14) (l 1))))) (f (l 4) (l 17))) (l 8))) (l 3)) (l 12)) (f (f (f (l 13) (l 7)) (f (l 16) (l 0))) (f (l 5) (l 10)))),
(f (l 15) (f (f (f (f (l 3) (l 17)) (f (f (l 11) (l 5)) (l 0))) (f (f (f (f (l 8) (f (f (f (l 16) (f (l 9) (f (l 1) (l 10)))) (f (l 4) (l 13))) (l 12))) (l 6)) (l 7)) (l 14))) (l 2))),
(f (l 13) (f (l 1) (f (f (f (f (f (f (f (l 7) (l 12)) (f (l 3) (l 16))) (f (l 4) (f (l 14) (l 11)))) (f (f (f (f (l 17) (l 2)) (l 9)) (f (l 10) (l 6))) (l 5))) (l 8)) (l 15)) (l 0)))),
(f (f (f (l 17) (l 6)) (f (f (f (f (l 8) (f (f (l 0) (f (l 3) (l 10))) (l 14))) (f (l 13) (l 4))) (l 16)) (l 15))) (f (f (l 7) (f (f (l 12) (f (l 2) (l 11))) (l 5))) (f (l 1) (l 9))))] (by decide +kernel)
def part708 := [
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part708 : Found part708 :=
  batch [
(f (f (l 12) (l 2)) (f (f (f (f (f (l 15) (l 8)) (l 1)) (f (l 0) (f (f (l 5) (l 17)) (f (f (l 13) (f (l 16) (f (l 4) (f (l 7) (f (l 10) (f (l 11) (l 3))))))) (l 14))))) (l 6)) (l 9))),
(f (l 10) (f (f (f (l 4) (f (f (f (l 7) (f (l 13) (f (f (l 5) (f (f (f (f (l 2) (l 11)) (l 9)) (l 17)) (l 6))) (f (l 8) (l 14))))) (f (l 16) (f (l 1) (l 0)))) (l 3))) (l 12)) (l 15))),
(f (l 3) (f (f (f (f (l 12) (l 4)) (f (f (l 0) (f (l 8) (l 10))) (l 14))) (f (l 13) (l 6))) (f (f (l 17) (f (f (f (l 16) (f (f (l 11) (l 9)) (l 5))) (l 2)) (f (l 15) (l 7)))) (l 1)))),
(f (f (l 11) (l 6)) (f (l 9) (f (f (f (l 2) (f (l 12) (l 5))) (f (f (l 15) (f (l 3) (l 7))) (f (f (f (f (l 13) (l 4)) (f (l 16) (f (f (l 10) (l 1)) (l 0)))) (l 8)) (l 14)))) (l 17))))] (by decide +kernel)
def part712 := [
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part712 : Found part712 :=
  batch [
(f (f (f (l 8) (f (f (f (l 10) (f (l 2) (l 16))) (l 12)) (l 5))) (l 15)) (f (f (f (l 17) (f (f (f (l 0) (f (l 1) (l 9))) (l 7)) (f (l 4) (l 13)))) (l 6)) (f (f (l 3) (l 11)) (l 14)))),
(f (f (f (f (l 5) (f (f (l 1) (l 11)) (l 7))) (f (f (l 13) (f (f (l 15) (f (l 10) (f (l 3) (l 12)))) (l 6))) (l 4))) (l 16)) (f (l 2) (f (f (f (l 8) (l 9)) (f (l 0) (l 17))) (l 14)))),
(f (f (f (l 4) (f (f (f (f (l 13) (f (f (f (l 15) (l 5)) (f (l 9) (f (l 11) (l 1)))) (l 7))) (l 16)) (f (l 2) (f (l 8) (f (l 10) (l 0))))) (l 17))) (l 14)) (f (f (l 6) (l 12)) (l 3))),
(f (f (l 17) (f (f (f (l 11) (f (l 13) (f (l 2) (l 0)))) (l 7)) (l 16))) (f (f (f (l 8) (f (f (l 10) (f (l 1) (l 12))) (l 15))) (f (l 4) (l 14))) (f (l 6) (f (l 3) (f (l 9) (l 5))))))] (by decide +kernel)
def part716 := [
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part716 : Found part716 :=
  batch [
(f (f (l 17) (l 6)) (f (f (f (l 13) (f (l 7) (f (l 14) (f (l 2) (l 10))))) (f (f (l 5) (l 11)) (l 1))) (f (l 15) (f (f (l 12) (l 8)) (f (f (f (l 16) (l 4)) (f (l 0) (l 9))) (l 3)))))),
(f (l 2) (f (f (l 9) (f (l 16) (f (f (f (f (f (l 15) (f (l 1) (f (l 13) (l 8)))) (f (f (f (f (l 10) (l 3)) (l 0)) (l 17)) (f (l 5) (l 12)))) (l 6)) (l 4)) (f (l 7) (l 14))))) (l 11))),
(f (f (f (l 8) (f (l 15) (f (f (f (f (l 17) (f (l 13) (f (l 2) (f (l 11) (f (l 5) (l 14)))))) (l 7)) (f (l 16) (f (f (l 1) (f (l 12) (l 6))) (l 10)))) (l 4)))) (l 0)) (f (l 9) (l 3))),
(f (f (l 2) (f (l 16) (l 5))) (f (f (f (f (f (l 1) (f (l 4) (l 11))) (l 7)) (f (f (l 15) (f (f (f (f (l 9) (l 0)) (l 6)) (l 17)) (f (l 3) (l 13)))) (l 14))) (l 8)) (f (l 12) (l 10))))] (by decide +kernel)
def cert035 := ((part700 ++ part704) ++ (part708 ++ (part712 ++ part716)))
theorem ok_cert035 : Found cert035 := (Six.append (Six.append ok_part700 ok_part704) (Six.append ok_part708 (Six.append ok_part712 ok_part716)))
end Six
