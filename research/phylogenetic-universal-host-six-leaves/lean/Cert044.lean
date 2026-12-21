import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part880 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part880 : Found part880 :=
  batch [
(f (f (l 12) (f (l 13) (l 0))) (f (f (f (f (f (f (l 7) (f (l 10) (l 17))) (f (l 11) (f (f (l 15) (f (l 9) (l 4))) (f (f (l 1) (l 2)) (l 6))))) (l 16)) (l 8)) (f (l 3) (l 14))) (l 5))),
(f (f (l 17) (f (l 4) (f (l 12) (f (l 10) (f (l 14) (l 1)))))) (f (f (l 7) (f (f (l 8) (f (f (l 13) (f (f (l 15) (f (f (l 11) (l 0)) (l 5))) (l 3))) (l 16))) (l 6))) (f (l 2) (l 9)))),
(f (f (f (l 11) (f (l 12) (l 4))) (f (f (f (l 13) (l 8)) (f (f (f (l 14) (l 0)) (l 9)) (l 3))) (l 17))) (f (f (f (l 15) (l 5)) (f (l 6) (f (f (l 10) (l 2)) (l 1)))) (f (l 16) (l 7)))),
(f (l 5) (f (f (f (l 0) (f (l 10) (l 4))) (f (l 15) (l 8))) (f (f (f (l 6) (f (l 12) (l 11))) (f (f (l 7) (f (f (l 13) (l 2)) (f (l 3) (f (l 9) (f (l 1) (l 14)))))) (l 16))) (l 17))))] (by decide +kernel)
def part884 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))]
theorem ok_part884 : Found part884 :=
  batch [
(f (f (l 16) (l 5)) (f (f (f (l 2) (f (l 6) (l 9))) (l 13)) (f (f (f (l 17) (f (l 3) (f (f (f (l 10) (l 0)) (l 7)) (l 14)))) (f (f (f (f (l 1) (l 12)) (l 11)) (l 8)) (l 4))) (l 15)))),
(f (f (f (l 16) (f (f (f (l 13) (l 3)) (f (f (l 8) (f (l 1) (f (l 10) (l 2)))) (l 15))) (l 12))) (f (l 6) (l 11))) (f (f (l 7) (f (f (l 0) (f (l 4) (l 9))) (l 17))) (f (l 5) (l 14)))),
(f (l 12) (f (f (l 14) (f (f (f (f (l 9) (l 4)) (l 0)) (l 16)) (f (f (f (l 10) (f (f (f (l 3) (f (f (l 1) (f (l 2) (l 13))) (l 5))) (f (l 11) (l 17))) (l 15))) (l 8)) (l 6)))) (l 7))),
(f (l 10) (f (f (l 7) (f (f (f (f (f (l 0) (f (l 14) (l 5))) (l 9)) (l 17)) (f (l 12) (f (l 15) (l 4)))) (f (l 16) (l 8)))) (f (f (l 13) (f (l 11) (l 6))) (f (l 2) (f (l 3) (l 1))))))] (by decide +kernel)
def part888 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part888 : Found part888 :=
  batch [
(f (f (f (l 0) (f (l 10) (l 2))) (l 14)) (f (f (l 5) (l 17)) (f (f (l 7) (f (f (l 15) (l 12)) (f (f (f (f (f (l 1) (f (l 13) (l 4))) (l 6)) (l 9)) (l 11)) (f (l 8) (l 16))))) (l 3)))),
(f (f (f (f (f (l 0) (f (l 16) (l 2))) (l 6)) (f (l 12) (l 4))) (f (f (l 14) (l 8)) (l 9))) (f (f (f (f (l 17) (f (l 11) (l 3))) (l 7)) (f (l 13) (l 5))) (f (l 15) (f (l 1) (l 10))))),
(f (f (f (l 7) (f (f (f (f (f (l 1) (l 14)) (l 3)) (f (l 2) (l 9))) (l 17)) (l 15))) (l 6)) (f (f (l 16) (f (l 11) (l 5))) (f (f (f (l 8) (l 13)) (f (l 0) (f (l 12) (l 4)))) (l 10)))),
(f (f (f (f (f (l 9) (f (l 16) (l 1))) (l 8)) (f (l 13) (l 3))) (f (l 2) (l 12))) (f (f (l 14) (l 6)) (f (f (l 7) (l 17)) (f (f (f (l 5) (f (l 10) (f (l 11) (l 0)))) (l 4)) (l 15)))))] (by decide +kernel)
def part892 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part892 : Found part892 :=
  batch [
(f (f (l 10) (l 13)) (f (l 11) (f (f (f (f (l 7) (f (f (l 14) (f (f (l 17) (l 5)) (f (l 1) (f (l 2) (l 9))))) (l 12))) (f (f (l 15) (f (l 0) (l 4))) (l 6))) (f (l 16) (l 3))) (l 8)))),
(f (f (f (f (l 2) (l 14)) (l 10)) (f (f (f (l 15) (f (f (l 1) (l 11)) (l 9))) (l 6)) (l 4))) (f (f (f (f (f (l 0) (f (l 3) (l 12))) (f (l 8) (l 17))) (f (l 5) (l 13))) (l 7)) (l 16))),
(f (f (f (f (f (f (f (l 16) (f (l 2) (l 3))) (l 13)) (f (l 7) (l 14))) (f (l 17) (f (l 9) (f (l 0) (l 11))))) (l 6)) (l 8)) (f (f (l 15) (l 4)) (f (l 5) (f (l 10) (f (l 12) (l 1)))))),
(f (l 16) (f (f (f (l 5) (l 1)) (f (f (f (l 15) (f (f (f (f (l 13) (l 8)) (f (l 0) (l 10))) (l 11)) (l 17))) (l 6)) (f (l 3) (f (l 7) (f (l 12) (f (l 9) (f (l 14) (l 2)))))))) (l 4)))] (by decide +kernel)
def part896 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part896 : Found part896 :=
  batch [
(f (l 1) (f (f (f (f (l 16) (f (f (l 14) (f (f (l 4) (l 13)) (l 10))) (l 6))) (f (l 0) (l 15))) (f (f (f (l 3) (f (f (f (l 2) (l 9)) (l 12)) (l 5))) (l 17)) (l 7))) (f (l 11) (l 8)))),
(f (l 1) (f (f (l 6) (f (l 12) (f (l 13) (f (l 7) (f (f (l 5) (f (f (l 2) (l 16)) (l 9))) (l 11)))))) (f (f (f (f (l 4) (l 17)) (f (f (l 0) (f (l 3) (l 10))) (l 8))) (l 15)) (l 14)))),
(f (f (l 5) (l 17)) (f (f (f (f (f (f (l 2) (f (l 10) (l 3))) (l 14)) (f (l 7) (l 13))) (f (l 6) (l 16))) (f (l 12) (f (f (f (l 0) (f (l 8) (l 11))) (l 4)) (l 15)))) (f (l 9) (l 1)))),
(f (l 5) (f (f (l 0) (f (f (l 4) (f (f (f (l 11) (f (l 2) (l 13))) (l 7)) (f (f (f (l 3) (l 14)) (f (f (l 12) (f (l 15) (f (f (l 6) (l 9)) (l 1)))) (l 17))) (l 8)))) (l 16))) (l 10)))] (by decide +kernel)
def cert044 := ((part880 ++ part884) ++ (part888 ++ (part892 ++ part896)))
theorem ok_cert044 : Found cert044 := (Six.append (Six.append ok_part880 ok_part884) (Six.append ok_part888 (Six.append ok_part892 ok_part896)))
end Six
