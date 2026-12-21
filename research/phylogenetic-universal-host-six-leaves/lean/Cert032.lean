import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part640 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part640 : Found part640 :=
  batch [
(f (f (f (f (f (l 16) (f (f (f (l 15) (f (l 0) (f (l 9) (l 2)))) (l 13)) (l 7))) (l 5)) (l 3)) (l 12)) (f (f (l 6) (f (l 10) (l 17))) (f (f (l 1) (f (l 8) (l 11))) (f (l 4) (l 14))))),
(f (f (f (l 5) (f (f (l 0) (l 6)) (f (l 2) (l 14)))) (f (l 12) (f (l 13) (l 3)))) (f (f (f (f (l 8) (f (l 16) (f (l 4) (f (l 1) (l 9))))) (l 15)) (f (l 7) (f (l 17) (l 11)))) (l 10))),
(f (l 3) (f (l 10) (f (l 17) (f (f (f (f (l 16) (l 6)) (f (f (f (l 4) (l 11)) (l 1)) (l 14))) (l 15)) (f (f (l 7) (l 12)) (f (f (f (l 8) (l 13)) (f (l 0) (f (l 2) (l 9)))) (l 5))))))),
(f (l 0) (f (f (f (l 12) (l 5)) (f (l 17) (f (f (l 6) (f (l 10) (f (f (l 7) (f (f (l 16) (f (l 11) (l 2))) (f (l 13) (l 4)))) (f (l 3) (l 9))))) (f (l 15) (l 8))))) (f (l 1) (l 14))))] (by decide +kernel)
def part644 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part644 : Found part644 :=
  batch [
(f (f (f (l 1) (f (f (l 12) (f (f (l 10) (l 4)) (f (l 16) (l 3)))) (l 9))) (l 15)) (f (f (f (f (f (f (f (f (l 0) (f (l 11) (l 2))) (l 14)) (l 13)) (l 5)) (l 17)) (l 7)) (l 6)) (l 8))),
(f (l 2) (f (f (f (f (f (f (l 3) (f (l 16) (l 10))) (f (f (f (l 6) (f (f (l 0) (f (l 1) (l 13))) (l 9))) (l 4)) (f (l 12) (l 7)))) (f (l 8) (l 15))) (f (l 17) (l 5))) (l 11)) (l 14))),
(f (l 14) (f (f (f (f (f (f (f (l 5) (f (f (l 13) (l 3)) (l 10))) (l 16)) (l 4)) (f (l 8) (f (f (f (l 11) (l 1)) (l 0)) (l 15)))) (l 6)) (f (f (l 12) (l 7)) (f (l 9) (l 17)))) (l 2))),
(f (l 17) (f (f (f (f (l 16) (f (f (f (l 13) (l 2)) (l 12)) (l 6))) (l 4)) (f (f (l 14) (f (f (f (l 10) (l 5)) (l 9)) (l 1))) (f (f (l 15) (f (l 0) (f (l 3) (l 11)))) (l 8)))) (l 7)))] (by decide +kernel)
def part648 := [
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part648 : Found part648 :=
  batch [
(f (l 5) (f (f (f (l 3) (l 14)) (f (f (l 11) (f (l 16) (l 4))) (f (f (f (f (f (l 7) (f (f (l 12) (l 0)) (l 9))) (f (l 6) (l 15))) (f (l 8) (l 13))) (f (l 17) (l 2))) (l 1)))) (l 10))),
(f (l 7) (f (f (f (l 11) (f (f (f (l 2) (l 14)) (l 0)) (l 4))) (f (f (f (l 15) (f (f (l 6) (f (f (f (l 1) (l 12)) (l 9)) (l 17))) (l 5))) (f (l 16) (f (l 13) (l 3)))) (l 8))) (l 10))),
(f (f (l 16) (f (f (f (l 6) (l 11)) (f (f (f (l 9) (f (l 12) (l 0))) (f (l 2) (l 14))) (l 8))) (l 7))) (f (f (l 5) (f (l 13) (f (l 1) (l 17)))) (f (l 15) (f (l 3) (f (l 4) (l 10)))))),
(f (f (l 5) (l 11)) (f (f (l 15) (f (f (f (f (l 4) (l 13)) (f (f (f (l 3) (l 14)) (l 0)) (l 8))) (f (l 10) (f (f (l 9) (f (l 16) (l 1))) (l 6)))) (f (f (l 7) (l 12)) (l 17)))) (l 2)))] (by decide +kernel)
def part652 := [
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part652 : Found part652 :=
  batch [
(f (f (f (f (f (f (f (l 6) (l 9)) (l 14)) (l 1)) (f (l 8) (f (f (f (l 0) (l 13)) (l 12)) (f (l 17) (l 3))))) (l 7)) (f (l 15) (f (l 2) (l 5)))) (f (l 11) (f (l 10) (f (l 4) (l 16))))),
(f (f (f (f (f (l 16) (f (l 12) (f (l 5) (f (f (l 6) (l 15)) (f (l 0) (f (l 11) (l 2))))))) (l 8)) (f (f (l 14) (l 1)) (l 10))) (f (l 17) (l 4))) (f (f (l 9) (f (l 3) (l 13))) (l 7))),
(f (f (f (l 6) (f (f (l 12) (l 9)) (l 11))) (f (l 5) (l 13))) (f (f (f (f (l 2) (f (f (f (f (l 1) (l 10)) (f (l 0) (f (l 14) (l 4)))) (f (l 7) (l 16))) (l 15))) (l 8)) (l 17)) (l 3))),
(f (l 5) (f (f (l 1) (f (f (l 16) (f (l 8) (f (l 4) (f (f (f (l 9) (f (l 11) (l 2))) (l 14)) (f (l 7) (l 12)))))) (f (f (f (l 15) (l 6)) (f (f (l 10) (l 3)) (l 0))) (l 13)))) (l 17)))] (by decide +kernel)
def part656 := [
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part656 : Found part656 :=
  batch [
(f (l 0) (f (f (l 4) (f (l 14) (f (f (l 3) (f (f (f (l 8) (f (l 16) (f (f (f (f (f (l 10) (f (l 13) (l 5))) (l 2)) (l 17)) (f (l 15) (l 7))) (l 6)))) (l 9)) (l 1))) (l 12)))) (l 11))),
(f (l 8) (f (f (l 13) (f (f (l 10) (l 4)) (l 2))) (f (f (l 15) (f (l 5) (f (f (l 7) (f (l 12) (f (l 17) (f (f (l 3) (f (f (l 9) (f (l 11) (l 0))) (l 1))) (l 14))))) (l 6)))) (l 16)))),
(f (l 1) (f (f (f (f (l 15) (l 6)) (f (f (f (f (l 16) (l 8)) (f (f (l 14) (f (f (l 2) (l 12)) (l 9))) (f (f (l 5) (f (f (l 3) (l 17)) (l 0))) (l 4)))) (l 7)) (l 13))) (l 10)) (l 11))),
(f (l 1) (f (l 9) (f (f (f (l 4) (f (f (f (f (f (f (f (l 10) (l 13)) (l 11)) (f (l 3) (f (l 15) (l 7)))) (f (f (l 17) (l 2)) (l 0))) (l 6)) (l 14)) (l 8))) (f (l 5) (l 12))) (l 16))))] (by decide +kernel)
def cert032 := ((part640 ++ part644) ++ (part648 ++ (part652 ++ part656)))
theorem ok_cert032 : Found cert032 := (Six.append (Six.append ok_part640 ok_part644) (Six.append ok_part648 (Six.append ok_part652 ok_part656)))
end Six
