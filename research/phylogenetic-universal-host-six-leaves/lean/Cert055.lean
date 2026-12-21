import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1100 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part1100 : Found part1100 :=
  batch [
(f (f (l 16) (f (f (f (f (l 0) (f (l 11) (l 5))) (f (l 8) (l 15))) (f (f (l 7) (l 17)) (f (l 4) (f (f (l 12) (f (l 13) (l 2))) (l 9))))) (l 6))) (f (l 10) (f (l 1) (f (l 14) (l 3))))),
(f (l 5) (f (f (f (f (f (f (f (f (f (f (l 9) (f (l 16) (f (f (l 3) (l 1)) (l 2)))) (l 4)) (f (l 14) (l 12))) (l 8)) (l 11)) (f (l 6) (l 17))) (f (l 7) (l 13))) (l 15)) (l 0)) (l 10))),
(f (f (l 12) (f (l 15) (f (l 8) (f (f (f (f (l 9) (f (f (l 0) (f (l 2) (l 14))) (l 10))) (l 6)) (l 17)) (l 7))))) (f (f (l 11) (l 4)) (f (f (f (l 1) (l 3)) (f (l 16) (l 5))) (l 13)))),
(f (l 0) (f (f (l 10) (l 2)) (f (f (f (f (f (f (f (f (f (l 9) (l 13)) (l 15)) (f (l 16) (f (f (f (l 4) (l 1)) (l 3)) (f (l 11) (l 14))))) (l 7)) (l 8)) (l 5)) (l 6)) (l 12)) (l 17))))] (by decide +kernel)
def part1104 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))))) (f (l 10) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part1104 : Found part1104 :=
  batch [
(f (l 17) (f (l 1) (f (f (f (l 14) (l 4)) (f (f (l 10) (f (l 3) (l 11))) (l 6))) (f (f (f (l 13) (l 8)) (f (f (l 5) (f (l 9) (f (l 0) (f (l 12) (l 2))))) (f (l 7) (l 16)))) (l 15))))),
(f (l 12) (f (l 0) (f (l 11) (f (f (f (l 4) (f (f (f (l 13) (l 7)) (f (f (l 3) (l 15)) (l 10))) (f (f (f (f (l 8) (f (f (l 1) (l 5)) (l 2))) (l 14)) (l 6)) (l 16)))) (l 9)) (l 17))))),
(f (l 14) (f (f (l 7) (f (f (l 5) (l 16)) (f (f (f (f (l 4) (f (l 9) (f (l 0) (f (l 12) (l 2))))) (f (f (l 6) (f (l 17) (l 3))) (l 13))) (l 8)) (l 15)))) (f (f (l 1) (l 11)) (l 10)))),
(f (l 1) (f (f (l 8) (f (f (l 7) (f (f (f (f (f (f (l 11) (l 4)) (l 0)) (f (l 16) (l 9))) (f (l 5) (l 14))) (l 6)) (l 15))) (f (f (l 17) (f (l 10) (l 3))) (l 13)))) (f (l 2) (l 12))))] (by decide +kernel)
def part1108 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))))) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1108 : Found part1108 :=
  batch [
(f (f (f (f (f (f (l 2) (l 3)) (l 14)) (f (f (l 17) (f (l 5) (f (f (l 12) (l 0)) (l 11)))) (l 4))) (f (l 6) (f (f (l 10) (f (l 1) (l 15))) (f (l 8) (l 13))))) (l 7)) (f (l 9) (l 16))),
(f (f (f (l 15) (l 8)) (f (f (l 1) (l 3)) (l 2))) (f (f (f (f (f (l 13) (l 9)) (f (f (l 16) (f (f (l 4) (l 11)) (l 10))) (l 6))) (f (l 17) (l 7))) (f (l 0) (f (l 5) (l 12)))) (l 14))),
(f (f (f (f (f (l 4) (f (f (l 7) (l 11)) (f (l 10) (f (l 1) (l 15))))) (l 8)) (l 16)) (l 6)) (f (f (f (l 9) (l 14)) (f (f (l 17) (f (f (l 5) (l 12)) (l 2))) (l 13))) (f (l 3) (l 0)))),
(f (l 1) (f (l 14) (f (f (l 8) (f (f (f (l 17) (l 2)) (f (l 6) (f (l 10) (f (l 0) (l 11))))) (f (f (f (f (f (f (l 3) (l 5)) (l 4)) (l 15)) (f (l 13) (l 7))) (l 16)) (l 9)))) (l 12))))] (by decide +kernel)
def part1112 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part1112 : Found part1112 :=
  batch [
(f (f (l 8) (f (f (f (f (l 7) (l 15)) (f (f (l 12) (f (f (l 4) (l 1)) (l 2))) (l 16))) (l 9)) (l 17))) (f (l 0) (f (f (l 13) (f (f (l 14) (f (f (l 3) (l 11)) (l 10))) (l 6))) (l 5)))),
(f (f (l 14) (l 5)) (f (l 0) (f (f (l 13) (f (l 16) (f (l 8) (f (f (l 17) (f (f (f (l 3) (l 11)) (l 10)) (l 9))) (f (f (l 12) (l 7)) (f (l 15) (f (f (l 4) (l 1)) (l 2)))))))) (l 6)))),
(f (f (l 3) (f (f (l 10) (f (l 12) (l 1))) (f (l 13) (l 9)))) (f (f (l 7) (f (f (l 17) (f (f (f (l 0) (f (l 16) (l 4))) (f (l 14) (l 8))) (l 15))) (l 5))) (f (l 6) (f (l 11) (l 2))))),
(f (l 10) (f (f (l 0) (l 13)) (f (f (l 6) (l 15)) (f (f (f (l 14) (f (l 9) (f (l 4) (f (l 3) (l 5))))) (f (f (l 1) (f (l 2) (f (f (l 16) (f (l 12) (l 11))) (l 7)))) (l 8))) (l 17)))))] (by decide +kernel)
def part1116 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1116 : Found part1116 :=
  batch [
(f (l 13) (f (f (l 9) (f (f (f (l 7) (f (f (f (f (l 4) (l 15)) (f (f (f (l 16) (f (l 0) (f (l 3) (l 11)))) (l 8)) (l 14))) (l 6)) (f (l 1) (l 17)))) (l 5)) (l 12))) (f (l 10) (l 2)))),
(f (f (f (f (f (l 6) (f (f (f (l 9) (l 3)) (f (l 4) (l 16))) (f (f (l 13) (f (l 5) (l 1))) (l 11)))) (f (f (l 15) (l 7)) (l 0))) (l 14)) (l 8)) (f (l 17) (f (f (l 12) (l 2)) (l 10)))),
(f (l 11) (f (f (f (f (f (l 7) (l 17)) (l 2)) (l 4)) (f (f (f (f (l 12) (f (l 9) (f (f (f (l 3) (l 10)) (f (l 16) (l 6))) (l 5)))) (l 14)) (f (l 0) (l 15))) (l 8))) (f (l 1) (l 13)))),
(f (f (l 2) (f (l 17) (f (f (f (f (l 9) (f (l 16) (l 12))) (f (f (f (f (f (l 10) (l 4)) (l 1)) (l 6)) (f (l 14) (f (l 15) (l 5)))) (l 8))) (f (l 11) (l 7))) (l 13)))) (f (l 0) (l 3)))] (by decide +kernel)
def cert055 := ((part1100 ++ part1104) ++ (part1108 ++ (part1112 ++ part1116)))
theorem ok_cert055 : Found cert055 := (Six.append (Six.append ok_part1100 ok_part1104) (Six.append ok_part1108 (Six.append ok_part1112 ok_part1116)))
end Six
