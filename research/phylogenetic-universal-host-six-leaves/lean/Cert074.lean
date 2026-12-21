import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1480 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part1480 : Found part1480 :=
  batch [
(f (f (f (f (l 5) (f (f (l 1) (f (l 16) (l 4))) (l 8))) (l 12)) (f (f (l 15) (l 9)) (f (f (l 0) (f (l 3) (l 14))) (l 6)))) (f (f (f (l 7) (l 17)) (f (f (l 2) (l 11)) (l 10))) (l 13))),
(f (f (l 0) (f (l 12) (l 3))) (f (l 5) (f (f (f (f (f (f (l 4) (f (l 10) (f (l 15) (l 2)))) (f (l 9) (l 11))) (f (l 17) (l 6))) (l 16)) (f (l 7) (f (l 1) (l 13)))) (f (l 8) (l 14))))),
(f (f (f (l 11) (l 2)) (f (l 6) (l 14))) (f (f (l 13) (f (f (l 8) (f (f (f (f (l 3) (l 10)) (l 0)) (l 5)) (l 17))) (l 7))) (f (f (l 4) (f (f (l 1) (f (l 12) (l 9))) (l 16))) (l 15)))),
(f (f (f (l 9) (f (f (f (l 4) (l 10)) (f (l 14) (l 0))) (l 13))) (l 6)) (f (f (l 7) (f (l 1) (f (l 16) (l 3)))) (f (f (l 17) (f (l 8) (f (l 5) (f (l 11) (f (l 2) (l 12)))))) (l 15))))] (by decide +kernel)
def part1484 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part1484 : Found part1484 :=
  batch [
(f (l 11) (f (l 0) (f (f (l 9) (f (f (f (l 17) (f (f (f (l 5) (f (f (l 14) (f (f (l 4) (l 10)) (l 2))) (l 8))) (l 6)) (l 13))) (l 16)) (f (l 7) (f (f (l 3) (l 12)) (l 1))))) (l 15)))),
(f (l 15) (f (f (l 5) (f (f (f (l 4) (f (l 2) (f (l 10) (l 8)))) (f (f (f (f (l 17) (l 6)) (f (f (l 7) (l 11)) (l 0))) (l 13)) (f (l 16) (l 9)))) (l 14))) (f (l 1) (f (l 12) (l 3))))),
(f (f (f (f (l 9) (f (f (l 5) (l 14)) (f (f (l 2) (l 11)) (l 16)))) (f (f (f (l 6) (f (l 0) (f (l 8) (l 10)))) (f (l 15) (l 4))) (l 13))) (l 17)) (f (f (l 12) (l 7)) (f (l 1) (l 3)))),
(f (f (l 15) (f (l 7) (f (l 17) (f (f (l 11) (l 5)) (l 2))))) (f (f (f (l 9) (f (f (l 1) (f (l 10) (l 4))) (l 16))) (l 13)) (f (f (l 12) (f (f (l 14) (l 3)) (f (l 0) (l 8)))) (l 6))))] (by decide +kernel)
def part1488 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1488 : Found part1488 :=
  batch [
(f (f (f (f (l 2) (f (l 3) (l 12))) (l 6)) (l 17)) (f (f (l 14) (f (f (f (l 15) (l 5)) (f (f (l 10) (l 0)) (l 7))) (l 8))) (f (f (l 9) (f (f (f (l 11) (l 1)) (l 16)) (l 4))) (l 13)))),
(f (f (f (l 7) (f (f (l 2) (l 13)) (l 10))) (f (l 5) (l 17))) (f (f (f (l 6) (f (f (l 15) (l 0)) (f (l 9) (l 12)))) (f (f (f (f (l 3) (l 16)) (l 1)) (l 11)) (l 4))) (f (l 8) (l 14)))),
(f (f (l 7) (f (l 8) (f (f (l 6) (l 10)) (f (l 13) (l 1))))) (f (f (l 17) (f (f (l 2) (f (l 11) (l 3))) (f (l 15) (l 4)))) (f (l 14) (f (f (l 5) (f (l 0) (l 12))) (f (l 16) (l 9)))))),
(f (f (f (f (l 12) (l 9)) (l 0)) (f (l 17) (l 4))) (f (f (f (f (f (f (f (l 7) (l 10)) (l 3)) (f (l 15) (l 6))) (l 13)) (l 14)) (l 2)) (f (f (l 16) (l 5)) (f (f (l 11) (l 1)) (l 8)))))] (by decide +kernel)
def part1492 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9))))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))))]
theorem ok_part1492 : Found part1492 :=
  batch [
(f (f (f (l 16) (l 4)) (f (l 2) (l 12))) (f (f (l 15) (f (f (l 5) (l 10)) (l 1))) (f (f (l 17) (l 9)) (f (f (f (f (l 14) (f (l 0) (f (l 3) (l 11)))) (f (l 8) (l 13))) (l 6)) (l 7))))),
(f (l 15) (f (f (l 11) (f (f (f (f (f (l 2) (l 13)) (l 17)) (l 7)) (f (f (f (l 4) (f (l 9) (f (f (f (l 16) (f (l 1) (f (l 10) (l 3)))) (l 6)) (l 12)))) (l 5)) (l 14))) (l 8))) (l 0))),
(f (f (l 1) (f (l 15) (l 3))) (f (f (l 10) (l 4)) (f (l 16) (f (l 9) (f (l 7) (f (f (f (f (l 11) (l 2)) (f (l 14) (l 6))) (f (f (l 0) (f (l 17) (l 5))) (l 13))) (f (l 12) (l 8)))))))),
(f (l 10) (f (f (l 2) (f (l 4) (f (f (l 14) (f (f (f (l 15) (f (f (f (f (l 3) (f (l 1) (f (l 6) (l 11)))) (f (l 9) (l 12))) (l 0)) (l 17))) (l 16)) (f (l 13) (l 7)))) (l 8)))) (l 5)))] (by decide +kernel)
def part1496 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part1496 : Found part1496 :=
  batch [
(f (f (l 4) (f (f (f (f (f (f (l 10) (l 1)) (f (l 17) (l 9))) (l 15)) (f (f (l 6) (f (f (l 3) (l 13)) (l 2))) (l 12))) (f (l 16) (l 7))) (l 8))) (f (f (l 14) (l 5)) (f (l 0) (l 11)))),
(f (f (l 1) (f (l 5) (l 10))) (f (f (f (l 2) (f (l 4) (l 13))) (f (f (l 9) (l 17)) (f (f (f (f (f (l 6) (l 12)) (f (l 14) (l 11))) (l 3)) (l 8)) (f (l 16) (l 7))))) (f (l 15) (l 0)))),
(f (l 1) (f (f (f (l 8) (f (l 2) (f (f (f (l 9) (f (f (f (f (l 10) (f (l 11) (l 4))) (l 14)) (l 7)) (f (l 17) (l 5)))) (l 15)) (l 16)))) (f (l 3) (l 13))) (f (l 0) (f (l 6) (l 12))))),
(f (f (f (f (f (l 17) (f (f (l 13) (l 3)) (l 10))) (f (l 15) (l 7))) (l 6)) (f (f (l 8) (l 2)) (l 14))) (f (f (f (f (l 16) (f (l 4) (l 11))) (f (l 5) (f (l 12) (l 0)))) (l 9)) (l 1)))] (by decide +kernel)
def cert074 := ((part1480 ++ part1484) ++ (part1488 ++ (part1492 ++ part1496)))
theorem ok_cert074 : Found cert074 := (Six.append (Six.append ok_part1480 ok_part1484) (Six.append ok_part1488 (Six.append ok_part1492 ok_part1496)))
end Six
