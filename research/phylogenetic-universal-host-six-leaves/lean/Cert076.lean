import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1520 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1520 : Found part1520 :=
  batch [
(f (f (l 10) (l 0)) (f (l 13) (f (f (f (l 6) (f (f (l 16) (f (l 2) (l 3))) (l 9))) (f (f (f (f (l 7) (l 1)) (l 14)) (f (l 17) (f (f (l 12) (l 5)) (l 4)))) (f (l 15) (l 8)))) (l 11)))),
(f (f (l 5) (l 12)) (f (l 4) (f (f (f (l 6) (l 14)) (f (f (f (l 8) (f (f (f (l 16) (l 7)) (f (f (l 10) (f (l 13) (l 0))) (l 11))) (l 3))) (l 2)) (f (l 1) (f (l 17) (l 9))))) (l 15)))),
(f (f (f (f (l 5) (l 15)) (f (l 6) (f (l 2) (l 11)))) (f (l 8) (l 12))) (f (f (l 7) (f (l 1) (l 4))) (f (f (f (f (f (l 17) (l 0)) (f (l 9) (l 10))) (f (l 13) (l 3))) (l 14)) (l 16)))),
(f (l 15) (f (f (f (f (f (l 12) (l 5)) (f (f (l 1) (f (l 13) (l 4))) (f (l 7) (l 17)))) (f (f (f (l 11) (l 3)) (l 0)) (f (l 8) (l 16)))) (l 6)) (f (f (l 10) (f (l 14) (l 2))) (l 9))))] (by decide +kernel)
def part1524 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1524 : Found part1524 :=
  batch [
(f (f (f (f (l 17) (l 9)) (f (f (l 11) (f (f (l 5) (l 2)) (l 4))) (l 7))) (f (f (l 12) (l 8)) (f (l 0) (l 16)))) (f (f (l 15) (f (f (f (l 13) (l 1)) (l 10)) (l 6))) (f (l 3) (l 14)))),
(f (l 9) (f (f (f (f (l 5) (l 13)) (l 1)) (l 15)) (f (f (f (f (l 6) (f (l 14) (f (l 2) (f (l 4) (l 10))))) (f (l 8) (l 12))) (f (f (f (l 7) (l 0)) (f (l 16) (l 3))) (l 11))) (l 17)))),
(f (f (f (f (l 10) (l 6)) (f (f (l 11) (f (f (f (l 1) (l 7)) (l 4)) (f (l 5) (l 13)))) (f (l 17) (l 9)))) (l 16)) (f (f (l 0) (f (l 15) (l 3))) (f (l 8) (f (f (l 2) (l 14)) (l 12))))),
(f (l 2) (f (l 12) (f (f (f (f (l 3) (f (f (f (l 11) (f (l 14) (l 0))) (l 9)) (f (l 6) (f (f (f (f (l 8) (l 13)) (f (f (l 16) (l 4)) (l 1))) (l 17)) (l 5))))) (l 15)) (l 7)) (l 10))))] (by decide +kernel)
def part1528 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1528 : Found part1528 :=
  batch [
(f (l 16) (f (f (f (l 8) (f (f (f (l 1) (f (l 17) (l 3))) (f (l 7) (l 12))) (f (l 11) (l 5)))) (f (l 2) (l 14))) (f (f (f (f (l 6) (f (l 10) (f (l 0) (l 13)))) (l 4)) (l 15)) (l 9)))),
(f (f (f (l 3) (f (f (f (f (l 5) (l 11)) (l 1)) (l 12)) (l 16))) (f (f (f (l 10) (l 9)) (l 0)) (l 6))) (f (f (f (f (f (l 2) (f (l 13) (l 4))) (l 7)) (l 14)) (f (l 8) (l 17))) (l 15))),
(f (f (f (f (f (l 5) (f (l 0) (l 11))) (f (l 17) (l 3))) (f (f (f (l 9) (l 10)) (f (f (f (l 4) (l 15)) (l 1)) (l 7))) (l 16))) (l 6)) (f (f (f (l 2) (l 13)) (l 12)) (f (l 8) (l 14)))),
(f (l 15) (f (f (l 10) (f (f (l 4) (f (f (l 8) (f (f (l 5) (f (l 6) (f (l 11) (f (l 0) (l 17))))) (l 13))) (f (f (l 14) (f (l 2) (f (l 3) (l 12)))) (f (l 7) (l 16))))) (l 9))) (l 1)))] (by decide +kernel)
def part1532 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1532 : Found part1532 :=
  batch [
(f (l 13) (f (l 2) (f (l 11) (f (l 7) (f (f (l 16) (f (f (f (f (f (l 1) (l 3)) (f (l 8) (l 17))) (f (f (f (l 6) (l 10)) (f (l 12) (f (l 4) (l 0)))) (l 5))) (l 15)) (l 14))) (l 9)))))),
(f (l 15) (f (f (f (f (f (l 14) (f (f (f (f (l 10) (l 0)) (l 17)) (l 6)) (l 4))) (l 8)) (f (f (l 2) (l 3)) (f (l 9) (l 13)))) (f (l 12) (f (f (l 11) (l 1)) (f (l 16) (l 7))))) (l 5))),
(f (l 4) (f (f (l 1) (f (l 17) (f (f (f (l 7) (f (l 0) (l 14))) (f (f (l 2) (f (f (l 6) (f (f (f (f (l 3) (f (l 5) (l 10))) (l 12)) (l 16)) (l 15))) (l 8))) (l 9))) (l 13)))) (l 11))),
(f (f (f (l 8) (f (l 6) (f (f (l 9) (f (l 15) (f (f (l 12) (f (l 2) (f (l 13) (l 3)))) (l 17)))) (l 5)))) (f (l 10) (l 1))) (f (f (f (l 7) (l 16)) (l 11)) (f (l 14) (f (l 0) (l 4)))))] (by decide +kernel)
def part1536 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part1536 : Found part1536 :=
  batch [
(f (f (f (f (l 11) (l 5)) (l 2)) (f (l 7) (l 15))) (f (f (f (l 6) (l 12)) (f (f (l 0) (l 4)) (l 17))) (f (f (f (f (l 8) (l 14)) (f (l 1) (f (l 10) (l 3)))) (f (l 13) (l 9))) (l 16)))),
(f (f (l 16) (l 5)) (f (f (f (f (f (l 13) (f (l 3) (l 10))) (f (f (l 8) (l 17)) (l 2))) (f (f (l 1) (f (l 7) (l 11))) (l 15))) (f (l 14) (l 6))) (f (l 9) (f (f (l 12) (l 4)) (l 0))))),
(f (l 3) (f (f (f (l 7) (f (l 10) (l 16))) (f (f (f (l 11) (f (l 0) (l 15))) (f (f (f (l 5) (f (f (f (f (l 12) (l 4)) (l 1)) (l 17)) (f (l 14) (l 6)))) (l 8)) (l 9))) (l 13))) (l 2))),
(f (f (l 5) (f (f (l 15) (f (l 7) (f (f (f (f (f (l 16) (l 4)) (l 0)) (l 12)) (f (l 8) (f (l 10) (f (l 14) (l 2))))) (f (l 11) (l 6))))) (l 13))) (f (f (l 1) (l 3)) (f (l 9) (l 17))))] (by decide +kernel)
def cert076 := ((part1520 ++ part1524) ++ (part1528 ++ (part1532 ++ part1536)))
theorem ok_cert076 : Found cert076 := (Six.append (Six.append ok_part1520 ok_part1524) (Six.append ok_part1528 (Six.append ok_part1532 ok_part1536)))
end Six
