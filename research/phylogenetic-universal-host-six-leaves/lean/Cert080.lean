import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1600 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1600 : Found part1600 :=
  batch [
(f (f (f (l 9) (f (l 13) (f (l 15) (f (l 0) (l 4))))) (l 7)) (f (f (f (l 14) (l 8)) (f (l 16) (f (l 1) (f (l 3) (l 11))))) (f (f (f (f (l 2) (f (l 6) (l 10))) (l 17)) (l 12)) (l 5)))),
(f (l 15) (f (f (f (l 11) (l 0)) (f (l 4) (f (f (f (f (l 16) (l 5)) (f (l 14) (f (f (l 8) (l 17)) (f (l 2) (l 10))))) (f (l 6) (f (l 1) (f (l 12) (l 3))))) (f (l 13) (l 7))))) (l 9))),
(f (f (f (f (f (l 0) (f (l 10) (l 3))) (l 15)) (f (l 17) (l 9))) (l 6)) (f (f (f (f (l 8) (l 14)) (f (l 11) (l 2))) (f (l 13) (l 4))) (f (l 5) (f (f (l 12) (f (l 1) (l 16))) (l 7))))),
(f (f (f (f (f (l 7) (f (f (l 5) (l 11)) (l 0))) (l 17)) (l 14)) (f (f (l 15) (l 3)) (l 1))) (f (f (l 9) (f (f (f (f (l 8) (l 16)) (f (l 2) (l 10))) (f (l 13) (l 4))) (l 6))) (l 12)))] (by decide +kernel)
def part1604 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1604 : Found part1604 :=
  batch [
(f (f (l 8) (l 14)) (f (f (l 2) (f (l 10) (l 4))) (f (f (f (f (l 1) (f (l 11) (l 3))) (l 9)) (f (f (f (l 17) (f (l 5) (f (l 13) (f (f (l 12) (l 7)) (l 0))))) (l 15)) (l 16))) (l 6)))),
(f (f (l 1) (f (l 10) (l 3))) (f (f (f (f (f (f (l 14) (f (l 7) (f (l 12) (l 0)))) (l 5)) (f (f (f (l 17) (f (f (l 6) (l 11)) (l 2))) (f (l 13) (l 4))) (l 8))) (l 16)) (l 9)) (l 15))),
(f (f (f (l 15) (f (f (f (f (l 6) (l 13)) (l 2)) (f (l 5) (l 17))) (l 8))) (f (l 9) (l 16))) (f (f (f (l 11) (l 3)) (f (f (f (l 14) (f (l 0) (f (l 12) (l 4)))) (l 7)) (l 10))) (l 1))),
(f (f (f (f (l 1) (f (l 4) (l 15))) (f (l 10) (l 9))) (f (l 2) (f (f (f (l 14) (f (l 3) (l 11))) (f (l 12) (f (l 17) (l 8)))) (l 7)))) (f (f (l 13) (l 5)) (f (f (l 16) (l 0)) (l 6))))] (by decide +kernel)
def part1608 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))))]
theorem ok_part1608 : Found part1608 :=
  batch [
(f (f (f (l 15) (f (l 11) (l 5))) (f (f (l 16) (l 10)) (l 9))) (f (f (l 1) (f (f (f (l 2) (f (l 13) (l 3))) (f (l 8) (l 17))) (f (l 4) (f (f (l 0) (f (l 14) (l 7))) (l 12))))) (l 6))),
(f (f (l 17) (l 3)) (f (f (f (f (l 1) (f (l 4) (l 15))) (f (l 13) (l 8))) (l 16)) (f (f (f (l 7) (l 10)) (f (f (f (l 12) (l 9)) (f (f (l 14) (l 5)) (l 0))) (f (l 6) (l 11)))) (l 2)))),
(f (f (f (f (l 8) (f (f (f (f (l 17) (f (l 1) (l 9))) (f (f (f (l 5) (l 10)) (f (l 7) (f (l 14) (l 0)))) (l 3))) (l 15)) (l 16))) (l 12)) (f (l 4) (l 13))) (f (l 2) (f (l 11) (l 6)))),
(f (f (f (l 3) (f (l 10) (l 7))) (l 5)) (f (l 16) (f (f (l 8) (f (f (l 9) (f (l 1) (l 14))) (f (f (l 6) (f (l 0) (l 17))) (f (f (f (l 2) (f (l 11) (l 4))) (l 15)) (l 12))))) (l 13))))] (by decide +kernel)
def part1612 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1612 : Found part1612 :=
  batch [
(f (f (l 14) (f (l 3) (l 8))) (f (f (f (l 9) (f (f (f (f (l 7) (l 16)) (f (f (f (f (l 4) (l 10)) (l 1)) (l 15)) (l 13))) (l 5)) (l 17))) (f (l 6) (f (l 2) (l 11)))) (f (l 12) (l 0)))),
(f (l 13) (f (f (f (l 8) (l 10)) (f (f (f (l 1) (f (l 6) (l 12))) (f (f (f (f (f (l 0) (f (l 11) (l 4))) (f (l 15) (l 7))) (f (l 14) (l 5))) (f (l 3) (l 17))) (l 9))) (l 16))) (l 2))),
(f (l 6) (f (f (l 9) (f (l 1) (l 12))) (f (f (l 14) (l 0)) (f (f (f (f (l 8) (l 3)) (f (f (f (l 13) (l 4)) (l 2)) (f (l 17) (f (f (l 11) (l 5)) (l 10))))) (f (l 7) (l 15))) (l 16))))),
(f (l 9) (f (l 12) (f (f (f (l 8) (f (f (f (l 6) (f (f (l 10) (f (l 3) (l 11))) (l 15))) (f (l 13) (l 4))) (l 16))) (f (f (l 14) (f (l 1) (l 7))) (f (l 17) (f (l 5) (l 0))))) (l 2))))] (by decide +kernel)
def part1616 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1616 : Found part1616 :=
  batch [
(f (l 16) (f (f (f (f (l 11) (l 2)) (l 7)) (f (f (l 4) (f (l 6) (l 3))) (l 15))) (f (f (f (l 17) (l 8)) (f (f (f (l 14) (l 0)) (f (f (f (l 5) (l 12)) (l 10)) (l 1))) (l 13))) (l 9)))),
(f (f (l 8) (f (l 12) (l 2))) (f (f (l 13) (f (f (l 9) (f (f (f (l 10) (l 5)) (l 3)) (l 4))) (l 14))) (f (f (f (f (f (l 11) (l 0)) (l 7)) (f (f (l 6) (l 16)) (l 1))) (l 15)) (l 17)))),
(f (l 2) (f (f (f (f (f (l 3) (l 15)) (f (f (l 9) (f (l 0) (l 16))) (f (l 11) (f (f (l 14) (l 4)) (l 10))))) (l 7)) (f (l 17) (f (l 12) (f (l 6) (f (f (l 1) (l 5)) (l 13)))))) (l 8))),
(f (f (f (l 2) (l 15)) (l 11)) (f (f (f (l 3) (f (l 8) (l 17))) (f (f (f (l 9) (f (l 16) (f (l 1) (f (l 4) (l 10))))) (f (l 13) (l 5))) (l 7))) (f (f (l 12) (f (l 14) (l 0))) (l 6))))] (by decide +kernel)
def cert080 := ((part1600 ++ part1604) ++ (part1608 ++ (part1612 ++ part1616)))
theorem ok_cert080 : Found cert080 := (Six.append (Six.append ok_part1600 ok_part1604) (Six.append ok_part1608 (Six.append ok_part1612 ok_part1616)))
end Six
