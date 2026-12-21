import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1720 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part1720 : Found part1720 :=
  batch [
(f (f (f (f (l 14) (l 8)) (f (f (f (f (l 1) (f (l 11) (l 4))) (l 16)) (f (l 6) (f (l 13) (l 0)))) (l 15))) (f (l 9) (l 12))) (f (f (l 3) (f (l 10) (l 7))) (f (f (l 17) (l 5)) (l 2)))),
(f (l 10) (f (f (l 8) (f (f (f (l 17) (f (f (l 5) (l 11)) (l 1))) (f (f (f (f (l 6) (l 13)) (f (f (f (l 15) (f (f (l 4) (l 12)) (l 2))) (l 9)) (l 14))) (l 3)) (l 7))) (l 16))) (l 0))),
(f (f (f (f (l 10) (f (l 3) (f (l 15) (l 4)))) (f (l 1) (f (l 8) (l 12)))) (f (l 2) (l 11))) (f (f (l 9) (f (f (f (l 14) (f (l 13) (l 0))) (f (l 6) (l 16))) (f (l 5) (l 17)))) (l 7))),
(f (l 12) (f (f (l 1) (f (l 17) (f (f (l 14) (f (f (l 11) (l 5)) (l 3))) (f (l 6) (f (f (f (l 9) (f (f (l 15) (l 0)) (l 13))) (f (f (l 2) (f (l 10) (l 4))) (l 16))) (l 7)))))) (l 8)))] (by decide +kernel)
def part1724 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part1724 : Found part1724 :=
  batch [
(f (f (l 11) (l 2)) (f (f (f (l 8) (f (l 10) (f (l 3) (l 14)))) (f (l 17) (f (f (l 12) (l 4)) (l 1)))) (f (f (f (l 5) (f (f (l 7) (f (l 15) (l 0))) (l 13))) (f (l 16) (l 9))) (l 6)))),
(f (l 12) (f (l 0) (f (l 11) (f (l 9) (f (f (f (l 1) (f (f (l 2) (f (f (l 6) (f (f (l 15) (f (l 5) (l 8))) (f (l 4) (l 10)))) (l 17))) (l 16))) (f (l 3) (f (l 7) (l 13)))) (l 14)))))),
(f (f (f (l 7) (f (f (l 14) (l 9)) (f (f (f (l 11) (f (l 1) (l 12))) (f (l 5) (l 15))) (l 17)))) (f (l 8) (l 3))) (f (f (f (l 16) (f (l 6) (l 10))) (f (l 0) (f (l 4) (l 13)))) (l 2))),
(f (l 9) (f (f (l 17) (f (f (l 15) (f (f (f (f (f (f (l 3) (l 10)) (l 16)) (l 4)) (l 8)) (f (l 1) (f (l 5) (l 14)))) (l 2))) (l 7))) (f (f (l 6) (f (l 11) (f (l 12) (l 0)))) (l 13))))] (by decide +kernel)
def part1728 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part1728 : Found part1728 :=
  batch [
(f (l 1) (f (f (f (l 17) (f (f (f (f (l 3) (l 7)) (f (l 4) (l 14))) (f (l 8) (f (f (l 5) (l 13)) (l 0)))) (l 16))) (f (f (l 10) (f (l 2) (l 11))) (f (l 15) (l 9)))) (f (l 12) (l 6)))),
(f (f (l 10) (f (l 11) (l 2))) (f (f (l 5) (f (l 16) (f (f (f (f (f (l 8) (f (l 1) (l 12))) (f (f (l 14) (f (l 7) (l 0))) (l 6))) (f (f (l 4) (l 17)) (l 3))) (l 15)) (l 13)))) (l 9))),
(f (f (f (f (l 13) (l 4)) (f (l 15) (f (l 3) (l 8)))) (f (l 17) (f (l 0) (l 7)))) (f (f (l 16) (f (l 14) (f (f (l 9) (f (l 10) (f (l 11) (l 2)))) (l 6)))) (f (f (l 5) (l 12)) (l 1)))),
(f (f (l 9) (l 2)) (f (f (f (f (f (l 17) (f (l 6) (f (f (f (l 11) (l 0)) (l 10)) (l 7)))) (l 14)) (l 8)) (l 16)) (f (f (f (l 1) (l 13)) (l 4)) (f (f (l 15) (f (l 3) (l 12))) (l 5)))))] (by decide +kernel)
def part1732 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part1732 : Found part1732 :=
  batch [
(f (l 15) (f (f (l 9) (f (f (l 3) (f (f (f (l 2) (f (l 11) (l 6))) (l 16)) (f (f (l 4) (l 12)) (l 0)))) (l 8))) (f (f (f (l 14) (f (f (l 5) (l 10)) (l 1))) (f (l 7) (l 13))) (l 17)))),
(f (l 13) (f (f (f (f (f (f (l 17) (f (f (f (f (l 7) (l 15)) (f (l 10) (f (l 2) (l 12)))) (l 5)) (l 14))) (l 16)) (l 8)) (l 3)) (f (l 9) (f (f (l 1) (l 11)) (l 6)))) (f (l 0) (l 4)))),
(f (l 12) (f (f (f (f (f (l 6) (l 17)) (f (f (l 14) (f (l 4) (f (f (l 0) (f (l 11) (l 8))) (l 15)))) (l 5))) (l 2)) (f (f (l 9) (l 16)) (f (l 10) (f (l 3) (l 13))))) (f (l 7) (l 1)))),
(f (f (l 6) (f (f (f (l 2) (l 12)) (l 10)) (l 7))) (f (f (f (l 4) (l 14)) (f (f (f (f (l 3) (f (l 15) (l 5))) (f (f (l 13) (l 0)) (l 8))) (f (l 9) (f (l 1) (l 11)))) (l 16))) (l 17)))] (by decide +kernel)
def part1736 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1736 : Found part1736 :=
  batch [
(f (f (f (f (f (l 14) (l 5)) (l 0)) (f (f (l 2) (l 12)) (l 8))) (f (f (l 11) (l 7)) (l 1))) (f (f (l 15) (f (l 16) (f (f (f (l 4) (l 10)) (f (f (l 3) (l 9)) (l 13))) (l 6)))) (l 17))),
(f (f (f (l 10) (l 6)) (l 1)) (f (f (f (l 4) (f (l 0) (l 12))) (f (f (f (l 7) (f (l 3) (l 17))) (f (f (f (f (l 11) (f (l 14) (l 2))) (l 13)) (l 8)) (l 5))) (l 16))) (f (l 9) (l 15)))),
(f (f (l 7) (l 10)) (f (f (f (f (f (f (l 9) (l 14)) (f (f (l 15) (f (l 11) (f (l 12) (l 0)))) (l 6))) (l 4)) (l 17)) (f (f (l 3) (f (l 13) (l 8))) (f (l 5) (f (l 16) (l 1))))) (l 2))),
(f (f (l 6) (f (l 1) (l 17))) (f (f (f (l 5) (f (f (l 10) (f (l 0) (l 13))) (l 8))) (f (l 7) (l 3))) (f (l 16) (f (f (f (f (l 11) (f (l 12) (l 2))) (l 4)) (f (l 15) (l 9))) (l 14)))))] (by decide +kernel)
def cert086 := ((part1720 ++ part1724) ++ (part1728 ++ (part1732 ++ part1736)))
theorem ok_cert086 : Found cert086 := (Six.append (Six.append ok_part1720 ok_part1724) (Six.append ok_part1728 (Six.append ok_part1732 ok_part1736)))
end Six
