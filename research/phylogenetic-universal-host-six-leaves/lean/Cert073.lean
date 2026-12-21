import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1460 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1460 : Found part1460 :=
  batch [
(f (f (l 0) (f (l 5) (l 10))) (f (f (f (l 1) (l 13)) (l 7)) (f (f (l 11) (l 3)) (f (f (l 15) (f (f (f (l 8) (l 14)) (f (f (l 6) (f (f (l 4) (l 12)) (l 2))) (l 17))) (l 9))) (l 16))))),
(f (f (f (f (f (l 10) (l 3)) (l 1)) (l 6)) (f (l 4) (l 14))) (f (f (f (f (f (l 5) (l 13)) (l 2)) (f (l 9) (l 12))) (f (f (l 7) (l 15)) (f (f (l 17) (f (l 0) (l 11))) (l 8)))) (l 16))),
(f (f (f (l 10) (l 1)) (l 15)) (f (f (l 5) (f (f (f (f (l 6) (l 16)) (f (f (f (l 14) (f (f (l 3) (f (l 4) (l 0))) (l 9))) (l 17)) (l 7))) (f (f (l 2) (l 12)) (l 11))) (l 13))) (l 8))),
(f (l 2) (f (f (l 17) (f (f (l 0) (f (l 13) (l 8))) (f (f (f (l 7) (f (l 1) (l 10))) (f (f (f (f (l 3) (f (l 12) (l 9))) (l 16)) (l 5)) (f (l 6) (l 14)))) (l 15)))) (f (l 4) (l 11))))] (by decide +kernel)
def part1464 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part1464 : Found part1464 :=
  batch [
(f (f (l 15) (f (f (l 9) (l 1)) (f (f (f (f (l 2) (f (l 6) (l 12))) (f (l 17) (f (f (l 7) (l 11)) (l 4)))) (l 14)) (l 0)))) (f (f (l 16) (f (f (l 3) (f (l 5) (l 10))) (l 8))) (l 13))),
(f (f (f (l 1) (f (l 5) (l 15))) (f (f (l 12) (l 9)) (l 11))) (f (l 7) (f (f (f (l 17) (l 4)) (f (l 8) (f (l 0) (f (l 14) (l 3))))) (f (f (l 13) (f (l 10) (f (l 2) (l 16)))) (l 6))))),
(f (f (f (l 7) (l 15)) (f (l 2) (l 11))) (f (l 13) (f (l 16) (f (f (l 4) (l 17)) (f (f (l 5) (f (l 1) (f (l 10) (l 9)))) (f (f (l 6) (f (l 12) (f (l 0) (f (l 14) (l 3))))) (l 8))))))),
(f (f (f (f (l 9) (f (f (f (l 10) (f (l 7) (l 13))) (f (l 0) (f (l 17) (l 5)))) (l 15))) (l 6)) (f (f (l 1) (f (l 4) (l 16))) (l 11))) (f (f (l 14) (l 8)) (f (f (l 12) (l 3)) (l 2))))] (by decide +kernel)
def part1468 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part1468 : Found part1468 :=
  batch [
(f (f (l 8) (f (l 10) (l 14))) (f (f (l 1) (l 4)) (f (f (l 15) (f (f (f (f (f (l 0) (f (l 12) (l 3))) (l 6)) (f (l 5) (l 16))) (l 9)) (f (f (l 11) (f (l 13) (l 2))) (l 7)))) (l 17)))),
(f (l 16) (f (l 5) (f (f (f (l 9) (f (f (l 10) (l 2)) (l 15))) (f (f (l 7) (f (f (l 13) (f (f (l 3) (l 0)) (f (l 14) (l 8)))) (f (l 17) (f (l 1) (f (l 12) (l 4)))))) (l 6))) (l 11)))),
(f (f (f (l 10) (f (f (l 16) (l 3)) (l 6))) (f (l 14) (l 4))) (f (f (f (l 9) (f (l 7) (f (f (l 17) (f (l 5) (f (l 1) (f (l 11) (l 8))))) (l 13)))) (f (l 12) (l 0))) (f (l 2) (l 15)))),
(f (f (l 5) (l 17)) (f (f (f (f (f (f (l 6) (f (f (f (f (f (l 3) (l 12)) (l 0)) (l 8)) (l 16)) (f (l 4) (l 15)))) (f (f (l 14) (l 2)) (l 11))) (f (l 7) (l 13))) (l 10)) (l 9)) (l 1)))] (by decide +kernel)
def part1472 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part1472 : Found part1472 :=
  batch [
(f (f (f (l 14) (l 9)) (f (f (f (l 10) (l 3)) (l 1)) (l 6))) (f (f (l 7) (f (l 15) (f (f (f (l 8) (f (l 4) (f (l 11) (f (l 2) (l 12))))) (l 17)) (l 13)))) (f (f (l 0) (l 5)) (l 16)))),
(f (f (f (l 15) (f (f (f (l 10) (l 9)) (f (f (l 14) (f (l 5) (f (l 7) (f (f (l 11) (l 3)) (l 0))))) (l 8))) (l 16))) (f (f (l 2) (f (l 4) (l 12))) (l 17))) (f (l 6) (f (l 1) (l 13)))),
(f (f (f (l 12) (l 4)) (f (f (f (f (l 15) (f (f (f (f (l 3) (l 1)) (l 16)) (l 8)) (l 13))) (f (l 9) (f (l 10) (l 0)))) (l 5)) (l 17))) (f (f (l 14) (l 6)) (f (l 7) (f (l 2) (l 11))))),
(f (f (l 10) (f (l 0) (l 13))) (f (l 15) (f (f (f (f (l 14) (l 8)) (l 2)) (f (f (f (f (l 17) (f (f (l 12) (f (f (l 3) (l 11)) (l 1))) (l 6))) (l 9)) (l 4)) (f (l 16) (l 5)))) (l 7))))] (by decide +kernel)
def part1476 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part1476 : Found part1476 :=
  batch [
(f (f (l 12) (l 8)) (f (f (f (f (f (l 7) (l 17)) (l 1)) (f (l 4) (f (l 6) (f (l 13) (f (f (l 9) (f (l 0) (f (l 3) (l 10)))) (l 15)))))) (l 14)) (f (f (l 2) (l 11)) (f (l 5) (l 16))))),
(f (l 2) (f (f (f (f (l 16) (l 5)) (f (f (f (l 0) (f (l 3) (l 10))) (f (l 4) (l 17))) (f (l 9) (l 13)))) (f (f (f (l 15) (l 7)) (f (l 11) (f (l 1) (l 12)))) (l 6))) (f (l 14) (l 8)))),
(f (f (f (f (f (l 7) (l 11)) (f (l 0) (f (l 14) (l 6)))) (f (l 8) (f (f (l 4) (l 10)) (f (l 17) (l 1))))) (l 16)) (f (l 13) (f (f (l 15) (l 5)) (f (l 9) (f (l 2) (f (l 3) (l 12))))))),
(f (f (l 4) (l 17)) (f (f (f (f (l 1) (l 14)) (f (l 7) (l 13))) (f (f (f (f (l 9) (l 11)) (f (l 16) (f (l 3) (l 2)))) (l 5)) (l 15))) (f (f (l 8) (f (l 10) (f (l 12) (l 0)))) (l 6))))] (by decide +kernel)
def cert073 := ((part1460 ++ part1464) ++ (part1468 ++ (part1472 ++ part1476)))
theorem ok_cert073 : Found cert073 := (Six.append (Six.append ok_part1460 ok_part1464) (Six.append ok_part1468 (Six.append ok_part1472 ok_part1476)))
end Six
