import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1540 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part1540 : Found part1540 :=
  batch [
(f (l 3) (f (l 12) (f (f (f (f (f (l 8) (f (f (f (l 17) (l 5)) (f (f (l 6) (f (l 16) (f (l 4) (l 13)))) (l 14))) (l 2))) (f (l 10) (l 0))) (l 7)) (f (f (l 11) (l 9)) (l 1))) (l 15)))),
(f (f (f (l 14) (f (f (f (l 12) (f (l 13) (l 3))) (l 5)) (l 9))) (f (f (l 6) (l 2)) (l 17))) (f (f (f (f (l 0) (l 4)) (l 15)) (l 7)) (f (f (f (l 8) (l 10)) (f (l 1) (l 11))) (l 16)))),
(f (f (f (l 6) (f (f (f (l 8) (f (l 1) (f (l 10) (l 4)))) (l 17)) (f (l 9) (f (f (l 13) (l 0)) (l 11))))) (l 15)) (f (f (l 14) (f (l 12) (f (f (l 7) (l 16)) (f (l 3) (l 2))))) (l 5))),
(f (f (f (l 5) (f (l 10) (f (l 1) (l 12)))) (f (l 16) (l 3))) (f (f (l 0) (f (l 13) (l 9))) (f (f (f (f (f (l 7) (l 14)) (l 4)) (f (l 11) (l 6))) (f (f (l 2) (l 17)) (l 8))) (l 15))))] (by decide +kernel)
def part1544 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part1544 : Found part1544 :=
  batch [
(f (f (f (f (f (l 11) (f (l 0) (l 14))) (l 12)) (f (l 5) (l 17))) (f (f (f (f (l 4) (f (f (l 16) (l 6)) (f (l 2) (l 10)))) (l 8)) (l 13)) (l 7))) (f (f (l 1) (f (l 15) (l 3))) (l 9))),
(f (f (f (f (l 14) (f (f (f (f (l 7) (l 16)) (f (l 0) (l 4))) (l 12)) (l 6))) (l 9)) (f (f (l 13) (l 8)) (f (f (l 11) (l 1)) (l 10)))) (f (f (l 2) (f (l 5) (l 17))) (f (l 15) (l 3)))),
(f (l 2) (f (f (f (f (l 13) (f (f (l 15) (f (f (l 12) (l 1)) (f (f (f (l 16) (f (f (l 11) (l 0)) (l 6))) (f (l 14) (l 4))) (l 8)))) (l 9))) (f (l 17) (l 5))) (l 7)) (f (l 3) (l 10)))),
(f (l 13) (f (l 0) (f (f (l 11) (f (f (f (f (l 14) (f (f (l 17) (f (f (l 12) (l 3)) (l 2))) (l 8))) (f (l 15) (l 5))) (f (f (l 4) (l 16)) (f (l 7) (f (l 1) (l 10))))) (l 6))) (l 9))))] (by decide +kernel)
def part1548 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part1548 : Found part1548 :=
  batch [
(f (f (l 4) (f (l 2) (l 6))) (f (f (f (f (f (l 17) (l 9)) (f (l 8) (f (f (l 5) (f (l 12) (f (l 13) (l 10)))) (f (l 14) (f (l 1) (l 3)))))) (l 15)) (f (l 7) (f (l 0) (l 11)))) (l 16))),
(f (f (f (l 17) (l 6)) (f (f (l 4) (l 11)) (l 0))) (f (f (l 15) (f (l 8) (f (l 7) (f (f (f (f (f (l 3) (l 10)) (l 2)) (l 5)) (l 16)) (f (l 9) (l 14)))))) (f (l 12) (f (l 13) (l 1))))),
(f (f (l 11) (f (f (f (l 17) (l 4)) (l 2)) (f (f (l 5) (f (l 16) (l 1))) (l 12)))) (f (f (l 7) (f (f (f (l 15) (l 6)) (f (l 9) (f (l 0) (f (l 10) (l 3))))) (l 14))) (f (l 8) (l 13)))),
(f (f (f (f (l 1) (f (l 16) (l 4))) (f (l 5) (l 12))) (f (l 14) (l 9))) (f (f (l 8) (f (f (f (f (l 7) (l 15)) (f (f (l 10) (l 3)) (l 0))) (l 13)) (f (l 6) (l 11)))) (f (l 17) (l 2))))] (by decide +kernel)
def part1552 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1552 : Found part1552 :=
  batch [
(f (f (f (l 5) (f (l 10) (f (l 13) (l 3)))) (l 9)) (f (f (f (f (f (f (l 6) (l 12)) (f (f (l 11) (l 0)) (l 15))) (f (l 4) (f (l 1) (l 8)))) (l 16)) (f (l 7) (f (l 2) (l 14)))) (l 17))),
(f (f (l 9) (f (l 12) (l 0))) (f (f (f (l 7) (l 16)) (f (l 4) (l 10))) (f (f (f (f (f (l 11) (f (l 1) (l 13))) (l 5)) (l 17)) (f (f (f (l 15) (l 6)) (f (l 2) (l 3))) (l 8))) (l 14)))),
(f (f (l 6) (f (l 16) (l 0))) (f (f (f (l 2) (f (l 11) (l 4))) (f (l 13) (l 9))) (f (f (l 1) (f (l 15) (l 8))) (f (f (f (f (l 7) (l 14)) (f (l 10) (l 3))) (l 12)) (f (l 5) (l 17)))))),
(f (f (f (f (f (f (f (l 8) (f (l 10) (f (l 1) (l 12)))) (l 6)) (f (f (l 14) (f (f (l 4) (f (l 0) (l 7))) (l 15))) (l 5))) (l 3)) (l 16)) (l 17)) (f (l 13) (f (f (l 11) (l 2)) (l 9))))] (by decide +kernel)
def part1556 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part1556 : Found part1556 :=
  batch [
(f (f (l 1) (f (l 3) (l 11))) (f (f (f (f (l 16) (f (f (l 17) (l 5)) (f (f (l 9) (f (f (f (f (l 4) (l 13)) (l 10)) (f (l 2) (f (l 6) (l 14)))) (l 8))) (l 0)))) (l 12)) (l 7)) (l 15))),
(f (f (f (f (l 13) (f (l 7) (f (l 2) (l 10)))) (l 16)) (f (l 14) (l 5))) (f (f (f (l 3) (l 15)) (f (f (l 11) (f (l 1) (l 12))) (l 9))) (f (l 8) (f (l 4) (f (f (l 17) (l 0)) (l 6)))))),
(f (f (l 4) (l 14)) (f (f (l 13) (f (f (l 6) (f (f (f (f (l 9) (l 10)) (f (l 11) (f (f (f (l 17) (f (l 2) (l 3))) (l 7)) (l 5)))) (f (l 12) (f (l 15) (l 1)))) (l 8))) (l 16))) (l 0))),
(f (f (l 9) (f (f (l 14) (f (l 3) (f (l 6) (f (l 1) (l 10))))) (l 13))) (f (f (f (l 8) (f (l 11) (l 2))) (f (l 16) (f (f (l 5) (f (l 15) (f (l 12) (l 0)))) (l 4)))) (f (l 7) (l 17))))] (by decide +kernel)
def cert077 := ((part1540 ++ part1544) ++ (part1548 ++ (part1552 ++ part1556)))
theorem ok_cert077 : Found cert077 := (Six.append (Six.append ok_part1540 ok_part1544) (Six.append ok_part1548 (Six.append ok_part1552 ok_part1556)))
end Six
