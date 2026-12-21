import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1120 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1120 : Found part1120 :=
  batch [
(f (l 1) (f (f (l 4) (f (l 16) (f (f (l 11) (f (f (l 8) (f (l 12) (f (f (f (f (f (l 15) (l 2)) (l 0)) (l 7)) (f (l 10) (f (l 3) (l 14)))) (l 17)))) (l 9))) (f (l 5) (l 13))))) (l 6))),
(f (f (l 5) (l 15)) (f (f (f (f (l 6) (l 14)) (f (f (l 4) (l 16)) (f (l 3) (f (l 8) (l 10))))) (f (f (l 11) (l 9)) (l 0))) (f (f (l 17) (f (l 1) (f (l 2) (l 12)))) (f (l 7) (l 13))))),
(f (f (l 12) (f (f (l 6) (f (f (f (l 5) (f (f (f (l 1) (f (l 10) (l 3))) (f (l 14) (l 7))) (l 17))) (l 13)) (l 9))) (f (f (l 2) (f (l 11) (l 8))) (f (l 15) (l 4))))) (f (l 0) (l 16))),
(f (f (f (l 4) (l 10)) (f (f (l 0) (f (l 2) (l 17))) (f (l 11) (l 8)))) (f (f (l 15) (l 7)) (f (f (f (f (l 16) (f (f (l 12) (l 3)) (l 1))) (f (l 9) (l 14))) (f (l 5) (l 13))) (l 6))))] (by decide +kernel)
def part1124 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))))) (f (l 10) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part1124 : Found part1124 :=
  batch [
(f (f (f (f (l 2) (f (l 4) (l 1))) (f (l 15) (l 6))) (f (l 17) (f (l 13) (l 9)))) (f (f (f (l 5) (f (f (l 0) (f (l 3) (l 16))) (f (l 12) (l 7)))) (l 10)) (f (l 14) (f (l 11) (l 8))))),
(f (l 4) (f (f (l 14) (f (f (l 1) (f (l 2) (l 13))) (l 7))) (f (f (f (f (f (f (l 12) (f (f (l 5) (l 17)) (l 0))) (f (l 15) (l 6))) (l 16)) (l 9)) (f (l 3) (l 11))) (f (l 8) (l 10))))),
(f (f (f (f (f (f (l 17) (f (f (f (l 3) (f (l 2) (l 4))) (f (l 13) (l 9))) (f (l 5) (l 12)))) (l 8)) (l 16)) (f (f (l 11) (l 6)) (l 0))) (l 14)) (f (f (f (l 10) (l 7)) (l 1)) (l 15))),
(f (f (f (l 10) (f (l 12) (l 2))) (f (l 5) (l 14))) (f (f (f (f (l 16) (f (l 7) (l 1))) (f (l 6) (f (f (f (l 13) (l 8)) (f (f (l 3) (f (l 4) (l 11))) (l 15))) (l 17)))) (l 9)) (l 0)))] (by decide +kernel)
def part1128 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))))) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part1128 : Found part1128 :=
  batch [
(f (l 16) (f (l 6) (f (f (l 8) (f (l 11) (f (l 12) (l 2)))) (f (f (f (l 13) (f (f (l 17) (l 4)) (f (f (l 1) (f (l 3) (l 10))) (l 9)))) (f (f (f (l 14) (l 5)) (l 0)) (l 7))) (l 15))))),
(f (f (f (f (f (f (l 1) (f (l 3) (l 15))) (l 9)) (l 12)) (l 5)) (l 17)) (f (f (f (f (l 14) (l 8)) (f (l 10) (f (l 2) (l 11)))) (l 7)) (f (f (f (l 4) (l 16)) (l 0)) (f (l 6) (l 13))))),
(f (l 12) (f (f (l 3) (f (f (l 8) (f (f (f (f (f (l 17) (l 5)) (f (l 11) (f (l 13) (l 2)))) (l 9)) (l 14)) (f (l 7) (f (l 16) (l 1))))) (f (f (l 6) (f (l 10) (l 0))) (l 15)))) (l 4))),
(f (l 14) (f (f (f (f (f (f (l 16) (l 8)) (f (f (l 12) (l 3)) (l 10))) (f (f (f (f (l 17) (l 5)) (f (l 4) (l 0))) (f (l 9) (l 11))) (l 15))) (f (l 6) (l 13))) (l 7)) (f (l 1) (l 2))))] (by decide +kernel)
def part1132 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part1132 : Found part1132 :=
  batch [
(f (l 9) (f (f (l 0) (l 4)) (f (f (f (f (l 8) (l 15)) (f (f (l 17) (f (f (l 11) (l 3)) (l 1))) (l 14))) (f (l 12) (f (l 5) (f (f (l 7) (f (f (l 10) (l 6)) (l 2))) (l 13))))) (l 16)))),
(f (f (f (l 11) (f (f (f (l 13) (l 16)) (f (l 9) (f (f (l 2) (f (l 6) (l 0))) (f (l 17) (l 3))))) (l 7))) (l 12)) (f (f (f (l 15) (l 4)) (f (f (l 10) (l 1)) (l 5))) (f (l 8) (l 14)))),
(f (l 10) (f (f (f (l 17) (f (f (f (f (f (l 0) (f (l 3) (l 16))) (l 7)) (f (l 4) (l 11))) (f (l 12) (f (l 9) (f (f (l 2) (l 15)) (l 6))))) (f (l 14) (l 8)))) (l 5)) (f (l 1) (l 13)))),
(f (f (f (l 12) (f (l 9) (f (f (f (f (l 10) (l 3)) (l 1)) (l 5)) (l 17)))) (l 6)) (f (f (l 16) (f (f (f (l 14) (f (f (l 11) (l 4)) (l 0))) (l 7)) (f (f (l 13) (l 2)) (l 8)))) (l 15)))] (by decide +kernel)
def part1136 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part1136 : Found part1136 :=
  batch [
(f (f (l 12) (l 6)) (f (f (l 16) (f (l 0) (l 11))) (f (f (f (f (l 17) (f (f (l 1) (l 4)) (l 3))) (l 8)) (f (f (l 5) (f (f (f (l 10) (f (l 13) (l 2))) (l 7)) (l 15))) (l 9))) (l 14)))),
(f (l 10) (f (f (f (f (l 12) (l 6)) (f (f (l 15) (f (f (f (f (l 16) (f (f (l 1) (f (l 2) (l 11))) (l 9))) (f (l 5) (f (l 0) (f (l 14) (l 4))))) (l 7)) (l 8))) (l 17))) (l 13)) (l 3))),
(f (f (f (f (f (l 1) (f (l 12) (l 7))) (f (f (f (l 16) (f (f (l 10) (l 4)) (l 2))) (f (l 13) (l 9))) (l 6))) (f (l 8) (l 15))) (f (l 14) (l 3))) (f (f (l 11) (l 0)) (f (l 5) (l 17)))),
(f (l 2) (f (f (f (l 4) (l 17)) (f (f (f (l 16) (f (f (f (f (l 15) (l 3)) (l 11)) (l 7)) (l 13))) (f (f (f (l 14) (l 0)) (f (l 5) (l 10))) (l 9))) (f (l 8) (l 12)))) (f (l 1) (l 6))))] (by decide +kernel)
def cert056 := ((part1120 ++ part1124) ++ (part1128 ++ (part1132 ++ part1136)))
theorem ok_cert056 : Found cert056 := (Six.append (Six.append ok_part1120 ok_part1124) (Six.append ok_part1128 (Six.append ok_part1132 ok_part1136)))
end Six
