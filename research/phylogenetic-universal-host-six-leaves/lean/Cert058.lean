import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1160 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1160 : Found part1160 :=
  batch [
(f (f (l 10) (l 2)) (f (f (f (l 14) (f (f (f (f (f (f (f (l 11) (l 5)) (f (l 6) (l 17))) (l 13)) (f (l 16) (f (l 1) (f (l 12) (l 3))))) (l 8)) (l 9)) (l 4))) (f (l 15) (l 7))) (l 0))),
(f (f (f (l 0) (f (l 11) (l 4))) (l 7)) (f (f (f (f (f (f (l 14) (f (l 10) (l 1))) (l 13)) (l 8)) (f (l 16) (l 5))) (f (l 9) (f (l 17) (f (l 12) (f (l 2) (l 3)))))) (f (l 6) (l 15)))),
(f (l 1) (f (f (l 10) (l 2)) (f (l 15) (f (f (f (l 5) (f (l 17) (f (f (f (f (f (l 16) (l 9)) (f (f (l 4) (l 0)) (l 3))) (l 13)) (f (f (l 11) (l 14)) (l 6))) (l 8)))) (l 12)) (l 7))))),
(f (f (f (l 4) (f (f (l 6) (l 12)) (l 0))) (f (l 8) (l 15))) (f (f (f (f (f (l 16) (f (f (f (l 14) (l 5)) (f (l 1) (f (l 10) (l 2)))) (l 3))) (l 13)) (l 9)) (l 7)) (f (l 17) (l 11))))] (by decide +kernel)
def part1164 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part1164 : Found part1164 :=
  batch [
(f (l 9) (f (f (l 5) (f (f (f (l 13) (f (f (l 6) (l 15)) (l 0))) (f (f (f (l 16) (f (l 12) (l 8))) (f (f (f (l 1) (l 2)) (l 4)) (f (l 11) (f (l 3) (l 14))))) (l 7))) (l 17))) (l 10))),
(f (f (l 12) (f (f (f (l 16) (l 8)) (f (l 3) (l 2))) (l 4))) (f (f (l 15) (f (f (l 1) (l 11)) (f (f (f (f (l 0) (f (l 17) (l 5))) (f (l 13) (l 9))) (l 10)) (l 6)))) (f (l 14) (l 7)))),
(f (f (f (f (l 12) (f (f (l 3) (l 15)) (l 6))) (f (l 16) (l 5))) (f (f (l 7) (f (f (f (f (l 11) (f (l 14) (l 4))) (f (l 1) (l 2))) (l 8)) (f (l 13) (l 17)))) (l 9))) (f (l 0) (l 10))),
(f (l 1) (f (f (f (f (l 8) (f (f (l 17) (f (l 4) (f (f (l 6) (l 2)) (l 3)))) (f (f (f (l 9) (l 14)) (l 0)) (l 13)))) (l 15)) (f (f (l 16) (f (l 10) (f (l 5) (l 11)))) (l 7))) (l 12)))] (by decide +kernel)
def part1168 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1168 : Found part1168 :=
  batch [
(f (l 15) (f (f (l 10) (f (l 9) (f (f (f (l 13) (l 6)) (f (f (f (f (f (l 14) (l 4)) (f (l 0) (l 3))) (l 16)) (f (f (f (l 1) (l 11)) (f (l 8) (l 17))) (l 7))) (l 12))) (l 5)))) (l 2))),
(f (l 13) (f (f (l 11) (f (l 7) (f (f (l 2) (f (l 16) (f (f (l 8) (l 17)) (f (f (f (f (l 9) (l 12)) (f (l 10) (f (l 1) (l 14)))) (l 5)) (l 6))))) (f (l 15) (f (l 3) (l 4)))))) (l 0))),
(f (f (f (f (f (f (l 9) (f (f (l 12) (l 0)) (l 10))) (l 15)) (l 5)) (f (f (f (l 7) (f (l 13) (l 2))) (f (l 14) (l 4))) (l 17))) (l 6)) (f (f (l 8) (f (f (l 3) (l 1)) (l 16))) (l 11))),
(f (f (f (l 6) (f (f (l 8) (f (f (l 1) (l 13)) (l 11))) (f (l 14) (f (f (l 17) (f (l 3) (f (l 2) (l 4)))) (l 7))))) (f (l 15) (l 5))) (f (l 9) (f (f (l 10) (f (l 12) (l 0))) (l 16))))] (by decide +kernel)
def part1172 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part1172 : Found part1172 :=
  batch [
(f (f (l 10) (l 3)) (f (l 1) (f (f (l 13) (f (l 6) (f (l 4) (f (f (f (l 16) (l 8)) (f (l 11) (f (f (f (l 12) (f (f (f (l 0) (l 5)) (l 2)) (l 17))) (l 15)) (l 7)))) (l 9))))) (l 14)))),
(f (f (l 2) (l 17)) (f (f (f (l 12) (f (l 5) (f (f (f (f (l 13) (f (l 15) (l 9))) (f (l 6) (f (f (l 8) (f (l 0) (f (l 3) (l 10)))) (l 4)))) (l 16)) (l 14)))) (f (l 11) (l 7))) (l 1))),
(f (l 11) (f (f (l 1) (f (f (l 17) (f (f (l 15) (f (l 7) (f (f (f (l 10) (l 5)) (l 3)) (f (f (l 16) (l 9)) (f (l 12) (f (l 13) (f (l 0) (l 4)))))))) (l 8))) (f (l 6) (l 14)))) (l 2))),
(f (l 10) (f (f (l 12) (f (f (f (f (f (f (l 15) (l 7)) (f (f (l 11) (l 5)) (l 8))) (f (f (l 13) (l 2)) (l 1))) (l 17)) (f (f (l 6) (l 14)) (f (l 3) (l 4)))) (l 9))) (f (l 16) (l 0))))] (by decide +kernel)
def part1176 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1176 : Found part1176 :=
  batch [
(f (l 0) (f (f (f (f (l 16) (l 9)) (f (l 3) (f (l 1) (l 4)))) (f (f (l 5) (l 11)) (l 13))) (f (f (l 14) (f (l 17) (f (f (l 6) (f (f (l 10) (f (l 2) (l 12))) (l 8))) (l 7)))) (l 15)))),
(f (f (f (f (f (f (l 4) (l 12)) (f (l 8) (f (l 2) (l 14)))) (l 16)) (l 7)) (l 6)) (f (f (l 5) (f (l 9) (f (l 13) (f (f (f (l 11) (l 3)) (l 0)) (l 17))))) (f (f (l 1) (l 15)) (l 10)))),
(f (f (f (f (l 16) (f (l 7) (f (f (f (l 13) (l 3)) (l 2)) (l 8)))) (f (l 14) (f (l 4) (f (l 10) (l 0))))) (f (l 17) (l 9))) (f (f (l 6) (f (l 11) (f (l 15) (l 1)))) (f (l 5) (l 12)))),
(f (l 5) (f (f (f (l 8) (f (l 15) (f (l 13) (l 1)))) (f (f (f (f (l 17) (f (f (f (l 11) (l 2)) (l 0)) (l 12))) (l 9)) (f (l 16) (l 4))) (l 7))) (f (f (l 10) (f (l 14) (l 3))) (l 6))))] (by decide +kernel)
def cert058 := ((part1160 ++ part1164) ++ (part1168 ++ (part1172 ++ part1176)))
theorem ok_cert058 : Found cert058 := (Six.append (Six.append ok_part1160 ok_part1164) (Six.append ok_part1168 (Six.append ok_part1172 ok_part1176)))
end Six
