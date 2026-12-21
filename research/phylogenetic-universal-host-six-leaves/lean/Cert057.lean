import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1140 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1140 : Found part1140 :=
  batch [
(f (f (l 9) (f (f (l 3) (l 10)) (l 2))) (f (f (l 6) (l 17)) (f (f (f (f (l 1) (f (l 4) (l 15))) (l 12)) (f (f (l 7) (f (f (f (l 0) (l 16)) (f (l 11) (l 5))) (l 8))) (l 13))) (l 14)))),
(f (f (f (l 5) (f (l 14) (f (f (l 4) (l 0)) (l 3)))) (f (f (l 16) (l 8)) (l 11))) (f (f (f (l 1) (l 17)) (l 10)) (f (f (f (l 15) (f (l 6) (f (l 2) (l 12)))) (f (l 13) (l 9))) (l 7)))),
(f (f (f (f (f (l 15) (l 2)) (f (f (l 7) (f (f (f (l 8) (f (l 16) (f (f (l 5) (f (f (l 3) (l 12)) (l 0))) (l 4)))) (l 13)) (l 11))) (l 9))) (f (l 6) (l 17))) (l 14)) (f (l 10) (l 1))),
(f (f (l 10) (f (f (f (f (f (f (l 11) (l 4)) (f (l 6) (f (f (l 16) (f (l 2) (l 0))) (l 13)))) (l 8)) (f (l 12) (l 7))) (f (l 15) (l 9))) (l 17))) (f (f (f (l 14) (l 3)) (l 1)) (l 5)))] (by decide +kernel)
def part1144 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part1144 : Found part1144 :=
  batch [
(f (l 1) (f (f (l 2) (l 14)) (f (l 6) (f (f (f (f (l 9) (f (l 10) (l 16))) (f (f (l 12) (f (l 0) (f (l 7) (l 15)))) (f (f (f (l 17) (l 5)) (l 3)) (l 13)))) (l 8)) (f (l 4) (l 11)))))),
(f (l 13) (f (f (f (f (f (f (l 15) (f (l 1) (l 4))) (l 9)) (f (l 17) (f (l 12) (l 6)))) (f (f (l 8) (f (f (l 11) (l 5)) (f (l 2) (f (l 3) (l 14))))) (f (l 7) (l 10)))) (l 16)) (l 0))),
(f (f (f (f (f (l 5) (f (f (l 8) (l 14)) (f (l 1) (l 12)))) (l 7)) (f (f (f (l 6) (f (f (f (l 15) (l 3)) (l 2)) (l 11))) (l 4)) (f (f (l 17) (l 0)) (l 13)))) (l 10)) (f (l 9) (l 16))),
(f (l 11) (f (l 2) (f (f (f (f (f (l 8) (l 13)) (f (l 7) (f (l 9) (f (f (f (l 15) (f (l 4) (f (l 0) (f (l 3) (l 10))))) (l 16)) (l 12))))) (f (l 14) (l 5))) (f (l 17) (l 6))) (l 1))))] (by decide +kernel)
def part1148 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part1148 : Found part1148 :=
  batch [
(f (f (l 9) (f (l 16) (f (l 2) (f (l 3) (l 10))))) (f (f (f (f (f (l 11) (f (l 13) (l 0))) (l 15)) (f (f (l 17) (l 5)) (l 7))) (f (l 8) (f (l 4) (l 14)))) (f (f (l 12) (l 1)) (l 6)))),
(f (f (f (l 13) (l 6)) (l 0)) (f (f (f (f (l 4) (l 17)) (f (l 14) (f (l 9) (f (f (l 10) (f (l 3) (l 11))) (l 15))))) (l 8)) (f (l 7) (f (l 16) (f (f (f (l 1) (l 5)) (l 2)) (l 12)))))),
(f (l 3) (f (f (l 16) (f (f (l 11) (l 4)) (l 2))) (f (f (f (l 0) (l 10)) (f (f (f (f (l 12) (f (l 13) (l 7))) (f (f (f (f (l 6) (l 14)) (l 1)) (l 5)) (l 8))) (l 17)) (l 15))) (l 9)))),
(f (f (l 15) (f (l 5) (l 0))) (f (f (l 8) (f (f (f (l 16) (f (f (l 11) (l 4)) (l 3))) (f (l 14) (f (f (f (f (f (l 2) (l 10)) (l 1)) (f (l 7) (l 17))) (l 12)) (l 9)))) (l 6))) (l 13)))] (by decide +kernel)
def part1152 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part1152 : Found part1152 :=
  batch [
(f (l 12) (f (f (f (f (l 16) (l 9)) (f (f (l 0) (f (l 2) (l 11))) (l 5))) (f (l 10) (f (l 13) (f (l 17) (f (l 14) (f (f (l 7) (f (l 3) (f (l 1) (l 4)))) (l 6))))))) (f (l 8) (l 15)))),
(f (f (l 3) (f (f (f (f (l 15) (f (f (l 7) (f (f (l 2) (l 12)) (l 1))) (l 5))) (l 4)) (l 14)) (l 16))) (f (f (f (l 17) (l 6)) (f (l 8) (f (l 10) (f (l 11) (l 0))))) (f (l 13) (l 9)))),
(f (l 2) (f (f (l 10) (l 3)) (f (f (f (f (f (f (l 9) (f (f (f (l 0) (l 6)) (l 11)) (f (f (f (l 7) (f (l 1) (f (l 12) (l 5)))) (l 14)) (l 17)))) (l 15)) (l 13)) (l 4)) (l 8)) (l 16)))),
(f (f (f (l 6) (f (l 15) (f (f (l 4) (l 12)) (l 2)))) (f (f (l 16) (f (l 1) (f (l 3) (l 10)))) (l 8))) (f (f (l 14) (f (f (f (l 9) (f (l 11) (f (l 13) (l 0)))) (l 5)) (l 17))) (l 7)))] (by decide +kernel)
def part1156 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part1156 : Found part1156 :=
  batch [
(f (l 1) (f (f (f (f (f (l 17) (f (l 9) (f (f (l 12) (f (l 16) (f (l 0) (l 4)))) (l 14)))) (f (f (l 15) (f (f (l 10) (l 6)) (l 2))) (f (l 13) (l 5)))) (l 8)) (l 7)) (f (l 3) (l 11)))),
(f (l 15) (f (f (f (l 13) (l 4)) (f (l 9) (f (f (f (f (l 6) (f (l 10) (f (l 3) (l 12)))) (l 17)) (l 8)) (f (f (l 7) (f (l 14) (f (f (l 5) (l 0)) (l 2)))) (l 16))))) (f (l 1) (l 11)))),
(f (f (l 14) (l 5)) (f (f (l 13) (f (f (f (f (l 8) (f (f (l 4) (l 11)) (f (l 2) (l 15)))) (l 7)) (f (f (l 16) (l 9)) (f (f (f (l 1) (l 6)) (f (l 3) (l 12))) (l 10)))) (l 17))) (l 0))),
(f (f (f (f (f (f (l 6) (l 12)) (l 1)) (l 16)) (f (l 13) (f (l 9) (f (l 15) (f (l 4) (l 10)))))) (l 7)) (f (f (f (l 2) (f (l 0) (l 5))) (f (l 3) (l 14))) (f (f (l 8) (l 17)) (l 11))))] (by decide +kernel)
def cert057 := ((part1140 ++ part1144) ++ (part1148 ++ (part1152 ++ part1156)))
theorem ok_cert057 : Found cert057 := (Six.append (Six.append ok_part1140 ok_part1144) (Six.append ok_part1148 (Six.append ok_part1152 ok_part1156)))
end Six
