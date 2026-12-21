import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1080 := [
(f (f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))))) (f (l 10) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part1080 : Found part1080 :=
  batch [
(f (f (l 16) (f (l 5) (f (l 0) (l 11)))) (f (f (f (f (f (f (f (l 14) (l 7)) (f (l 2) (l 9))) (f (f (l 1) (f (l 12) (l 4))) (l 17))) (f (l 15) (l 3))) (l 6)) (l 8)) (f (l 13) (l 10)))),
(f (l 1) (f (f (l 12) (f (f (f (f (l 17) (l 6)) (f (f (l 2) (f (l 10) (l 3))) (l 7))) (f (l 16) (f (l 5) (f (f (l 11) (l 8)) (f (l 0) (f (l 4) (l 14))))))) (f (l 15) (l 9)))) (l 13))),
(f (f (l 14) (f (f (l 11) (f (l 3) (f (f (l 4) (f (l 2) (l 0))) (l 15)))) (l 16))) (f (f (l 10) (l 8)) (f (f (f (f (l 17) (l 7)) (f (f (l 1) (l 6)) (l 5))) (f (l 12) (l 13))) (l 9)))),
(f (l 10) (f (f (l 13) (f (f (f (f (f (l 16) (l 5)) (f (f (l 2) (f (l 12) (l 3))) (f (l 7) (l 15)))) (f (f (l 17) (f (l 1) (f (l 14) (l 4)))) (l 8))) (l 9)) (l 6))) (f (l 0) (l 11))))] (by decide +kernel)
def part1084 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))))) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part1084 : Found part1084 :=
  batch [
(f (l 6) (f (f (f (f (f (l 7) (l 12)) (f (l 15) (l 10))) (f (f (l 17) (f (l 13) (l 11))) (f (f (l 4) (f (f (l 2) (l 16)) (f (l 1) (l 5)))) (l 9)))) (l 8)) (f (f (l 14) (l 3)) (l 0)))),
(f (f (f (f (l 7) (l 1)) (f (l 4) (l 17))) (f (l 13) (l 6))) (f (l 0) (f (l 8) (f (f (l 16) (f (f (f (l 5) (f (l 10) (f (l 2) (l 11)))) (f (l 3) (l 14))) (l 12))) (f (l 15) (l 9)))))),
(f (f (l 10) (f (l 17) (l 1))) (f (l 4) (f (f (f (f (f (l 15) (l 9)) (f (f (f (f (f (l 5) (l 11)) (l 3)) (l 7)) (l 13)) (f (l 6) (l 16)))) (f (f (l 12) (l 8)) (l 0))) (l 14)) (l 2)))),
(f (f (l 2) (f (l 3) (l 15))) (f (f (l 9) (f (f (l 7) (f (f (l 17) (f (l 1) (l 12))) (l 13))) (l 4))) (f (l 16) (f (f (l 5) (f (f (f (l 10) (l 6)) (l 0)) (l 14))) (f (l 11) (l 8))))))] (by decide +kernel)
def part1088 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part1088 : Found part1088 :=
  batch [
(f (l 1) (f (f (l 14) (l 2)) (f (f (f (l 3) (f (l 6) (f (l 10) (l 12)))) (f (f (f (l 7) (l 17)) (f (f (f (f (l 0) (f (l 4) (l 11))) (l 5)) (f (l 8) (l 15))) (l 13))) (l 16))) (l 9)))),
(f (l 1) (f (f (f (l 15) (f (f (l 16) (l 7)) (f (f (l 2) (f (l 4) (l 11))) (l 13)))) (l 5)) (f (f (f (l 12) (l 8)) (f (l 14) (l 10))) (f (f (l 17) (f (f (l 3) (l 0)) (l 9))) (l 6))))),
(f (f (l 1) (f (l 2) (l 15))) (f (f (l 6) (l 13)) (f (f (l 8) (f (f (f (l 14) (f (l 12) (f (l 0) (l 17)))) (l 9)) (f (l 16) (f (l 4) (f (l 11) (f (l 7) (f (l 3) (l 10)))))))) (l 5)))),
(f (l 10) (f (f (l 14) (l 0)) (f (f (l 5) (f (f (f (l 9) (f (f (f (f (l 1) (f (l 12) (l 2))) (l 15)) (f (l 8) (l 16))) (f (l 17) (l 6)))) (f (l 3) (f (l 13) (l 4)))) (l 11))) (l 7))))] (by decide +kernel)
def part1092 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1092 : Found part1092 :=
  batch [
(f (f (f (l 8) (l 10)) (f (f (l 15) (f (l 4) (f (l 16) (f (l 5) (f (f (f (l 0) (l 14)) (l 11)) (l 13)))))) (l 9))) (f (l 6) (f (f (l 7) (f (f (l 2) (f (l 1) (l 3))) (l 12))) (l 17)))),
(f (f (l 10) (l 2)) (f (f (f (f (l 12) (f (f (f (f (l 14) (f (l 5) (f (l 8) (f (l 0) (l 4))))) (f (f (l 11) (f (l 13) (l 3))) (l 9))) (l 17)) (l 16))) (f (l 15) (l 6))) (l 7)) (l 1))),
(f (f (f (f (l 13) (f (l 15) (f (f (f (l 4) (f (f (l 8) (l 14)) (f (l 1) (l 10)))) (f (l 7) (f (l 3) (l 12)))) (f (l 16) (f (l 5) (l 9)))))) (l 17)) (l 6)) (f (l 0) (f (l 11) (l 2)))),
(f (l 6) (f (f (l 0) (f (f (f (f (f (f (f (l 12) (f (f (l 14) (l 3)) (l 1))) (l 16)) (l 15)) (f (l 17) (l 8))) (l 5)) (l 9)) (f (f (f (l 13) (l 7)) (f (l 2) (l 4))) (l 10)))) (l 11)))] (by decide +kernel)
def part1096 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part1096 : Found part1096 :=
  batch [
(f (l 10) (f (f (l 5) (f (f (l 11) (f (l 17) (l 4))) (f (l 8) (f (l 0) (f (f (f (f (f (l 13) (l 7)) (f (l 16) (f (f (l 3) (l 1)) (l 2)))) (l 15)) (f (l 6) (l 14))) (l 9)))))) (l 12))),
(f (f (f (f (f (f (l 3) (f (l 17) (l 7))) (l 12)) (f (f (l 14) (f (f (l 1) (f (l 11) (l 2))) (f (l 16) (l 8)))) (l 5))) (l 9)) (l 13)) (f (f (f (l 0) (l 15)) (f (l 6) (l 10))) (l 4))),
(f (f (f (f (l 16) (f (f (f (f (l 0) (l 4)) (l 3)) (f (l 11) (l 13))) (l 8))) (f (l 12) (l 7))) (l 9)) (f (f (f (l 15) (f (f (l 10) (l 2)) (l 1))) (f (l 6) (l 14))) (f (l 5) (l 17)))),
(f (f (l 17) (l 4)) (f (f (l 10) (f (f (l 5) (l 14)) (f (f (f (f (l 15) (f (l 1) (f (l 12) (l 3)))) (l 8)) (f (f (l 7) (f (f (l 2) (l 13)) (l 11))) (f (l 16) (l 6)))) (l 9)))) (l 0)))] (by decide +kernel)
def cert054 := ((part1080 ++ part1084) ++ (part1088 ++ (part1092 ++ part1096)))
theorem ok_cert054 : Found cert054 := (Six.append (Six.append ok_part1080 ok_part1084) (Six.append ok_part1088 (Six.append ok_part1092 ok_part1096)))
end Six
