import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1200 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part1200 : Found part1200 :=
  batch [
(f (f (f (l 1) (l 11)) (f (l 17) (l 5))) (f (f (f (l 15) (l 8)) (f (f (f (l 7) (f (f (f (l 0) (f (l 14) (l 3))) (l 9)) (l 6))) (l 12)) (l 16))) (f (f (f (l 4) (l 10)) (l 2)) (l 13)))),
(f (l 0) (f (f (l 17) (f (f (l 8) (f (l 9) (f (f (l 16) (f (f (l 4) (f (f (l 7) (l 11)) (f (l 13) (f (f (f (l 6) (l 10)) (l 3)) (l 15))))) (l 1))) (l 14)))) (l 5))) (f (l 2) (l 12)))),
(f (f (l 5) (l 17)) (f (f (f (f (f (l 3) (f (l 16) (l 9))) (f (l 10) (l 6))) (f (f (l 12) (l 1)) (f (l 15) (l 7)))) (f (f (l 8) (l 13)) (f (f (l 14) (l 4)) (f (l 2) (l 0))))) (l 11))),
(f (l 5) (f (f (f (l 8) (f (l 13) (f (f (f (l 16) (l 7)) (f (f (l 14) (f (l 6) (f (l 1) (f (l 2) (l 12))))) (l 9))) (f (l 10) (f (l 4) (l 17)))))) (f (f (l 15) (l 3)) (l 0))) (l 11)))] (by decide +kernel)
def part1204 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1204 : Found part1204 :=
  batch [
(f (f (f (f (l 0) (f (l 10) (l 2))) (l 9)) (f (l 16) (l 5))) (f (f (l 11) (f (l 4) (f (l 7) (l 17)))) (f (l 8) (f (f (f (f (l 6) (f (f (l 1) (l 13)) (l 12))) (l 3)) (l 15)) (l 14))))),
(f (l 1) (f (f (f (f (f (f (l 7) (l 0)) (f (l 15) (l 6))) (l 13)) (f (f (f (l 11) (f (f (l 16) (f (l 2) (f (l 3) (l 10)))) (l 5))) (l 14)) (f (l 17) (l 8)))) (l 9)) (f (l 12) (l 4)))),
(f (l 1) (f (f (f (f (l 8) (l 14)) (f (l 5) (f (f (l 6) (f (f (l 12) (f (l 3) (l 13))) (f (l 7) (l 17)))) (f (l 9) (f (l 11) (f (l 16) (f (l 0) (l 4)))))))) (l 15)) (f (l 10) (l 2)))),
(f (f (l 16) (f (f (f (l 17) (f (l 9) (f (l 13) (f (l 15) (f (f (l 2) (f (l 1) (l 3))) (l 6)))))) (f (f (l 4) (f (l 14) (f (l 5) (l 12)))) (l 8))) (l 7))) (f (l 10) (f (l 0) (l 11))))] (by decide +kernel)
def part1208 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1208 : Found part1208 :=
  batch [
(f (f (f (f (f (f (l 13) (f (l 14) (f (l 4) (l 10)))) (l 6)) (f (f (l 16) (f (l 3) (l 1))) (l 12))) (l 15)) (l 8)) (f (l 7) (f (l 17) (f (l 9) (f (f (l 0) (f (l 2) (l 11))) (l 5)))))),
(f (l 6) (f (f (f (f (f (f (f (l 15) (l 8)) (f (f (l 4) (f (f (l 1) (l 11)) (f (l 16) (l 5)))) (l 14))) (f (l 7) (l 17))) (l 9)) (f (l 2) (f (l 10) (l 3)))) (f (l 12) (l 0))) (l 13))),
(f (l 12) (f (f (f (l 6) (f (f (l 3) (f (l 8) (f (f (l 4) (f (l 5) (f (l 7) (f (f (l 10) (f (l 0) (l 13))) (l 16))))) (l 15)))) (l 14))) (l 9)) (f (f (l 1) (f (l 11) (l 2))) (l 17)))),
(f (f (l 7) (f (f (l 8) (f (l 14) (f (f (l 6) (f (l 10) (f (l 12) (l 0)))) (l 5)))) (l 16))) (f (f (f (l 9) (l 15)) (f (f (l 11) (f (l 17) (l 2))) (l 4))) (f (f (l 1) (l 3)) (l 13))))] (by decide +kernel)
def part1212 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1212 : Found part1212 :=
  batch [
(f (f (f (f (l 17) (l 3)) (f (l 0) (l 6))) (l 5)) (f (f (f (f (f (l 8) (l 14)) (f (f (f (l 1) (f (l 2) (l 11))) (l 9)) (l 7))) (l 12)) (l 16)) (f (f (l 15) (f (l 10) (l 4))) (l 13)))),
(f (f (l 10) (l 3)) (f (f (f (f (f (f (l 9) (l 17)) (f (f (l 15) (f (f (l 13) (l 8)) (l 2))) (f (f (f (f (l 11) (l 0)) (l 5)) (l 16)) (l 4)))) (l 6)) (l 12)) (f (l 14) (l 7))) (l 1))),
(f (f (f (f (l 9) (f (l 10) (f (l 1) (l 12)))) (f (l 15) (l 5))) (l 8)) (f (f (f (l 16) (f (f (f (f (l 2) (f (l 0) (l 3))) (l 7)) (l 14)) (l 17))) (l 6)) (f (f (l 13) (l 4)) (l 11)))),
(f (f (f (f (l 15) (l 6)) (f (f (f (l 8) (l 11)) (f (f (l 2) (f (l 1) (l 4))) (l 13))) (l 17))) (f (f (l 0) (f (l 7) (l 12))) (f (l 14) (l 5)))) (f (l 16) (f (f (l 10) (l 9)) (l 3))))] (by decide +kernel)
def part1216 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part1216 : Found part1216 :=
  batch [
(f (f (l 7) (f (f (l 10) (l 2)) (l 1))) (f (f (l 5) (l 16)) (f (f (l 8) (f (f (l 9) (f (f (f (l 15) (l 4)) (l 11)) (l 17))) (f (l 3) (f (l 6) (f (f (l 13) (l 0)) (l 12)))))) (l 14)))),
(f (l 5) (f (l 10) (f (f (l 3) (f (l 17) (f (f (f (f (f (f (l 6) (l 1)) (l 2)) (f (l 9) (l 16))) (f (l 11) (l 7))) (f (f (l 15) (f (f (l 12) (l 4)) (l 8))) (l 13))) (l 14)))) (l 0)))),
(f (f (l 3) (l 14)) (f (l 0) (f (f (f (f (l 16) (f (l 4) (l 11))) (f (l 15) (f (f (l 17) (f (l 9) (f (l 8) (f (f (l 2) (f (l 1) (l 6))) (l 5))))) (l 13)))) (f (l 7) (l 10))) (l 12)))),
(f (l 7) (f (l 10) (f (l 15) (f (f (f (l 8) (f (f (l 16) (l 2)) (l 0))) (f (l 12) (l 4))) (f (f (f (f (f (f (l 1) (f (l 3) (l 17))) (l 13)) (l 6)) (f (l 5) (l 14))) (l 9)) (l 11))))))] (by decide +kernel)
def cert060 := ((part1200 ++ part1204) ++ (part1208 ++ (part1212 ++ part1216)))
theorem ok_cert060 : Found cert060 := (Six.append (Six.append ok_part1200 ok_part1204) (Six.append ok_part1208 (Six.append ok_part1212 ok_part1216)))
end Six
