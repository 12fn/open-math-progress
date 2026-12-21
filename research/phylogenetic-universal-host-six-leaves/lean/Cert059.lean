import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1180 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1180 : Found part1180 :=
  batch [
(f (f (l 7) (l 10)) (f (l 0) (f (f (f (l 16) (f (f (f (l 1) (l 11)) (f (l 14) (l 8))) (l 4))) (f (f (f (l 9) (l 12)) (f (f (f (f (l 3) (l 2)) (l 6)) (l 5)) (l 13))) (l 17))) (l 15)))),
(f (l 0) (f (f (l 3) (l 15)) (f (f (f (l 7) (f (f (f (f (l 17) (f (f (l 4) (l 12)) (l 1))) (f (l 6) (l 13))) (l 14)) (l 8))) (f (l 16) (f (f (l 10) (l 5)) (l 2)))) (f (l 11) (l 9))))),
(f (f (l 12) (f (f (l 14) (l 7)) (f (f (f (f (l 2) (l 1)) (l 15)) (l 8)) (l 5)))) (f (f (f (f (f (l 17) (l 3)) (l 0)) (f (l 11) (l 9))) (l 4)) (f (f (l 13) (f (l 6) (l 10))) (l 16)))),
(f (f (f (l 16) (l 10)) (l 8)) (f (f (f (f (l 9) (f (l 3) (l 12))) (f (l 14) (l 5))) (f (f (f (l 17) (l 0)) (l 13)) (l 6))) (f (l 4) (f (l 11) (f (f (f (l 2) (l 15)) (l 1)) (l 7))))))] (by decide +kernel)
def part1184 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part1184 : Found part1184 :=
  batch [
(f (l 14) (f (f (f (l 11) (f (l 6) (l 17))) (f (f (l 10) (l 4)) (l 0))) (f (l 8) (f (f (f (f (l 5) (l 16)) (f (f (f (f (l 1) (l 3)) (l 2)) (f (l 9) (l 15))) (l 12))) (l 7)) (l 13))))),
(f (f (l 2) (l 16)) (f (f (l 13) (f (l 7) (f (f (l 4) (f (l 9) (f (f (f (l 14) (l 11)) (f (f (f (l 12) (f (f (l 17) (l 3)) (l 1))) (l 8)) (f (l 10) (l 5)))) (l 6)))) (l 15)))) (l 0))),
(f (f (l 10) (l 0)) (f (f (f (l 6) (f (l 15) (f (f (f (l 1) (f (l 4) (l 12))) (f (l 17) (f (f (l 5) (l 13)) (f (l 7) (f (f (l 11) (l 3)) (l 2)))))) (l 8)))) (f (l 9) (l 16))) (l 14))),
(f (f (l 0) (l 5)) (f (f (l 13) (f (f (f (l 1) (f (l 2) (l 11))) (f (l 6) (l 17))) (l 4))) (f (f (f (l 7) (f (f (l 8) (f (l 16) (f (l 10) (f (l 12) (l 3))))) (l 14))) (l 9)) (l 15))))] (by decide +kernel)
def part1188 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part1188 : Found part1188 :=
  batch [
(f (l 1) (f (f (f (l 14) (l 7)) (f (l 6) (f (l 16) (f (f (l 13) (f (f (l 3) (f (l 11) (l 4))) (l 8))) (f (l 15) (f (l 5) (f (f (f (l 12) (l 0)) (l 10)) (f (l 17) (l 9))))))))) (l 2))),
(f (f (l 12) (l 4)) (f (f (l 15) (f (f (f (l 13) (f (f (f (l 10) (f (l 11) (l 2))) (l 16)) (l 6))) (l 14)) (f (f (l 7) (f (f (l 3) (f (l 0) (l 5))) (l 9))) (f (l 8) (l 17))))) (l 1))),
(f (f (l 11) (f (l 10) (f (l 15) (l 1)))) (f (l 4) (f (f (f (f (l 5) (f (f (f (l 9) (l 12)) (l 0)) (l 17))) (l 14)) (f (f (f (l 2) (l 3)) (f (l 16) (l 7))) (f (l 6) (l 13)))) (l 8)))),
(f (f (f (f (f (f (f (f (f (l 15) (f (f (l 3) (f (l 1) (l 7))) (l 6))) (l 13)) (f (l 2) (f (l 4) (l 12)))) (l 16)) (l 9)) (l 14)) (l 5)) (l 8)) (f (f (l 10) (f (l 0) (l 11))) (l 17)))] (by decide +kernel)
def part1192 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1192 : Found part1192 :=
  batch [
(f (f (f (l 8) (l 14)) (f (f (l 6) (f (f (l 9) (l 12)) (l 1))) (l 7))) (f (f (l 17) (f (f (f (l 11) (f (f (l 2) (f (l 0) (l 3))) (f (l 13) (l 5)))) (f (l 16) (l 4))) (l 15))) (l 10))),
(f (f (f (f (f (f (f (l 15) (l 9)) (f (f (l 17) (f (f (l 11) (l 2)) (l 0))) (l 13))) (l 14)) (l 6)) (f (l 4) (l 10))) (l 7)) (f (f (f (l 1) (f (l 16) (l 3))) (f (l 12) (l 5))) (l 8))),
(f (l 12) (f (l 0) (f (l 11) (f (l 7) (f (l 15) (f (f (l 13) (f (f (f (f (l 10) (l 9)) (f (f (f (l 2) (f (l 1) (l 3))) (f (l 4) (l 14))) (f (l 16) (l 5)))) (l 17)) (l 8))) (l 6))))))),
(f (f (l 7) (l 10)) (f (l 1) (f (f (f (l 4) (f (l 12) (f (f (f (l 3) (l 0)) (f (l 16) (l 6))) (l 9)))) (f (l 17) (f (f (f (l 14) (l 2)) (f (l 8) (l 11))) (f (l 13) (l 5))))) (l 15))))] (by decide +kernel)
def part1196 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part1196 : Found part1196 :=
  batch [
(f (f (l 14) (f (f (l 12) (f (l 16) (f (l 2) (f (l 0) (l 4))))) (l 7))) (f (f (f (l 5) (f (l 8) (f (l 10) (f (l 13) (l 1))))) (f (f (l 6) (f (l 9) (f (l 3) (l 11)))) (l 15))) (l 17))),
(f (f (l 9) (f (f (f (l 2) (f (l 3) (l 15))) (l 12)) (l 4))) (f (f (f (f (f (l 0) (l 10)) (f (l 17) (l 8))) (f (f (l 7) (f (l 1) (f (l 11) (l 6)))) (l 16))) (f (l 13) (l 5))) (l 14))),
(f (l 8) (f (f (l 1) (f (l 12) (l 3))) (f (f (f (f (f (f (f (l 15) (f (l 10) (l 0))) (l 7)) (f (f (l 11) (f (l 13) (l 2))) (l 9))) (l 17)) (f (l 16) (l 6))) (l 4)) (f (l 14) (l 5))))),
(f (l 1) (f (f (l 13) (l 9)) (f (f (f (l 8) (f (f (l 15) (f (f (l 11) (l 3)) (l 4))) (l 16))) (f (l 14) (f (l 6) (f (f (l 17) (l 5)) (f (f (l 0) (f (l 2) (l 12))) (l 7)))))) (l 10))))] (by decide +kernel)
def cert059 := ((part1180 ++ part1184) ++ (part1188 ++ (part1192 ++ part1196)))
theorem ok_cert059 : Found cert059 := (Six.append (Six.append ok_part1180 ok_part1184) (Six.append ok_part1188 (Six.append ok_part1192 ok_part1196)))
end Six
