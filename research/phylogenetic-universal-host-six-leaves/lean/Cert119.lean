import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part2380 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (l 5))))) (f (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (f (l 10) (l 11))))) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (l 5))))) (f (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (f (l 10) (l 11))))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (l 5))))) (f (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (f (l 10) (l 11))))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (l 5))))) (f (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (f (l 10) (l 11))))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))]
theorem ok_part2380 : Found part2380 :=
  batch [
(f (l 14) (f (f (l 2) (f (f (f (f (l 4) (f (l 10) (l 16))) (f (f (f (f (l 15) (l 6)) (f (l 12) (l 11))) (f (l 7) (f (l 13) (l 3)))) (f (l 5) (l 9)))) (l 1)) (l 17))) (f (l 8) (l 0)))),
(f (f (l 11) (l 1)) (f (f (f (f (l 13) (l 8)) (l 3)) (f (f (f (f (l 17) (l 10)) (l 2)) (f (f (l 15) (f (f (f (l 5) (l 7)) (l 16)) (l 12))) (l 0))) (l 9))) (f (f (l 14) (l 6)) (l 4)))),
(f (l 8) (f (f (l 17) (f (f (f (f (f (l 15) (f (l 1) (l 6))) (f (l 9) (l 3))) (f (l 4) (f (l 7) (l 13)))) (f (l 2) (f (l 16) (l 10)))) (f (l 12) (f (l 14) (f (l 5) (l 11)))))) (l 0))),
(f (f (f (l 17) (f (f (f (l 1) (l 8)) (l 12)) (f (l 5) (l 6)))) (f (l 13) (l 10))) (f (f (f (f (l 2) (f (l 16) (l 7))) (f (f (l 9) (f (l 0) (l 14))) (f (l 15) (l 4)))) (l 3)) (l 11)))] (by decide +kernel)
def part2384 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (l 5))))) (f (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (f (l 10) (l 11))))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (l 5))))) (f (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (f (l 10) (l 11))))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (l 5))))) (f (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (f (l 10) (l 11))))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (l 5))))) (f (f (f (l 6) (l 7)) (f (f (l 8) (l 9)) (f (l 10) (l 11)))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part2384 : Found part2384 :=
  batch [
(f (l 9) (f (f (f (f (f (l 4) (l 13)) (l 11)) (f (l 0) (l 17))) (f (l 3) (f (l 14) (l 7)))) (f (f (f (f (l 2) (f (l 6) (l 16))) (f (l 10) (l 1))) (f (l 5) (f (l 12) (l 8)))) (l 15)))),
(f (l 4) (f (l 7) (f (f (f (f (f (f (f (l 2) (f (l 8) (l 13))) (f (f (l 6) (l 1)) (l 17))) (f (l 5) (l 14))) (f (l 3) (l 11))) (f (l 9) (l 15))) (f (l 10) (f (l 0) (l 12)))) (l 16)))),
(f (f (f (f (f (f (f (l 9) (f (l 3) (l 13))) (f (l 5) (f (l 15) (f (l 6) (l 0))))) (l 4)) (l 11)) (l 10)) (f (f (f (l 14) (l 1)) (l 8)) (l 16))) (f (f (f (l 12) (l 7)) (l 2)) (l 17))),
(f (f (l 5) (l 10)) (f (f (f (f (f (f (l 4) (f (l 11) (l 13))) (l 1)) (f (l 15) (f (l 7) (l 3)))) (l 17)) (l 9)) (f (f (f (f (l 0) (l 12)) (l 8)) (f (l 2) (f (l 6) (l 16)))) (l 14))))] (by decide +kernel)
def part2388 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (l 5))))) (f (f (f (l 6) (l 7)) (f (f (l 8) (l 9)) (f (l 10) (l 11)))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (l 5))))) (f (f (f (l 6) (f (l 7) (l 8))) (f (l 9) (f (l 10) (l 11)))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (l 5))))) (f (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (f (l 10) (l 11))))) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (l 5))))) (f (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (f (l 10) (l 11))))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part2388 : Found part2388 :=
  batch [
(f (l 13) (f (f (l 9) (f (f (f (l 15) (l 7)) (f (f (l 4) (l 14)) (l 11))) (f (f (f (f (l 10) (l 5)) (f (f (l 12) (f (l 0) (l 6))) (l 16))) (f (l 3) (f (l 8) (l 17)))) (l 2)))) (l 1))),
(f (l 1) (f (f (l 7) (f (f (f (l 3) (f (f (f (l 11) (f (l 0) (l 17))) (f (f (l 4) (l 14)) (l 8))) (f (f (l 2) (l 12)) (l 6)))) (f (l 9) (l 15))) (f (f (l 16) (l 10)) (l 5)))) (l 13))),
(f (f (f (l 8) (f (l 6) (l 1))) (l 11)) (f (f (f (f (f (f (f (l 3) (f (l 5) (f (f (l 7) (f (l 2) (l 13))) (f (l 12) (l 0))))) (l 10)) (l 16)) (f (l 4) (l 15))) (l 14)) (l 17)) (l 9))),
(f (l 4) (f (f (f (f (f (l 7) (l 12)) (l 2)) (l 17)) (f (l 14) (f (l 11) (l 0)))) (f (f (f (f (l 5) (f (l 13) (l 10))) (f (f (f (l 1) (l 9)) (f (l 15) (l 6))) (l 8))) (l 16)) (l 3))))] (by decide +kernel)
def part2392 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (l 5))))) (f (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (f (l 10) (l 11))))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (l 5))))) (f (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (f (l 10) (l 11))))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (l 5))))) (f (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (f (l 10) (l 11))))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (l 5))))) (f (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (f (l 10) (l 11))))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part2392 : Found part2392 :=
  batch [
(f (f (l 16) (f (l 6) (l 0))) (f (f (f (f (f (f (f (l 10) (l 13)) (l 4)) (f (f (l 1) (l 7)) (l 15))) (f (l 17) (f (l 9) (l 3)))) (l 14)) (f (f (l 11) (l 12)) (l 5))) (f (l 2) (l 8)))),
(f (f (f (l 12) (l 6)) (l 2)) (f (f (f (f (f (f (l 7) (l 14)) (l 1)) (f (l 9) (f (l 15) (l 0)))) (f (l 10) (f (l 4) (l 16)))) (f (f (l 13) (l 3)) (l 11))) (f (l 8) (f (l 5) (l 17))))),
(f (f (f (l 9) (l 16)) (f (f (l 0) (f (l 13) (f (l 2) (l 7)))) (l 10))) (f (f (l 4) (l 15)) (f (f (f (f (l 11) (f (f (l 12) (l 6)) (l 1))) (l 17)) (f (l 14) (f (l 8) (l 5)))) (l 3)))),
(f (f (f (f (l 4) (l 10)) (f (f (f (f (f (l 17) (f (l 5) (l 7))) (l 13)) (f (l 2) (l 9))) (f (l 14) (l 3))) (l 11))) (l 15)) (f (f (f (l 16) (f (l 0) (l 6))) (l 12)) (f (l 1) (l 8))))] (by decide +kernel)
def part2396 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (l 5))))) (f (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (f (l 10) (l 11))))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (l 5))))) (f (f (f (l 6) (l 7)) (f (f (l 8) (l 9)) (f (l 10) (l 11)))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (l 5))))) (f (f (f (l 6) (l 7)) (f (f (l 8) (l 9)) (f (l 10) (l 11)))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (l 5))))) (f (f (f (l 6) (f (l 7) (l 8))) (f (l 9) (f (l 10) (l 11)))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))]
theorem ok_part2396 : Found part2396 :=
  batch [
(f (f (l 16) (f (f (f (f (f (f (l 15) (f (l 0) (l 6))) (f (l 10) (l 4))) (f (f (l 17) (l 8)) (l 1))) (l 3)) (f (l 11) (l 13))) (f (l 9) (f (l 14) (l 5))))) (f (f (l 7) (l 12)) (l 2))),
(f (f (l 5) (f (f (f (f (l 14) (l 6)) (f (f (l 4) (l 12)) (l 10))) (f (l 2) (f (l 9) (l 16)))) (f (f (l 8) (l 3)) (l 17)))) (f (f (f (l 13) (l 0)) (l 11)) (f (f (l 7) (l 1)) (l 15)))),
(f (f (f (f (f (l 13) (f (l 7) (l 0))) (f (l 16) (f (l 10) (l 5)))) (l 15)) (f (l 9) (l 17))) (f (f (f (l 4) (f (l 1) (f (l 6) (l 12)))) (f (f (f (l 14) (l 8)) (l 3)) (l 2))) (l 11))),
(f (f (f (f (l 11) (l 14)) (f (l 3) (f (l 8) (l 17)))) (f (f (f (l 4) (f (l 15) (l 10))) (f (f (l 16) (f (l 6) (l 1))) (f (l 13) (f (l 9) (l 0))))) (l 5))) (f (l 7) (f (l 12) (l 2))))] (by decide +kernel)
def cert119 := ((part2380 ++ part2384) ++ (part2388 ++ (part2392 ++ part2396)))
theorem ok_cert119 : Found cert119 := (Six.append (Six.append ok_part2380 ok_part2384) (Six.append ok_part2388 (Six.append ok_part2392 ok_part2396)))
end Six
