import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part2340 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part2340 : Found part2340 :=
  batch [
(f (f (l 4) (f (f (f (f (f (l 14) (l 8)) (f (f (f (l 12) (l 5)) (l 1)) (l 16))) (l 13)) (l 9)) (l 3))) (f (f (f (f (l 0) (l 17)) (f (f (l 2) (l 11)) (l 10))) (f (l 15) (l 6))) (l 7))),
(f (f (f (f (l 13) (f (l 6) (l 1))) (f (l 16) (f (l 10) (f (l 12) (l 4))))) (l 7)) (f (f (f (f (l 15) (l 3)) (f (f (f (l 11) (f (l 14) (l 0))) (f (l 8) (l 17))) (l 5))) (l 2)) (l 9))),
(f (f (f (f (f (f (l 9) (f (l 13) (l 0))) (f (l 2) (l 16))) (f (f (l 5) (l 17)) (l 4))) (l 8)) (l 10)) (f (f (f (l 3) (f (l 7) (l 12))) (l 15)) (f (f (l 1) (f (l 11) (l 6))) (l 14)))),
(f (f (f (f (l 15) (l 9)) (l 3)) (f (l 5) (f (l 12) (l 0)))) (f (f (f (f (l 13) (f (f (l 14) (f (l 1) (l 11))) (l 8))) (l 7)) (f (l 4) (f (l 16) (l 10)))) (f (f (l 2) (l 17)) (l 6))))] (by decide +kernel)
def part2344 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part2344 : Found part2344 :=
  batch [
(f (f (f (l 3) (l 5)) (f (f (f (f (f (l 6) (l 14)) (f (f (l 11) (l 10)) (l 4))) (f (f (l 1) (l 8)) (l 17))) (l 16)) (l 2))) (f (f (l 9) (l 13)) (f (f (f (l 0) (l 12)) (l 7)) (l 15)))),
(f (f (f (f (f (l 5) (l 12)) (l 2)) (f (l 14) (l 9))) (f (f (f (f (l 7) (l 4)) (l 17)) (f (f (f (l 8) (f (l 15) (f (l 11) (l 1)))) (l 13)) (l 6))) (l 3))) (f (f (l 10) (l 0)) (l 16))),
(f (f (l 6) (f (f (l 14) (f (l 0) (l 8))) (f (l 2) (l 13)))) (f (f (f (f (l 5) (f (f (l 11) (l 1)) (l 12))) (f (l 17) (l 9))) (f (l 15) (f (l 3) (l 7)))) (f (f (l 16) (l 10)) (l 4)))),
(f (f (f (f (l 4) (l 12)) (l 8)) (f (l 16) (l 6))) (f (f (l 2) (f (f (f (f (l 7) (l 17)) (f (f (l 11) (l 9)) (l 0))) (f (f (l 13) (l 5)) (l 3))) (l 15))) (f (l 14) (f (l 10) (l 1)))))] (by decide +kernel)
def part2348 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part2348 : Found part2348 :=
  batch [
(f (f (l 5) (l 1)) (f (f (f (l 3) (f (f (f (l 6) (l 16)) (f (f (l 12) (l 9)) (f (l 11) (l 0)))) (f (f (l 8) (l 15)) (l 4)))) (f (f (f (l 10) (l 17)) (l 2)) (f (l 13) (l 7)))) (l 14))),
(f (l 17) (f (f (f (f (f (f (l 15) (l 8)) (l 3)) (f (f (f (f (l 0) (f (l 7) (l 14))) (f (l 12) (l 10))) (f (f (l 16) (l 6)) (l 4))) (l 2))) (l 9)) (f (f (l 1) (l 11)) (l 13))) (l 5))),
(f (l 2) (f (l 15) (f (f (f (f (f (l 16) (l 9)) (l 4)) (f (f (l 12) (l 0)) (l 6))) (f (f (f (f (l 1) (f (l 10) (l 11))) (l 17)) (f (l 5) (l 13))) (f (l 3) (f (l 14) (l 8))))) (l 7)))),
(f (l 9) (f (f (f (f (l 7) (l 14)) (f (l 8) (l 2))) (f (l 16) (f (f (l 3) (f (l 17) (f (l 6) (f (f (l 4) (f (l 12) (l 10))) (f (f (l 13) (l 5)) (l 0)))))) (l 15)))) (f (l 1) (l 11))))] (by decide +kernel)
def part2352 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (l 5)))))) (f (f (l 6) (f (l 7) (f (l 8) (f (l 9) (f (l 10) (l 11)))))) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (l 5)))))) (f (f (l 6) (f (l 7) (f (l 8) (f (l 9) (f (l 10) (l 11)))))) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part2352 : Found part2352 :=
  batch [
(f (l 2) (f (f (f (f (l 11) (l 4)) (l 10)) (f (f (l 13) (f (l 8) (f (l 17) (l 0)))) (l 7))) (f (f (f (f (f (l 5) (f (l 1) (f (l 14) (l 9)))) (l 12)) (l 16)) (f (l 15) (l 6))) (l 3)))),
(f (f (l 1) (f (l 11) (l 10))) (f (f (l 16) (l 5)) (f (f (l 17) (f (f (f (f (l 0) (f (l 14) (l 8))) (f (l 3) (f (l 7) (l 13)))) (f (l 9) (f (l 12) (l 2)))) (l 4))) (f (l 6) (l 15))))),
(f (l 13) (f (f (l 9) (f (f (l 15) (l 6)) (f (f (f (f (f (f (l 8) (l 3)) (l 14)) (f (l 0) (l 12))) (f (f (l 5) (l 7)) (l 17))) (f (l 4) (l 11))) (f (l 16) (f (l 10) (l 1)))))) (l 2))),
(f (l 10) (f (f (f (l 7) (f (f (l 8) (l 4)) (f (l 14) (l 6)))) (f (l 5) (f (f (f (f (f (l 11) (f (l 13) (l 1))) (l 17)) (l 3)) (l 15)) (f (l 16) (f (l 2) (l 9)))))) (f (l 12) (l 0))))] (by decide +kernel)
def part2356 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (l 5)))))) (f (f (l 6) (f (l 7) (f (l 8) (f (l 9) (f (l 10) (l 11)))))) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (l 5)))))) (f (f (l 6) (f (l 7) (f (l 8) (f (l 9) (f (l 10) (l 11)))))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (l 5)))))) (f (f (l 6) (f (l 7) (f (l 8) (f (l 9) (f (l 10) (l 11)))))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (l 5)))))) (f (f (l 6) (f (l 7) (f (l 8) (f (l 9) (f (l 10) (l 11)))))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))]
theorem ok_part2356 : Found part2356 :=
  batch [
(f (f (f (l 16) (f (f (f (f (l 2) (l 11)) (f (f (f (l 13) (l 6)) (l 9)) (f (l 3) (l 8)))) (f (l 17) (f (l 0) (l 10)))) (l 4))) (l 14)) (f (f (f (l 12) (l 7)) (l 5)) (f (l 1) (l 15)))),
(f (f (l 8) (f (l 2) (l 13))) (f (l 14) (f (l 7) (f (f (f (l 15) (f (f (l 17) (l 5)) (f (f (f (l 3) (l 11)) (f (f (l 1) (l 12)) (l 0))) (l 6)))) (f (l 9) (l 16))) (f (l 4) (l 10)))))),
(f (f (l 15) (f (l 4) (l 7))) (f (l 6) (f (f (f (l 11) (f (l 16) (l 3))) (f (f (f (l 14) (f (l 5) (l 10))) (f (f (f (l 2) (l 17)) (l 8)) (f (l 13) (l 1)))) (l 9))) (f (l 0) (l 12))))),
(f (l 5) (f (l 14) (f (f (f (f (f (l 13) (f (f (l 7) (l 1)) (f (f (l 15) (l 8)) (l 3)))) (f (l 17) (l 10))) (l 4)) (l 9)) (f (f (f (l 16) (l 6)) (f (l 2) (l 12))) (f (l 0) (l 11))))))] (by decide +kernel)
def cert117 := ((part2340 ++ part2344) ++ (part2348 ++ (part2352 ++ part2356)))
theorem ok_cert117 : Found cert117 := (Six.append (Six.append ok_part2340 ok_part2344) (Six.append ok_part2348 (Six.append ok_part2352 ok_part2356)))
end Six
