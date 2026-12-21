import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part2280 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part2280 : Found part2280 :=
  batch [
(f (f (f (l 14) (f (l 3) (l 10))) (f (f (l 0) (l 13)) (l 7))) (f (f (f (l 2) (f (l 15) (l 8))) (f (f (l 5) (l 17)) (f (l 11) (f (f (l 9) (l 12)) (l 4))))) (f (f (l 6) (l 1)) (l 16)))),
(f (l 15) (f (l 0) (f (f (l 8) (f (f (f (f (f (f (f (l 2) (l 11)) (l 14)) (f (l 12) (l 7))) (l 10)) (f (f (l 6) (l 3)) (l 16))) (l 1)) (l 17))) (f (l 5) (f (l 4) (f (l 9) (l 13))))))),
(f (l 2) (f (f (f (l 8) (f (l 12) (l 0))) (f (f (l 3) (f (l 5) (l 14))) (f (f (f (f (l 7) (l 16)) (f (l 4) (f (l 11) (l 10)))) (l 13)) (f (f (l 9) (l 1)) (l 15))))) (f (l 6) (l 17)))),
(f (f (l 0) (l 8)) (f (f (f (f (l 4) (f (l 12) (l 9))) (l 15)) (l 14)) (f (f (l 16) (f (f (f (l 5) (l 13)) (f (l 10) (f (f (f (l 6) (l 11)) (l 2)) (l 17)))) (f (l 7) (l 3)))) (l 1))))] (by decide +kernel)
def part2284 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part2284 : Found part2284 :=
  batch [
(f (f (f (f (l 6) (f (l 12) (l 3))) (l 10)) (f (l 17) (l 0))) (f (f (f (l 1) (l 14)) (l 9)) (f (f (f (f (l 2) (f (l 8) (l 11))) (f (l 15) (l 5))) (f (f (l 13) (l 7)) (l 4))) (l 16)))),
(f (f (l 5) (l 11)) (f (f (l 17) (f (f (f (f (f (f (f (l 14) (l 1)) (f (l 12) (l 0))) (l 6)) (l 10)) (f (l 16) (f (l 4) (l 8)))) (f (l 3) (l 7))) (l 15))) (f (f (l 13) (l 9)) (l 2)))),
(f (l 7) (f (f (f (l 4) (l 12)) (f (f (f (l 2) (f (f (f (f (l 8) (l 0)) (l 17)) (f (l 13) (f (l 5) (l 3)))) (f (l 1) (f (l 11) (l 6))))) (f (l 9) (l 16))) (f (l 10) (l 14)))) (l 15))),
(f (l 13) (f (f (f (f (f (l 16) (l 10)) (l 2)) (f (l 7) (f (l 0) (l 11)))) (f (f (l 1) (f (f (f (f (l 14) (l 8)) (f (l 12) (f (f (l 4) (l 5)) (l 17)))) (l 6)) (l 15))) (l 3))) (l 9)))] (by decide +kernel)
def part2288 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part2288 : Found part2288 :=
  batch [
(f (l 17) (f (f (f (f (f (f (f (l 14) (l 0)) (l 11)) (f (l 5) (l 4))) (l 10)) (f (f (f (f (f (l 3) (f (l 6) (l 13))) (l 12)) (l 16)) (f (l 7) (f (l 15) (l 1)))) (l 9))) (l 8)) (l 2))),
(f (l 8) (f (f (l 17) (f (f (l 16) (f (l 9) (f (l 1) (f (f (f (l 15) (l 6)) (f (l 13) (l 5))) (l 4))))) (f (f (f (f (l 12) (l 0)) (l 10)) (f (f (l 7) (l 11)) (l 14))) (l 3)))) (l 2))),
(f (l 15) (f (f (f (f (f (l 13) (l 10)) (l 3)) (f (f (f (l 16) (l 0)) (f (l 12) (l 7))) (l 6))) (f (f (l 1) (f (f (l 11) (l 9)) (f (f (l 2) (l 5)) (l 14)))) (f (l 17) (l 8)))) (l 4))),
(f (f (f (f (l 9) (f (f (f (l 16) (l 0)) (f (l 6) (l 13))) (l 14))) (f (l 3) (f (l 8) (l 17)))) (f (l 10) (l 4))) (f (f (l 15) (f (l 7) (f (l 1) (l 11)))) (f (l 2) (f (l 5) (l 12)))))] (by decide +kernel)
def part2292 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part2292 : Found part2292 :=
  batch [
(f (l 1) (f (f (f (l 12) (l 7)) (l 11)) (f (l 3) (f (f (f (l 9) (f (l 14) (f (f (l 0) (f (l 13) (l 6))) (f (f (l 5) (l 16)) (l 8))))) (f (f (l 4) (l 10)) (l 17))) (f (l 15) (l 2)))))),
(f (f (f (f (f (l 4) (f (l 8) (f (f (l 16) (f (f (l 2) (f (l 9) (l 11))) (l 13))) (f (f (l 14) (l 1)) (l 6))))) (l 3)) (l 7)) (l 10)) (f (f (f (f (l 12) (l 5)) (l 0)) (l 17)) (l 15))),
(f (f (f (l 8) (l 13)) (f (f (l 1) (f (l 5) (l 12))) (l 14))) (f (f (f (f (f (l 16) (f (l 9) (l 0))) (f (f (l 3) (f (l 15) (l 6))) (l 11))) (f (l 10) (l 2))) (l 17)) (f (l 4) (l 7)))),
(f (f (l 1) (l 5)) (f (f (l 15) (f (f (l 7) (f (f (f (l 17) (l 10)) (l 3)) (f (l 14) (f (l 4) (f (f (l 6) (l 0)) (f (f (f (l 9) (f (l 11) (l 2))) (l 16)) (l 13))))))) (l 12))) (l 8)))] (by decide +kernel)
def part2296 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part2296 : Found part2296 :=
  batch [
(f (l 3) (f (f (f (l 0) (f (l 6) (l 15))) (f (f (f (l 8) (f (l 14) (l 4))) (l 11)) (l 17))) (f (f (f (f (f (f (l 5) (l 12)) (l 2)) (f (l 10) (l 13))) (f (l 7) (l 1))) (l 16)) (l 9)))),
(f (f (f (l 15) (f (f (l 11) (l 1)) (l 5))) (l 16)) (f (f (f (l 10) (f (f (f (l 4) (f (l 9) (l 13))) (f (f (l 3) (f (l 6) (l 14))) (f (l 7) (l 12)))) (l 8))) (f (l 0) (l 17))) (l 2))),
(f (f (f (l 4) (f (l 17) (l 9))) (f (f (l 1) (f (l 12) (l 7))) (l 15))) (f (f (f (f (l 3) (f (l 10) (l 13))) (f (f (l 5) (f (l 0) (f (l 6) (l 11)))) (l 16))) (l 8)) (f (l 14) (l 2)))),
(f (f (f (l 9) (f (l 13) (l 1))) (f (f (l 5) (l 12)) (l 11))) (f (f (f (l 8) (l 17)) (f (l 16) (f (l 2) (f (f (l 7) (f (l 0) (f (l 6) (l 14)))) (f (f (l 15) (l 3)) (l 10)))))) (l 4)))] (by decide +kernel)
def cert114 := ((part2280 ++ part2284) ++ (part2288 ++ (part2292 ++ part2296)))
theorem ok_cert114 : Found cert114 := (Six.append (Six.append ok_part2280 ok_part2284) (Six.append ok_part2288 (Six.append ok_part2292 ok_part2296)))
end Six
