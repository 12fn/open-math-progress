import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part2260 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part2260 : Found part2260 :=
  batch [
(f (f (f (l 2) (l 11)) (f (l 14) (l 5))) (f (f (f (f (f (l 13) (f (l 4) (l 7))) (f (f (f (l 10) (l 1)) (f (l 12) (l 6))) (l 17))) (l 8)) (f (f (l 9) (l 3)) (l 15))) (f (l 16) (l 0)))),
(f (f (f (f (f (f (f (f (l 13) (f (f (l 12) (l 9)) (l 14))) (f (l 5) (l 4))) (l 8)) (f (l 10) (l 1))) (f (l 3) (l 17))) (l 15)) (f (l 2) (l 11))) (f (f (l 7) (f (l 0) (l 16))) (l 6))),
(f (f (l 7) (f (f (f (f (f (l 4) (f (l 11) (l 6))) (f (f (l 0) (l 10)) (l 15))) (f (l 12) (l 2))) (l 3)) (f (l 9) (l 16)))) (f (f (f (l 8) (l 17)) (f (l 1) (f (l 13) (l 5)))) (l 14))),
(f (f (f (l 11) (l 9)) (l 3)) (f (f (f (l 16) (f (l 8) (f (f (f (l 4) (f (l 6) (l 12))) (f (l 14) (l 10))) (f (l 7) (f (l 17) (l 0)))))) (f (l 1) (f (l 13) (l 5)))) (f (l 2) (l 15))))] (by decide +kernel)
def part2264 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part2264 : Found part2264 :=
  batch [
(f (f (l 10) (l 2)) (f (f (f (l 4) (f (l 11) (l 8))) (f (f (f (l 1) (f (l 14) (l 6))) (f (f (l 16) (f (l 3) (l 13))) (l 7))) (f (l 15) (l 9)))) (f (f (l 5) (f (l 0) (l 12))) (l 17)))),
(f (l 5) (f (f (l 1) (f (f (l 15) (f (f (l 17) (l 2)) (f (f (l 9) (f (f (f (l 4) (f (l 7) (l 11))) (f (l 14) (l 6))) (f (l 0) (l 12)))) (l 10)))) (f (f (l 3) (l 16)) (l 8)))) (l 13))),
(f (l 13) (f (f (l 8) (f (f (f (l 4) (l 6)) (f (f (l 15) (f (f (l 12) (f (l 9) (f (f (f (l 7) (l 11)) (l 1)) (l 17)))) (f (l 3) (l 10)))) (l 16))) (f (l 2) (f (l 14) (l 5))))) (l 0))),
(f (l 10) (f (f (f (f (l 15) (f (f (f (l 9) (l 16)) (l 4)) (f (f (f (f (l 3) (l 12)) (l 8)) (f (l 11) (f (l 6) (l 14)))) (l 1)))) (f (l 13) (l 7))) (f (f (l 5) (l 0)) (l 17))) (l 2)))] (by decide +kernel)
def part2268 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part2268 : Found part2268 :=
  batch [
(f (f (f (l 10) (l 17)) (f (f (l 4) (f (l 12) (l 5))) (l 13))) (f (f (l 15) (f (l 2) (l 7))) (f (f (f (l 14) (f (f (l 9) (l 11)) (l 3))) (f (l 0) (l 6))) (f (f (l 8) (l 1)) (l 16))))),
(f (l 5) (f (f (f (l 8) (f (f (l 4) (l 13)) (l 11))) (l 16)) (f (f (l 1) (f (f (f (f (l 2) (l 12)) (f (f (l 15) (l 0)) (l 7))) (f (f (l 17) (l 6)) (l 3))) (l 9))) (f (l 14) (l 10))))),
(f (f (l 2) (f (l 9) (l 17))) (f (f (f (f (l 15) (f (l 8) (f (f (l 1) (l 13)) (l 11)))) (l 5)) (f (l 3) (f (l 10) (l 16)))) (f (f (f (l 7) (f (l 0) (l 12))) (f (l 4) (l 14))) (l 6)))),
(f (l 9) (f (f (f (f (f (l 5) (l 11)) (l 4)) (l 14)) (f (f (f (f (l 8) (f (l 0) (l 13))) (f (f (l 6) (l 15)) (l 3))) (f (f (l 17) (l 2)) (l 10))) (f (l 7) (f (l 1) (l 12))))) (l 16)))] (by decide +kernel)
def part2272 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part2272 : Found part2272 :=
  batch [
(f (f (l 15) (f (f (f (l 4) (f (l 14) (l 6))) (f (l 12) (l 8))) (f (l 10) (l 16)))) (f (f (f (l 2) (l 17)) (f (f (f (l 9) (f (f (l 5) (l 13)) (l 1))) (f (l 11) (l 0))) (l 3))) (l 7))),
(f (f (f (l 10) (f (l 14) (l 1))) (f (f (f (l 6) (l 13)) (f (l 16) (f (f (l 4) (l 11)) (l 9)))) (l 7))) (f (f (l 17) (f (l 2) (l 5))) (f (f (l 15) (l 3)) (f (l 8) (f (l 0) (l 12)))))),
(f (l 1) (f (f (l 17) (f (f (f (f (f (l 9) (f (f (f (l 8) (f (l 11) (l 2))) (f (l 14) (f (l 5) (l 0)))) (l 16))) (l 7)) (f (l 15) (l 3))) (f (l 13) (l 4))) (l 6))) (f (l 12) (l 10)))),
(f (f (l 15) (l 4)) (f (l 10) (f (f (f (f (l 1) (f (l 8) (l 11))) (f (l 9) (f (l 5) (f (f (l 3) (f (l 12) (l 7))) (l 14))))) (f (l 16) (l 2))) (f (l 17) (f (l 13) (f (l 6) (l 0)))))))] (by decide +kernel)
def part2276 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part2276 : Found part2276 :=
  batch [
(f (l 7) (f (f (f (f (f (f (f (l 11) (f (l 10) (f (l 17) (l 0)))) (f (l 4) (f (l 5) (l 15)))) (f (l 14) (l 2))) (f (l 1) (f (l 8) (l 12)))) (l 9)) (f (l 3) (f (l 16) (l 6)))) (l 13))),
(f (f (f (f (l 15) (l 2)) (f (f (l 11) (l 5)) (l 3))) (f (f (l 6) (l 14)) (l 4))) (f (f (f (f (l 8) (f (l 12) (l 0))) (f (f (l 7) (l 13)) (f (l 10) (l 1)))) (f (l 16) (l 9))) (l 17))),
(f (f (f (l 10) (f (f (l 8) (l 17)) (f (f (l 14) (f (f (f (f (l 0) (f (l 6) (f (l 11) (l 3)))) (l 1)) (f (l 16) (f (l 7) (l 4)))) (f (l 15) (l 9)))) (l 13)))) (l 5)) (f (l 12) (l 2))),
(f (f (f (f (f (l 16) (l 9)) (f (f (f (l 12) (l 3)) (l 11)) (l 5))) (f (f (l 14) (l 8)) (l 2))) (l 1)) (f (f (f (l 7) (f (l 13) (l 0))) (f (f (l 10) (f (l 15) (l 4))) (l 6))) (l 17)))] (by decide +kernel)
def cert113 := ((part2260 ++ part2264) ++ (part2268 ++ (part2272 ++ part2276)))
theorem ok_cert113 : Found cert113 := (Six.append (Six.append ok_part2260 ok_part2264) (Six.append ok_part2268 (Six.append ok_part2272 ok_part2276)))
end Six
