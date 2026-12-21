import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part2120 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part2120 : Found part2120 :=
  batch [
(f (l 0) (f (f (f (f (f (l 16) (f (l 7) (f (l 12) (l 4)))) (f (f (f (f (f (l 3) (l 17)) (f (l 6) (l 10))) (f (l 8) (l 13))) (f (l 15) (f (l 5) (l 2)))) (l 1))) (l 11)) (l 9)) (l 14))),
(f (l 2) (f (l 17) (f (f (f (f (l 3) (f (l 9) (l 16))) (f (f (f (l 6) (f (l 1) (l 11))) (l 14)) (l 13))) (f (l 8) (f (f (f (l 0) (l 5)) (l 15)) (f (l 10) (f (l 4) (l 12)))))) (l 7)))),
(f (f (l 14) (l 1)) (f (f (l 10) (f (l 13) (l 5))) (f (f (l 8) (f (f (f (f (f (l 6) (f (f (l 2) (l 12)) (l 11))) (f (l 9) (f (l 16) (l 3)))) (f (l 7) (l 4))) (l 15)) (l 17))) (l 0)))),
(f (l 14) (f (l 8) (f (f (f (f (f (l 11) (l 0)) (l 7)) (l 15)) (f (l 17) (f (f (f (l 4) (f (l 16) (l 5))) (f (f (f (l 10) (f (l 2) (l 13))) (f (l 6) (l 12))) (l 9))) (l 3)))) (l 1))))] (by decide +kernel)
def part2124 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part2124 : Found part2124 :=
  batch [
(f (f (f (l 15) (l 3)) (f (f (l 13) (l 5)) (l 10))) (f (f (f (f (f (l 2) (f (l 12) (l 6))) (f (f (l 4) (l 16)) (f (l 7) (l 11)))) (f (l 1) (l 9))) (f (l 8) (l 17))) (f (l 0) (l 14)))),
(f (l 17) (f (l 5) (f (f (l 4) (l 11)) (f (f (f (f (f (f (l 9) (f (l 12) (l 3))) (f (f (l 16) (f (l 2) (l 10))) (l 6))) (l 15)) (f (l 7) (l 1))) (f (l 14) (f (l 0) (l 8)))) (l 13))))),
(f (f (f (f (l 4) (f (l 14) (l 9))) (f (f (f (l 12) (l 2)) (f (l 11) (f (l 15) (l 5)))) (l 3))) (l 7)) (f (f (f (l 13) (f (l 1) (f (l 6) (l 10)))) (l 17)) (f (f (l 16) (l 0)) (l 8)))),
(f (l 6) (f (f (f (f (f (l 5) (l 10)) (l 1)) (f (f (l 17) (f (f (f (f (f (l 0) (l 12)) (l 8)) (l 16)) (f (l 13) (f (l 7) (l 2)))) (l 15))) (l 3))) (l 9)) (f (f (l 4) (l 14)) (l 11))))] (by decide +kernel)
def part2128 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part2128 : Found part2128 :=
  batch [
(f (f (l 6) (l 13)) (f (f (l 2) (f (f (f (f (l 8) (l 10)) (l 4)) (l 16)) (f (f (f (f (f (l 12) (f (l 14) (l 0))) (f (l 1) (f (l 17) (l 5)))) (f (l 9) (l 15))) (l 7)) (l 3)))) (l 11))),
(f (f (f (f (l 17) (f (l 7) (f (l 12) (l 0)))) (f (f (l 13) (f (l 1) (l 8))) (l 11))) (l 3)) (f (f (f (l 15) (l 5)) (f (f (f (l 14) (l 4)) (f (l 10) (l 9))) (f (l 6) (l 16)))) (l 2))),
(f (f (l 16) (f (l 10) (l 2))) (f (f (f (l 13) (f (f (l 9) (l 14)) (l 4))) (f (f (f (f (f (f (l 12) (l 1)) (l 7)) (l 15)) (f (f (l 11) (f (l 0) (l 5))) (l 17))) (l 8)) (l 3))) (l 6))),
(f (l 16) (f (f (l 2) (f (l 13) (f (f (l 15) (f (l 7) (l 0))) (f (f (l 3) (f (f (l 11) (l 9)) (f (f (f (l 1) (l 12)) (l 5)) (f (f (l 8) (f (l 4) (l 14))) (l 10))))) (l 17))))) (l 6)))] (by decide +kernel)
def part2132 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part2132 : Found part2132 :=
  batch [
(f (f (l 1) (f (f (l 12) (f (f (l 9) (l 11)) (f (f (f (l 4) (f (l 14) (l 7))) (l 5)) (l 8)))) (l 17))) (f (f (f (l 16) (f (l 6) (f (l 10) (l 3)))) (f (l 13) (f (l 0) (l 15)))) (l 2))),
(f (f (l 8) (l 17)) (f (f (f (f (l 13) (l 9)) (l 1)) (f (f (f (l 7) (l 12)) (l 3)) (f (l 14) (l 5)))) (f (f (l 4) (f (f (l 11) (l 0)) (f (f (l 2) (l 10)) (f (l 6) (l 15))))) (l 16)))),
(f (f (f (f (l 1) (l 5)) (f (f (l 13) (f (l 9) (f (l 4) (l 11)))) (l 12))) (f (l 2) (f (l 7) (l 10)))) (f (f (l 14) (f (l 8) (f (l 16) (l 0)))) (f (f (l 3) (l 15)) (f (l 17) (l 6))))),
(f (f (f (l 2) (l 12)) (f (l 16) (l 5))) (f (f (f (l 7) (f (f (f (f (l 4) (f (f (l 14) (f (l 6) (l 10))) (l 11))) (l 17)) (f (l 0) (f (l 9) (l 15)))) (l 3))) (f (l 1) (l 8))) (l 13)))] (by decide +kernel)
def part2136 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part2136 : Found part2136 :=
  batch [
(f (f (l 15) (f (f (f (f (l 13) (l 8)) (f (l 2) (l 11))) (l 16)) (f (l 3) (l 6)))) (f (l 9) (f (f (f (l 0) (f (l 5) (l 12))) (f (f (f (l 7) (l 10)) (l 1)) (f (l 4) (l 14)))) (l 17)))),
(f (f (f (l 3) (l 14)) (f (f (f (l 8) (f (l 2) (l 10))) (f (l 5) (l 16))) (f (l 12) (l 0)))) (f (f (f (f (l 4) (l 11)) (f (l 15) (l 6))) (f (f (l 13) (l 1)) (l 9))) (f (l 17) (l 7)))),
(f (f (l 2) (f (l 9) (l 14))) (f (f (f (f (f (l 12) (l 7)) (f (l 0) (l 11))) (f (l 5) (l 17))) (f (l 3) (f (l 16) (l 8)))) (f (f (l 15) (f (f (l 4) (f (l 6) (l 10))) (l 1))) (l 13)))),
(f (f (f (l 3) (f (l 7) (f (f (l 12) (f (l 2) (l 8))) (f (f (l 5) (f (l 10) (l 1))) (l 16))))) (l 4)) (f (f (l 17) (f (f (f (l 14) (l 6)) (f (l 11) (l 0))) (l 13))) (f (l 15) (l 9))))] (by decide +kernel)
def cert106 := ((part2120 ++ part2124) ++ (part2128 ++ (part2132 ++ part2136)))
theorem ok_cert106 : Found cert106 := (Six.append (Six.append ok_part2120 ok_part2124) (Six.append ok_part2128 (Six.append ok_part2132 ok_part2136)))
end Six
