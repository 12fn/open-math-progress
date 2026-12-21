import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part2240 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part2240 : Found part2240 :=
  batch [
(f (f (l 17) (l 0)) (f (f (f (f (l 10) (f (f (l 8) (f (l 12) (f (l 3) (l 13)))) (f (l 16) (l 6)))) (f (l 14) (l 2))) (f (f (l 4) (l 15)) (l 7))) (f (l 9) (f (l 1) (f (l 11) (l 5)))))),
(f (f (l 2) (l 17)) (f (f (f (l 3) (l 8)) (f (f (f (l 16) (l 9)) (f (l 11) (f (f (l 5) (l 13)) (l 1)))) (l 6))) (f (f (f (l 10) (f (l 12) (l 0))) (f (l 4) (l 15))) (f (l 7) (l 14))))),
(f (l 1) (f (f (f (f (f (l 17) (f (f (f (l 16) (f (f (l 6) (l 12)) (l 4))) (f (l 14) (f (l 3) (l 8)))) (l 15))) (l 10)) (f (f (l 9) (l 11)) (l 2))) (f (l 13) (f (l 5) (l 0)))) (l 7))),
(f (f (l 2) (l 13)) (f (f (f (f (l 15) (f (f (l 11) (l 9)) (l 3))) (f (l 0) (l 5))) (f (f (f (f (l 14) (f (l 6) (l 1))) (f (f (l 12) (l 4)) (l 10))) (l 16)) (f (l 17) (l 8)))) (l 7)))] (by decide +kernel)
def part2244 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10))))) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10))))) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10))))) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10))))) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part2244 : Found part2244 :=
  batch [
(f (l 1) (f (f (f (l 8) (l 14)) (f (f (f (l 10) (f (l 16) (l 3))) (f (f (f (l 9) (f (f (f (l 11) (l 4)) (l 7)) (f (l 15) (l 0)))) (f (l 6) (l 2))) (l 17))) (l 13))) (f (l 12) (l 5)))),
(f (f (f (f (f (l 14) (l 4)) (f (l 7) (l 12))) (f (l 16) (f (l 0) (l 5)))) (f (l 10) (l 1))) (f (f (f (l 2) (l 9)) (f (f (l 6) (f (f (f (l 3) (l 13)) (l 11)) (l 8))) (l 17))) (l 15))),
(f (l 13) (f (f (l 16) (f (f (f (l 4) (f (l 8) (f (f (f (l 15) (l 7)) (f (l 1) (f (l 11) (l 9)))) (f (l 14) (l 0))))) (f (l 2) (f (l 17) (l 6)))) (l 10))) (f (f (l 12) (l 5)) (l 3)))),
(f (f (f (l 2) (l 6)) (l 14)) (f (f (f (f (l 10) (f (f (f (f (f (l 4) (l 9)) (f (l 12) (l 7))) (f (l 11) (l 1))) (l 17)) (f (l 15) (l 8)))) (f (l 3) (l 16))) (l 5)) (f (l 0) (l 13))))] (by decide +kernel)
def part2248 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10))))) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10))))) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part2248 : Found part2248 :=
  batch [
(f (f (l 11) (l 5)) (f (l 2) (f (f (f (f (l 12) (l 0)) (l 9)) (f (f (f (f (l 10) (f (l 6) (f (l 13) (l 3)))) (f (l 8) (f (l 17) (f (l 1) (l 7))))) (l 14)) (f (l 16) (l 4)))) (l 15)))),
(f (f (f (f (l 4) (f (l 7) (l 12))) (f (f (l 11) (f (l 13) (l 2))) (f (l 15) (l 10)))) (l 8)) (f (l 9) (f (f (l 16) (f (f (l 14) (f (l 5) (l 0))) (f (l 6) (f (l 1) (l 17))))) (l 3)))),
(f (f (f (l 2) (f (f (f (l 3) (f (l 17) (l 7))) (f (f (l 10) (f (l 13) (l 0))) (l 11))) (l 15))) (f (l 8) (l 4))) (f (f (f (f (l 9) (f (l 14) (f (l 1) (l 5)))) (l 12)) (l 16)) (l 6))),
(f (f (f (l 9) (l 16)) (f (f (f (l 3) (f (l 15) (l 5))) (f (f (l 12) (l 0)) (l 6))) (l 1))) (f (f (f (f (f (f (l 2) (l 11)) (f (l 4) (l 17))) (f (l 13) (l 7))) (l 10)) (l 8)) (l 14)))] (by decide +kernel)
def part2252 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part2252 : Found part2252 :=
  batch [
(f (l 2) (f (f (f (l 8) (f (f (f (f (l 12) (l 1)) (f (l 6) (l 15))) (f (l 5) (l 14))) (f (l 3) (f (l 10) (l 13))))) (f (f (f (l 11) (l 0)) (l 9)) (f (l 16) (l 4)))) (f (l 17) (l 7)))),
(f (f (f (l 6) (l 14)) (l 2)) (f (f (l 17) (f (l 13) (l 5))) (f (f (f (l 3) (l 16)) (f (f (f (f (l 1) (l 9)) (f (l 12) (l 0))) (f (l 11) (f (l 4) (l 7)))) (l 8))) (f (l 10) (l 15))))),
(f (l 17) (f (f (f (l 15) (l 10)) (f (l 4) (f (l 13) (l 5)))) (f (f (f (f (f (l 6) (f (l 0) (l 12))) (f (l 9) (f (l 1) (l 14)))) (f (f (l 8) (l 11)) (l 3))) (f (l 16) (l 2))) (l 7)))),
(f (f (f (l 7) (f (l 11) (l 2))) (f (l 16) (f (f (f (f (l 5) (f (l 0) (l 14))) (f (l 17) (f (l 4) (f (l 9) (l 13))))) (f (l 1) (l 8))) (l 15)))) (f (f (l 10) (l 12)) (f (l 3) (l 6))))] (by decide +kernel)
def part2256 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part2256 : Found part2256 :=
  batch [
(f (f (f (f (l 12) (l 0)) (l 5)) (f (l 17) (l 2))) (f (f (l 15) (f (f (f (l 8) (f (f (l 3) (l 6)) (l 16))) (f (l 1) (f (l 11) (l 7)))) (f (l 14) (f (l 4) (l 10))))) (f (l 9) (l 13)))),
(f (l 17) (f (f (f (f (l 3) (f (l 12) (l 7))) (l 14)) (f (f (f (f (f (f (l 13) (l 6)) (l 1)) (f (f (l 11) (l 9)) (l 4))) (l 16)) (f (f (l 15) (l 2)) (l 8))) (l 10))) (f (l 5) (l 0)))),
(f (l 7) (f (f (f (f (f (f (l 16) (f (f (f (l 9) (l 0)) (l 12)) (l 11))) (f (l 6) (l 2))) (l 15)) (f (f (l 10) (l 4)) (l 17))) (f (f (l 13) (l 8)) (f (l 3) (f (l 14) (l 5))))) (l 1))),
(f (l 16) (f (l 6) (f (f (f (l 9) (f (l 3) (f (l 13) (l 5)))) (f (l 15) (f (f (f (f (l 8) (f (l 12) (l 0))) (f (f (l 10) (l 11)) (f (l 4) (l 14)))) (l 17)) (l 2)))) (f (l 7) (l 1)))))] (by decide +kernel)
def cert112 := ((part2240 ++ part2244) ++ (part2248 ++ (part2252 ++ part2256)))
theorem ok_cert112 : Found cert112 := (Six.append (Six.append ok_part2240 ok_part2244) (Six.append ok_part2248 (Six.append ok_part2252 ok_part2256)))
end Six
