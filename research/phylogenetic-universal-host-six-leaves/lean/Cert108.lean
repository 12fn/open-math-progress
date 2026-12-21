import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part2160 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part2160 : Found part2160 :=
  batch [
(f (f (l 9) (f (l 1) (l 13))) (f (f (f (f (l 12) (f (f (l 10) (f (l 0) (f (l 6) (l 11)))) (l 14))) (f (f (l 16) (l 4)) (l 7))) (f (l 17) (l 3))) (f (f (l 8) (l 2)) (f (l 15) (l 5))))),
(f (l 13) (f (f (f (l 8) (f (l 0) (f (l 11) (l 5)))) (l 17)) (f (f (f (f (l 1) (f (l 12) (l 6))) (f (f (l 10) (l 15)) (l 4))) (f (f (l 16) (l 2)) (l 9))) (f (l 3) (f (l 14) (l 7)))))),
(f (l 1) (f (f (f (f (l 4) (f (f (f (f (f (l 15) (l 6)) (f (f (l 13) (l 5)) (l 12))) (f (l 10) (l 14))) (f (l 3) (l 16))) (f (l 8) (l 2)))) (l 9)) (f (l 17) (f (l 7) (l 0)))) (l 11))),
(f (f (l 6) (l 12)) (f (f (l 16) (f (l 13) (f (f (f (l 7) (f (l 14) (l 4))) (f (f (f (l 5) (f (l 11) (l 0))) (f (f (l 15) (l 1)) (l 10))) (f (l 17) (f (l 8) (l 3))))) (l 9)))) (l 2)))] (by decide +kernel)
def part2164 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part2164 : Found part2164 :=
  batch [
(f (f (f (l 12) (l 8)) (f (l 1) (l 15))) (f (f (l 4) (f (l 10) (f (f (f (f (l 7) (f (l 3) (l 17))) (f (l 14) (f (l 0) (l 5)))) (f (l 2) (l 13))) (l 9)))) (f (f (l 16) (l 6)) (l 11)))),
(f (l 1) (f (f (f (f (f (f (f (f (l 9) (l 11)) (l 4)) (f (f (f (l 15) (l 8)) (f (l 2) (l 5))) (f (l 6) (l 13)))) (l 3)) (l 17)) (l 16)) (f (l 14) (f (l 0) (l 7)))) (f (l 12) (l 10)))),
(f (l 10) (f (f (f (l 16) (f (f (l 4) (f (l 11) (l 6))) (f (l 7) (f (l 14) (l 2))))) (f (f (l 8) (f (l 3) (l 12))) (f (f (l 0) (l 9)) (f (f (l 5) (f (l 1) (l 17))) (l 13))))) (l 15))),
(f (f (l 7) (f (f (f (f (f (l 14) (f (l 0) (f (l 11) (l 5)))) (f (l 9) (l 17))) (l 6)) (l 4)) (l 15))) (f (f (l 3) (f (l 16) (f (l 8) (f (l 1) (l 12))))) (f (f (l 2) (l 10)) (l 13))))] (by decide +kernel)
def part2168 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part2168 : Found part2168 :=
  batch [
(f (f (l 8) (l 15)) (f (f (f (f (f (f (l 6) (l 11)) (l 4)) (l 14)) (l 13)) (f (l 10) (f (l 16) (l 0)))) (f (f (l 9) (f (f (f (f (l 17) (l 5)) (l 2)) (l 1)) (f (l 12) (l 7)))) (l 3)))),
(f (l 16) (f (l 1) (f (f (f (f (f (f (f (l 7) (l 15)) (f (l 13) (f (l 17) (f (l 2) (f (l 5) (l 11)))))) (l 6)) (l 10)) (l 4)) (f (f (l 8) (l 14)) (l 3))) (f (l 9) (f (l 12) (l 0)))))),
(f (l 10) (f (f (l 1) (l 11)) (f (f (f (l 12) (l 2)) (f (f (l 7) (l 16)) (f (f (f (f (f (f (l 5) (l 13)) (l 8)) (f (l 15) (f (l 6) (l 0)))) (f (l 4) (l 9))) (l 17)) (l 3)))) (l 14)))),
(f (l 11) (f (f (l 5) (l 12)) (f (f (f (l 14) (l 10)) (f (l 4) (f (f (l 3) (f (f (f (l 6) (l 15)) (f (l 2) (f (l 8) (f (l 13) (l 0))))) (l 9))) (l 16)))) (f (l 1) (f (l 17) (l 7))))))] (by decide +kernel)
def part2172 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part2172 : Found part2172 :=
  batch [
(f (f (l 14) (f (f (l 0) (l 6)) (l 17))) (f (f (f (l 4) (f (f (f (f (l 13) (f (l 3) (f (l 5) (l 11)))) (l 16)) (f (f (l 15) (l 9)) (l 1))) (l 7))) (l 8)) (f (f (l 10) (l 12)) (l 2)))),
(f (f (l 2) (f (l 5) (l 13))) (f (f (f (f (l 8) (l 0)) (l 17)) (f (l 9) (f (f (f (f (l 12) (f (f (l 6) (l 4)) (l 14))) (f (f (l 16) (l 7)) (l 1))) (f (l 10) (l 15))) (l 3)))) (l 11))),
(f (f (l 9) (f (f (l 16) (f (f (f (l 13) (l 6)) (l 1)) (f (f (f (l 0) (l 11)) (l 8)) (f (l 4) (l 14))))) (l 10))) (f (f (l 17) (f (f (l 15) (l 7)) (f (l 12) (l 3)))) (f (l 5) (l 2)))),
(f (l 11) (f (f (f (l 14) (f (l 2) (l 9))) (f (l 1) (f (f (l 8) (f (f (f (l 7) (f (f (l 6) (l 13)) (f (f (f (l 0) (l 15)) (l 12)) (l 10)))) (l 4)) (l 17))) (f (l 16) (l 3))))) (l 5)))] (by decide +kernel)
def part2176 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10))))) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10))))) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part2176 : Found part2176 :=
  batch [
(f (f (l 16) (f (l 5) (l 0))) (f (f (l 8) (l 13)) (f (f (f (l 3) (f (l 15) (l 9))) (f (f (f (l 7) (f (l 14) (f (l 12) (l 1)))) (f (l 17) (f (f (l 11) (l 10)) (l 4)))) (l 2))) (l 6)))),
(f (l 11) (f (f (f (l 12) (l 9)) (f (l 4) (f (f (f (f (l 8) (f (l 17) (l 2))) (f (l 15) (f (l 0) (l 5)))) (l 14)) (l 3)))) (f (f (f (l 6) (l 1)) (f (l 16) (l 10))) (f (l 13) (l 7))))),
(f (f (l 5) (l 13)) (f (f (f (f (f (l 9) (l 17)) (f (f (l 16) (f (l 2) (f (f (f (l 11) (f (l 12) (l 3))) (l 10)) (f (l 7) (l 14))))) (l 15))) (f (l 4) (l 6))) (f (l 8) (l 0))) (l 1))),
(f (f (f (l 14) (l 0)) (f (l 4) (l 7))) (f (f (f (l 2) (f (l 9) (l 17))) (f (f (l 16) (f (f (f (l 12) (f (l 13) (l 5))) (f (l 8) (l 15))) (l 6))) (l 3))) (f (f (l 11) (l 1)) (l 10))))] (by decide +kernel)
def cert108 := ((part2160 ++ part2164) ++ (part2168 ++ (part2172 ++ part2176)))
theorem ok_cert108 : Found cert108 := (Six.append (Six.append ok_part2160 ok_part2164) (Six.append ok_part2168 (Six.append ok_part2172 ok_part2176)))
end Six
