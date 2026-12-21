import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part2020 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part2020 : Found part2020 :=
  batch [
(f (f (l 0) (f (l 5) (l 12))) (f (l 17) (f (f (f (f (f (f (l 7) (f (l 2) (l 14))) (f (f (f (f (l 10) (f (l 11) (l 8))) (l 1)) (l 15)) (l 3))) (l 16)) (f (l 6) (l 4))) (l 13)) (l 9)))),
(f (l 17) (f (f (f (f (f (l 13) (f (l 8) (l 3))) (f (l 11) (l 0))) (f (f (l 2) (l 16)) (l 5))) (f (l 15) (l 9))) (f (f (l 7) (f (l 12) (l 1))) (f (l 14) (f (f (l 6) (l 10)) (l 4)))))),
(f (f (f (l 2) (f (l 15) (l 7))) (f (f (l 12) (f (f (l 5) (f (l 9) (f (l 11) (l 0)))) (l 16))) (l 4))) (f (f (f (f (l 1) (l 17)) (f (l 8) (f (l 3) (l 10)))) (f (l 6) (l 13))) (l 14))),
(f (l 13) (f (f (f (l 3) (f (l 7) (f (f (f (f (l 0) (l 9)) (l 12)) (f (f (l 4) (f (f (l 6) (l 10)) (l 16))) (l 14))) (l 2)))) (f (f (l 1) (l 17)) (l 8))) (f (f (l 15) (l 5)) (l 11))))] (by decide +kernel)
def part2024 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part2024 : Found part2024 :=
  batch [
(f (l 6) (f (f (f (f (f (l 17) (l 2)) (l 8)) (f (f (f (l 16) (f (l 7) (f (f (l 10) (l 1)) (l 9)))) (f (l 11) (l 4))) (l 15))) (f (f (l 3) (l 5)) (l 14))) (f (f (l 13) (l 0)) (l 12)))),
(f (f (f (l 8) (l 14)) (f (l 12) (l 4))) (f (f (l 1) (l 6)) (f (f (f (l 15) (l 3)) (f (f (f (f (l 16) (l 0)) (l 5)) (f (f (l 10) (l 13)) (l 11))) (l 9))) (f (f (l 2) (l 17)) (l 7))))),
(f (f (l 5) (f (l 13) (l 10))) (f (f (l 11) (l 4)) (f (f (f (f (l 7) (f (f (f (l 17) (f (l 0) (l 8))) (f (l 14) (f (l 1) (f (l 12) (l 6))))) (l 15))) (l 9)) (f (l 16) (l 3))) (l 2)))),
(f (f (f (f (l 9) (f (l 2) (f (f (f (f (l 4) (l 11)) (f (l 5) (l 10))) (f (l 17) (l 0))) (l 12)))) (f (l 16) (l 7))) (f (f (l 8) (l 14)) (l 3))) (f (f (l 1) (f (l 6) (l 13))) (l 15)))] (by decide +kernel)
def part2028 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part2028 : Found part2028 :=
  batch [
(f (l 11) (f (l 9) (f (f (f (f (f (f (l 6) (f (l 10) (f (l 13) (l 4)))) (f (l 8) (l 15))) (l 16)) (f (l 7) (l 14))) (l 2)) (f (f (f (l 17) (l 1)) (f (l 5) (l 0))) (f (l 3) (l 12)))))),
(f (l 8) (f (f (f (l 9) (f (f (f (l 11) (f (l 12) (l 0))) (f (l 14) (l 1))) (l 17))) (l 7)) (f (l 3) (f (f (f (f (f (f (l 2) (l 10)) (f (l 6) (l 13))) (l 5)) (l 16)) (l 15)) (l 4))))),
(f (f (f (f (f (f (l 8) (f (l 1) (l 13))) (f (l 4) (f (f (l 15) (l 5)) (l 11)))) (l 17)) (f (f (l 7) (l 14)) (l 3))) (f (l 2) (f (l 12) (l 9)))) (f (f (f (l 0) (l 10)) (l 6)) (l 16))),
(f (f (f (l 2) (f (l 5) (l 10))) (f (l 14) (f (f (f (f (f (f (f (f (l 7) (l 17)) (f (f (l 1) (l 12)) (l 11))) (f (l 6) (l 13))) (l 3)) (l 8)) (l 4)) (l 15)) (l 9)))) (f (l 16) (l 0)))] (by decide +kernel)
def part2032 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part2032 : Found part2032 :=
  batch [
(f (l 17) (f (l 0) (f (f (f (f (l 15) (f (f (f (f (f (l 14) (l 5)) (f (l 10) (l 3))) (f (f (l 13) (l 1)) (l 9))) (l 16)) (l 8))) (l 4)) (f (f (f (l 12) (l 6)) (l 2)) (l 11))) (l 7)))),
(f (f (f (f (l 16) (l 8)) (f (f (l 14) (f (f (l 5) (l 10)) (l 1))) (l 13))) (f (l 15) (l 3))) (f (f (f (l 4) (f (l 6) (f (f (l 12) (l 0)) (l 11)))) (f (l 9) (l 17))) (f (l 2) (l 7)))),
(f (f (l 15) (l 7)) (f (f (f (l 3) (f (l 6) (l 13))) (f (f (l 9) (f (l 2) (l 17))) (f (f (l 16) (l 1)) (f (f (l 12) (f (l 8) (f (l 11) (l 0)))) (l 4))))) (f (l 10) (f (l 5) (l 14))))),
(f (f (f (l 7) (l 15)) (f (f (f (f (f (l 5) (l 3)) (f (l 10) (l 0))) (l 17)) (f (f (l 12) (l 8)) (l 1))) (l 4))) (f (f (f (l 16) (l 9)) (f (f (f (l 2) (l 13)) (l 11)) (l 6))) (l 14)))] (by decide +kernel)
def part2036 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part2036 : Found part2036 :=
  batch [
(f (l 9) (f (f (f (f (l 14) (l 7)) (f (f (f (f (l 3) (l 15)) (f (l 8) (l 10))) (f (f (l 1) (f (l 17) (l 5))) (l 12))) (l 2))) (f (l 16) (f (l 6) (f (l 11) (l 4))))) (f (l 13) (l 0)))),
(f (f (f (f (l 8) (f (f (f (f (l 9) (l 10)) (f (l 1) (l 16))) (f (l 3) (f (l 11) (f (l 5) (l 15))))) (l 7))) (f (l 14) (l 2))) (f (f (f (l 6) (l 12)) (l 0)) (l 17))) (f (l 4) (l 13))),
(f (f (l 12) (l 7)) (f (f (l 10) (f (l 4) (l 6))) (f (f (f (f (l 16) (l 9)) (f (l 15) (f (f (f (f (l 2) (f (l 8) (l 14))) (l 11)) (f (l 5) (l 0))) (l 17)))) (l 3)) (f (l 1) (l 13))))),
(f (l 17) (f (f (f (f (f (f (l 15) (l 3)) (f (f (l 5) (f (f (l 9) (f (l 16) (l 0))) (l 10))) (l 14))) (l 2)) (f (l 8) (l 13))) (f (f (l 11) (l 1)) (l 7))) (f (f (l 12) (l 6)) (l 4))))] (by decide +kernel)
def cert101 := ((part2020 ++ part2024) ++ (part2028 ++ (part2032 ++ part2036)))
theorem ok_cert101 : Found cert101 := (Six.append (Six.append ok_part2020 ok_part2024) (Six.append ok_part2028 (Six.append ok_part2032 ok_part2036)))
end Six
