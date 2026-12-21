import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part2400 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (l 4) (l 5))))) (f (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (f (l 10) (l 11))))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (l 4) (l 5))))) (f (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (f (l 10) (l 11))))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (l 4) (l 5))))) (f (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (f (l 10) (l 11))))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (l 4) (l 5))))) (f (f (f (l 6) (l 7)) (f (f (l 8) (l 9)) (f (l 10) (l 11)))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part2400 : Found part2400 :=
  batch [
(f (l 9) (f (f (f (f (f (l 3) (f (f (l 7) (l 0)) (l 12))) (l 8)) (l 10)) (f (f (f (f (l 16) (f (l 14) (f (f (l 13) (l 1)) (l 6)))) (l 4)) (f (l 15) (f (l 2) (l 11)))) (l 5))) (l 17))),
(f (l 1) (f (f (f (l 5) (f (l 9) (l 12))) (f (f (f (l 4) (f (f (f (l 11) (f (l 14) (l 0))) (f (l 8) (f (l 13) (l 2)))) (f (l 17) (l 10)))) (f (l 16) (f (l 3) (l 7)))) (l 6))) (l 15))),
(f (f (l 10) (l 17)) (f (f (f (l 8) (f (l 12) (l 0))) (f (l 9) (f (f (f (f (l 15) (l 5)) (f (f (l 14) (l 1)) (l 11))) (f (l 16) (f (l 2) (l 7)))) (l 4)))) (f (l 13) (f (l 3) (l 6))))),
(f (f (l 4) (f (f (l 15) (l 6)) (f (l 11) (f (l 0) (l 13))))) (f (l 1) (f (f (f (l 9) (f (l 14) (f (f (f (f (l 10) (f (l 5) (l 16))) (f (l 7) (l 12))) (l 2)) (l 3)))) (l 8)) (l 17))))] (by decide +kernel)
def part2404 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (l 4) (l 5))))) (f (f (f (l 6) (l 7)) (f (f (l 8) (l 9)) (f (l 10) (l 11)))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (l 4) (l 5))))) (f (f (f (l 6) (f (l 7) (l 8))) (f (l 9) (f (l 10) (l 11)))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (l 5)))) (f (f (f (l 6) (l 7)) (f (f (l 8) (l 9)) (f (l 10) (l 11)))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (l 5)))) (f (f (f (l 6) (l 7)) (f (f (l 8) (l 9)) (f (l 10) (l 11)))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))]
theorem ok_part2404 : Found part2404 :=
  batch [
(f (l 11) (f (f (l 15) (f (f (l 7) (l 2)) (f (f (f (l 4) (f (l 9) (l 14))) (f (f (f (f (l 6) (l 17)) (l 5)) (f (f (l 3) (f (l 10) (l 16))) (f (l 1) (l 12)))) (l 8))) (l 13)))) (l 0))),
(f (f (f (l 14) (f (l 10) (l 3))) (f (l 7) (f (l 17) (l 1)))) (f (f (f (f (f (l 13) (l 2)) (l 8)) (f (l 16) (f (l 0) (l 11)))) (f (l 15) (f (l 6) (l 5)))) (f (f (l 9) (l 12)) (l 4)))),
(f (f (f (l 4) (f (l 12) (l 6))) (l 10)) (f (f (f (l 0) (l 15)) (l 9)) (f (l 2) (f (l 16) (f (f (f (f (f (l 11) (l 17)) (l 5)) (f (l 1) (l 7))) (f (f (l 13) (l 3)) (l 8))) (l 14)))))),
(f (f (l 0) (l 7)) (f (f (f (f (f (l 4) (l 14)) (f (l 16) (l 9))) (f (l 10) (f (f (f (l 2) (l 8)) (f (f (f (l 11) (f (l 1) (l 12))) (l 15)) (f (l 5) (l 6)))) (l 3)))) (l 17)) (l 13)))] (by decide +kernel)
def part2408 := [
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (l 5)))) (f (f (f (l 6) (f (l 7) (l 8))) (f (l 9) (f (l 10) (l 11)))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (l 4) (l 5)))) (f (f (f (l 6) (f (l 7) (l 8))) (f (l 9) (f (l 10) (l 11)))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))]
theorem ok_part2408 : Found part2408 :=
  batch [
(f (f (l 14) (f (l 1) (l 10))) (f (f (f (f (f (l 3) (f (l 8) (l 17))) (f (f (l 11) (l 0)) (l 13))) (f (f (l 12) (l 5)) (l 9))) (f (f (l 2) (l 7)) (l 15))) (f (f (l 16) (l 6)) (l 4)))),
(f (l 17) (f (l 9) (f (f (f (f (f (l 7) (f (l 15) (l 2))) (f (f (l 3) (l 12)) (l 10))) (f (l 8) (f (l 5) (l 14)))) (f (f (f (l 6) (l 4)) (l 16)) (f (l 0) (f (l 11) (l 13))))) (l 1))))] (by decide +kernel)
def cert120 := (part2400 ++ (part2404 ++ part2408))
theorem ok_cert120 : Found cert120 := (Six.append ok_part2400 (Six.append ok_part2404 ok_part2408))
end Six
