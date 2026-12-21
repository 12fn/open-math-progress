import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1960 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10))))))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10))))))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10))))))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10)))))) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part1960 : Found part1960 :=
  batch [
(f (l 10) (f (f (l 15) (f (f (l 9) (f (f (l 0) (l 12)) (f (f (f (l 1) (f (l 11) (l 6))) (l 17)) (f (l 3) (l 13))))) (l 8))) (f (f (l 16) (f (f (l 4) (f (l 5) (l 2))) (l 7))) (l 14)))),
(f (l 0) (f (f (f (l 13) (f (l 7) (f (l 8) (f (l 17) (l 3))))) (f (l 9) (f (f (l 16) (f (f (l 12) (l 10)) (f (f (f (l 6) (l 14)) (f (l 1) (l 4))) (l 5)))) (f (l 15) (l 2))))) (l 11))),
(f (f (f (l 8) (f (l 9) (f (f (l 17) (f (f (f (l 4) (l 12)) (f (f (l 5) (l 2)) (l 14))) (l 16))) (l 1)))) (l 0)) (f (f (f (l 3) (f (l 13) (l 6))) (f (l 15) (l 10))) (f (l 11) (l 7)))),
(f (f (f (l 14) (l 4)) (f (l 0) (l 7))) (f (f (f (f (f (f (l 10) (l 1)) (f (l 15) (f (f (l 13) (l 5)) (l 11)))) (f (l 16) (l 8))) (l 2)) (f (l 17) (f (l 9) (l 3)))) (f (l 6) (l 12))))] (by decide +kernel)
def part1964 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10)))))) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10)))))) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10)))))) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10)))))) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1964 : Found part1964 :=
  batch [
(f (l 4) (f (f (f (l 13) (f (l 11) (f (l 12) (l 8)))) (f (l 10) (f (f (f (l 16) (f (l 2) (f (f (l 14) (l 6)) (l 5)))) (f (f (l 15) (l 9)) (l 0))) (f (f (l 7) (l 17)) (l 3))))) (l 1))),
(f (l 15) (f (f (f (l 6) (f (f (f (f (l 1) (l 17)) (f (l 13) (f (l 9) (f (f (l 7) (f (l 3) (f (l 11) (l 4)))) (f (l 5) (l 16)))))) (f (l 14) (l 0))) (l 8))) (f (l 10) (l 12))) (l 2))),
(f (f (f (l 16) (f (l 7) (f (l 1) (l 11)))) (l 5)) (f (f (f (l 2) (l 10)) (f (f (f (f (f (l 3) (f (l 12) (l 4))) (l 9)) (f (l 17) (l 6))) (f (l 8) (l 14))) (f (l 15) (l 0)))) (l 13))),
(f (l 9) (f (f (f (l 1) (f (l 12) (l 4))) (f (f (l 8) (f (f (l 3) (l 14)) (f (f (f (f (l 13) (l 5)) (f (l 0) (f (l 11) (l 10)))) (l 16)) (l 7)))) (f (l 2) (f (l 6) (l 15))))) (l 17)))] (by decide +kernel)
def part1968 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10)))))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1968 : Found part1968 :=
  batch [
(f (f (f (f (l 15) (f (l 5) (f (f (l 11) (f (l 1) (l 13))) (l 10)))) (f (l 3) (l 14))) (l 7)) (f (f (l 2) (l 8)) (f (f (f (f (l 9) (f (l 4) (l 0))) (l 17)) (f (l 6) (l 12))) (l 16)))),
(f (l 17) (f (f (f (l 8) (l 12)) (f (f (l 14) (f (l 0) (f (l 11) (l 6)))) (f (f (f (f (f (f (l 16) (f (f (l 13) (l 4)) (l 3))) (l 9)) (l 5)) (f (l 15) (l 1))) (l 7)) (l 10)))) (l 2))),
(f (f (f (f (l 16) (f (l 0) (f (l 4) (l 11)))) (l 7)) (l 6)) (f (l 10) (f (f (f (f (f (l 3) (f (l 12) (l 5))) (f (l 17) (l 9))) (f (l 13) (l 1))) (f (l 15) (f (l 8) (l 2)))) (l 14)))),
(f (f (f (f (l 3) (f (l 10) (f (f (f (l 16) (l 6)) (f (l 12) (f (l 9) (f (l 1) (l 5))))) (f (l 11) (l 8))))) (l 15)) (f (l 7) (f (l 14) (l 0)))) (f (f (l 2) (f (l 13) (l 4))) (l 17)))] (by decide +kernel)
def part1972 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10)))))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10)))))) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10)))))) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10)))))) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part1972 : Found part1972 :=
  batch [
(f (f (f (l 9) (l 17)) (f (f (f (f (l 4) (f (l 2) (l 5))) (l 16)) (f (l 7) (l 12))) (l 15))) (f (f (l 8) (f (l 11) (f (f (l 14) (f (l 1) (f (l 13) (l 6)))) (f (l 10) (l 3))))) (l 0))),
(f (f (l 13) (l 6)) (f (f (f (l 15) (l 2)) (f (f (f (l 0) (f (f (f (l 9) (f (l 3) (f (l 4) (l 11)))) (l 14)) (f (l 12) (l 7)))) (l 17)) (l 10))) (f (l 8) (f (l 1) (f (l 16) (l 5)))))),
(f (l 1) (f (f (l 4) (f (f (f (f (l 15) (f (f (l 2) (f (l 9) (l 13))) (f (f (l 10) (f (l 0) (f (l 11) (l 5)))) (l 17)))) (l 16)) (f (l 3) (f (l 7) (l 12)))) (f (l 8) (l 14)))) (l 6))),
(f (f (l 13) (f (f (l 4) (f (l 6) (l 2))) (f (l 14) (l 5)))) (f (f (f (f (f (f (f (l 17) (l 10)) (f (f (l 12) (l 3)) (l 11))) (l 7)) (f (l 1) (l 15))) (l 8)) (l 16)) (f (l 9) (l 0))))] (by decide +kernel)
def part1976 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10)))))) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1976 : Found part1976 :=
  batch [
(f (f (f (f (l 10) (f (f (f (l 8) (f (l 12) (l 1))) (f (l 16) (l 7))) (l 13))) (l 3)) (f (l 15) (f (l 9) (l 2)))) (f (f (l 5) (f (l 14) (f (l 6) (f (f (l 4) (l 11)) (l 0))))) (l 17))),
(f (f (l 3) (l 11)) (f (f (f (f (f (f (l 1) (l 10)) (l 13)) (f (f (f (f (l 2) (f (l 12) (l 4))) (l 9)) (f (l 16) (l 6))) (l 8))) (l 17)) (f (f (l 5) (l 14)) (l 0))) (f (l 15) (l 7)))),
(f (f (f (l 11) (f (f (l 17) (l 6)) (l 2))) (f (f (l 15) (l 5)) (l 12))) (f (f (l 9) (f (f (f (f (l 16) (f (f (l 1) (l 7)) (l 4))) (f (l 8) (l 13))) (f (l 14) (l 3))) (l 0))) (l 10))),
(f (l 10) (f (f (l 0) (f (f (f (l 8) (f (l 17) (l 2))) (f (f (f (l 1) (f (l 5) (l 11))) (l 6)) (f (l 14) (l 9)))) (f (f (l 16) (f (f (l 3) (f (l 4) (l 12))) (l 7))) (l 13)))) (l 15)))] (by decide +kernel)
def cert098 := ((part1960 ++ part1964) ++ (part1968 ++ (part1972 ++ part1976)))
theorem ok_cert098 : Found cert098 := (Six.append (Six.append ok_part1960 ok_part1964) (Six.append ok_part1968 (Six.append ok_part1972 ok_part1976)))
end Six
