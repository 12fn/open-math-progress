import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1500 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1500 : Found part1500 :=
  batch [
(f (f (f (l 14) (l 8)) (f (f (l 15) (f (l 16) (f (f (l 4) (f (f (f (f (l 11) (l 9)) (l 0)) (l 12)) (f (l 3) (l 13)))) (l 1)))) (l 7))) (f (f (f (l 2) (f (l 6) (l 10))) (l 5)) (l 17))),
(f (l 1) (f (f (l 16) (f (f (f (f (f (f (l 17) (l 8)) (f (f (l 3) (l 11)) (l 2))) (f (f (l 0) (f (l 4) (l 10))) (f (l 13) (l 9)))) (l 15)) (f (l 6) (l 14))) (l 7))) (f (l 5) (l 12)))),
(f (f (l 5) (l 13)) (f (f (l 1) (l 8)) (f (f (l 6) (f (f (f (l 14) (f (f (l 17) (l 4)) (f (l 7) (f (f (l 12) (l 0)) (l 10))))) (f (l 15) (f (l 2) (f (l 3) (l 16))))) (l 9))) (l 11)))),
(f (f (f (f (l 3) (f (l 7) (l 11))) (f (l 6) (l 15))) (f (l 2) (l 14))) (f (f (f (l 1) (f (l 8) (l 17))) (f (f (f (f (l 10) (l 16)) (f (l 5) (l 12))) (l 4)) (l 13))) (f (l 0) (l 9))))] (by decide +kernel)
def part1504 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part1504 : Found part1504 :=
  batch [
(f (f (f (f (l 11) (l 6)) (f (l 4) (f (l 0) (l 7)))) (l 16)) (f (f (l 8) (f (f (f (l 13) (f (l 5) (l 14))) (f (l 1) (l 3))) (l 17))) (f (f (l 10) (f (l 2) (l 12))) (f (l 15) (l 9))))),
(f (l 14) (f (l 1) (f (f (f (f (f (l 15) (l 4)) (f (f (l 6) (l 12)) (f (l 16) (l 0)))) (l 9)) (f (l 7) (f (f (f (l 13) (l 8)) (f (l 17) (f (f (l 3) (l 10)) (l 2)))) (l 5)))) (l 11)))),
(f (f (l 6) (f (f (l 14) (l 0)) (l 11))) (f (f (l 8) (f (f (f (l 1) (l 9)) (l 16)) (f (f (f (f (l 10) (l 3)) (f (l 13) (l 7))) (l 12)) (l 17)))) (f (f (l 4) (f (l 2) (l 5))) (l 15)))),
(f (f (l 9) (f (f (l 16) (f (f (l 2) (l 15)) (f (l 6) (l 10)))) (l 5))) (f (f (l 4) (f (f (l 0) (l 11)) (f (l 8) (l 13)))) (f (f (f (l 14) (f (l 1) (f (l 12) (l 3)))) (l 7)) (l 17))))] (by decide +kernel)
def part1508 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1508 : Found part1508 :=
  batch [
(f (l 8) (f (f (f (f (l 16) (l 4)) (f (l 11) (f (l 14) (f (l 1) (l 6))))) (f (l 7) (f (f (f (f (f (l 17) (f (l 10) (f (l 5) (l 12)))) (l 13)) (f (l 3) (l 2))) (l 15)) (l 9)))) (l 0))),
(f (f (f (f (f (l 0) (l 11)) (f (l 7) (l 15))) (f (l 14) (l 6))) (l 8)) (f (f (f (l 12) (l 9)) (f (f (l 5) (f (l 1) (f (l 3) (l 10)))) (l 17))) (f (f (l 2) (f (l 4) (l 16))) (l 13)))),
(f (l 4) (f (f (l 1) (f (l 8) (f (f (f (f (l 11) (f (l 15) (l 2))) (f (l 17) (l 9))) (f (f (l 5) (f (f (l 0) (f (l 3) (l 10))) (f (l 7) (l 14)))) (l 12))) (f (l 16) (l 6))))) (l 13))),
(f (l 13) (f (f (l 11) (f (f (l 5) (f (f (l 8) (f (l 17) (f (f (l 12) (f (l 1) (f (l 10) (l 7)))) (l 4)))) (f (f (l 9) (l 14)) (f (l 0) (f (l 3) (l 16)))))) (f (l 15) (l 6)))) (l 2)))] (by decide +kernel)
def part1512 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1512 : Found part1512 :=
  batch [
(f (l 1) (f (f (f (l 8) (f (f (f (f (f (f (f (l 17) (f (f (l 11) (l 4)) (l 0))) (l 7)) (l 15)) (f (f (f (l 10) (l 2)) (l 6)) (l 9))) (l 16)) (l 5)) (l 13))) (l 14)) (f (l 3) (l 12)))),
(f (f (l 6) (l 12)) (f (f (f (f (f (l 9) (f (f (l 17) (f (f (l 7) (f (l 10) (f (l 13) (l 1)))) (l 3))) (l 8))) (l 14)) (f (l 2) (f (l 11) (l 5)))) (l 16)) (f (l 0) (f (l 4) (l 15))))),
(f (l 17) (f (f (f (f (f (f (f (l 9) (f (l 15) (f (f (l 7) (f (f (l 12) (l 3)) (l 0))) (l 6)))) (f (l 16) (f (l 1) (f (l 11) (l 4))))) (l 13)) (l 14)) (l 5)) (f (l 10) (l 8))) (l 2))),
(f (f (l 8) (f (l 16) (f (f (f (f (l 17) (l 5)) (l 1)) (f (l 13) (f (l 14) (l 3)))) (l 9)))) (f (f (l 12) (f (f (f (f (l 0) (f (l 4) (l 15))) (l 7)) (l 10)) (l 6))) (f (l 11) (l 2))))] (by decide +kernel)
def part1516 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))))]
theorem ok_part1516 : Found part1516 :=
  batch [
(f (f (l 17) (f (l 8) (f (l 11) (l 1)))) (f (f (l 15) (f (l 3) (f (l 13) (l 0)))) (f (f (l 2) (l 12)) (f (f (f (f (l 14) (f (f (l 5) (l 10)) (l 4))) (f (l 7) (l 16))) (l 6)) (l 9))))),
(f (f (f (f (l 2) (f (l 17) (l 3))) (f (l 6) (l 11))) (f (l 5) (l 12))) (f (l 8) (f (f (l 7) (f (f (f (f (l 1) (f (l 4) (l 16))) (l 10)) (f (l 0) (f (l 15) (l 9)))) (l 14))) (l 13)))),
(f (f (f (f (f (f (f (l 12) (f (l 10) (f (l 3) (l 13)))) (f (l 2) (f (l 9) (l 16)))) (l 7)) (l 15)) (l 8)) (f (f (f (l 6) (l 11)) (l 1)) (f (f (l 5) (l 14)) (l 4)))) (f (l 0) (l 17))),
(f (l 4) (f (l 0) (f (f (l 17) (f (f (f (f (f (l 5) (l 10)) (l 1)) (l 14)) (f (l 8) (f (f (l 9) (f (f (l 3) (f (f (l 6) (l 11)) (f (l 16) (l 2)))) (l 13))) (l 15)))) (l 12))) (l 7))))] (by decide +kernel)
def cert075 := ((part1500 ++ part1504) ++ (part1508 ++ (part1512 ++ part1516)))
theorem ok_cert075 : Found cert075 := (Six.append (Six.append ok_part1500 ok_part1504) (Six.append ok_part1508 (Six.append ok_part1512 ok_part1516)))
end Six
