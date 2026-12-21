import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1420 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1420 : Found part1420 :=
  batch [
(f (f (f (f (f (f (l 3) (f (l 0) (l 4))) (l 9)) (l 11)) (l 17)) (l 15)) (f (f (f (f (f (l 2) (f (l 12) (l 6))) (f (l 14) (l 7))) (f (f (l 13) (l 1)) (l 10))) (l 8)) (f (l 16) (l 5)))),
(f (f (f (f (l 5) (f (l 16) (f (f (l 14) (f (f (l 1) (f (l 11) (l 8))) (l 6))) (f (f (f (l 2) (f (l 12) (l 3))) (f (l 9) (l 17))) (l 4))))) (f (l 7) (l 15))) (l 10)) (f (l 0) (l 13))),
(f (f (f (f (l 9) (l 12)) (l 0)) (l 6)) (f (l 16) (f (f (f (l 5) (f (l 17) (f (f (l 13) (f (f (l 3) (l 11)) (l 2))) (l 7)))) (f (f (l 8) (f (l 1) (l 15))) (f (l 4) (l 10)))) (l 14)))),
(f (f (l 1) (f (l 6) (l 10))) (f (f (f (l 2) (l 13)) (f (l 8) (f (f (l 17) (l 9)) (f (f (f (f (l 12) (l 7)) (f (l 3) (l 0))) (f (l 5) (l 16))) (l 15))))) (f (f (l 4) (l 14)) (l 11))))] (by decide +kernel)
def part1424 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))))]
theorem ok_part1424 : Found part1424 :=
  batch [
(f (f (l 16) (l 4)) (f (f (f (f (l 11) (f (f (f (f (f (f (l 2) (f (l 3) (l 17))) (l 7)) (l 6)) (f (l 9) (l 13))) (l 10)) (f (l 8) (l 14)))) (f (l 5) (f (l 15) (l 1)))) (l 12)) (l 0))),
(f (f (f (f (f (l 7) (f (f (f (f (l 17) (l 3)) (l 11)) (f (l 0) (l 6))) (f (l 8) (l 14)))) (l 9)) (f (l 1) (l 12))) (f (f (l 4) (l 16)) (l 13))) (f (l 10) (f (f (l 5) (l 15)) (l 2)))),
(f (f (l 0) (f (l 5) (l 16))) (f (f (f (l 17) (f (f (f (f (l 8) (l 13)) (f (f (l 1) (l 11)) (l 10))) (l 6)) (l 7))) (f (l 9) (l 15))) (f (f (f (l 3) (l 14)) (f (l 2) (l 4))) (l 12)))),
(f (f (l 0) (l 14)) (f (f (f (l 7) (f (f (l 3) (l 12)) (l 10))) (f (l 2) (f (l 16) (l 4)))) (f (f (f (f (l 8) (f (l 11) (f (l 13) (l 5)))) (f (l 17) (l 6))) (f (l 15) (l 9))) (l 1))))] (by decide +kernel)
def part1428 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1428 : Found part1428 :=
  batch [
(f (f (f (f (f (l 1) (l 10)) (f (l 14) (l 7))) (f (l 5) (l 12))) (f (f (f (l 8) (f (f (l 9) (l 15)) (f (f (l 2) (l 4)) (l 6)))) (l 13)) (l 16))) (f (f (f (l 11) (l 3)) (l 0)) (l 17))),
(f (f (f (l 0) (f (l 5) (l 14))) (f (l 15) (f (f (l 9) (f (f (f (l 8) (f (l 1) (f (l 3) (l 11)))) (f (l 4) (l 17))) (l 7))) (f (l 13) (l 2))))) (f (f (l 10) (f (l 6) (l 12))) (l 16))),
(f (f (f (l 7) (f (f (f (l 9) (f (l 15) (l 1))) (f (f (f (l 5) (f (l 10) (l 3))) (l 17)) (l 13))) (l 14))) (l 8)) (f (l 0) (f (f (l 11) (f (l 6) (l 16))) (f (f (l 4) (l 12)) (l 2))))),
(f (l 5) (f (f (f (f (f (f (l 9) (f (f (f (l 15) (l 6)) (f (l 2) (f (l 7) (l 11)))) (l 13))) (l 16)) (f (f (l 12) (l 4)) (f (l 10) (l 1)))) (l 17)) (l 8)) (f (f (l 3) (l 0)) (l 14))))] (by decide +kernel)
def part1432 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1432 : Found part1432 :=
  batch [
(f (l 1) (f (f (l 12) (f (l 17) (f (l 8) (f (f (l 15) (f (f (f (f (l 7) (l 0)) (f (l 11) (l 3))) (f (l 10) (l 4))) (l 16))) (f (f (l 5) (f (l 2) (f (l 14) (l 6)))) (l 9)))))) (l 13))),
(f (l 11) (f (f (l 14) (f (l 6) (f (l 5) (f (f (l 8) (f (l 1) (l 13))) (f (f (f (l 17) (l 9)) (f (f (f (l 15) (f (l 0) (f (l 10) (l 3)))) (f (l 7) (l 12))) (l 4))) (l 16)))))) (l 2))),
(f (f (f (f (f (f (f (l 5) (l 14)) (f (f (l 10) (l 6)) (l 1))) (l 17)) (l 9)) (f (l 2) (f (l 11) (l 8)))) (l 15)) (f (f (l 16) (f (f (f (l 13) (l 3)) (l 0)) (f (l 7) (l 12)))) (l 4))),
(f (l 10) (f (f (l 4) (f (l 17) (f (f (f (f (l 8) (f (f (l 1) (l 16)) (f (f (l 13) (f (l 9) (f (f (l 14) (f (l 2) (l 6))) (l 5)))) (f (l 7) (l 11))))) (l 15)) (l 12)) (l 3)))) (l 0)))] (by decide +kernel)
def part1436 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1436 : Found part1436 :=
  batch [
(f (f (f (f (l 0) (f (l 3) (l 10))) (l 17)) (l 9)) (f (f (f (l 5) (l 14)) (f (f (f (f (f (l 6) (l 16)) (l 2)) (f (l 7) (l 12))) (f (l 15) (f (f (l 4) (l 11)) (l 1)))) (l 8))) (l 13))),
(f (f (f (f (l 16) (l 0)) (l 11)) (f (l 8) (l 12))) (f (f (f (f (f (f (l 7) (l 14)) (f (l 10) (l 3))) (f (l 13) (l 4))) (l 17)) (f (l 1) (l 9))) (f (f (l 5) (f (l 6) (l 2))) (l 15)))),
(f (f (f (l 13) (l 9)) (f (l 6) (f (l 8) (f (l 12) (f (l 15) (l 2)))))) (f (f (f (f (f (f (l 7) (f (l 0) (f (l 11) (l 3)))) (l 4)) (l 14)) (f (l 1) (f (l 10) (l 5)))) (l 17)) (l 16))),
(f (l 17) (f (f (f (f (l 9) (f (f (f (l 10) (l 3)) (l 0)) (l 13))) (l 12)) (f (l 5) (l 1))) (f (l 15) (f (f (f (f (l 7) (f (f (l 2) (f (l 4) (l 11))) (l 16))) (l 6)) (l 14)) (l 8)))))] (by decide +kernel)
def cert071 := ((part1420 ++ part1424) ++ (part1428 ++ (part1432 ++ part1436)))
theorem ok_cert071 : Found cert071 := (Six.append (Six.append ok_part1420 ok_part1424) (Six.append ok_part1428 (Six.append ok_part1432 ok_part1436)))
end Six
