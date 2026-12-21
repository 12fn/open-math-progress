import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1400 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))))]
theorem ok_part1400 : Found part1400 :=
  batch [
(f (l 5) (f (f (f (l 1) (f (l 14) (l 3))) (f (l 12) (l 8))) (f (f (f (l 2) (l 17)) (f (l 6) (f (f (l 13) (f (f (f (l 15) (l 7)) (f (f (l 4) (l 10)) (l 0))) (l 9))) (l 11)))) (l 16)))),
(f (f (f (f (l 9) (l 14)) (f (l 1) (f (l 3) (l 11)))) (l 5)) (f (f (f (l 6) (f (l 16) (l 0))) (l 13)) (f (f (f (l 12) (f (l 15) (l 4))) (f (l 17) (f (l 7) (f (l 2) (l 10))))) (l 8)))),
(f (f (f (l 6) (f (f (l 12) (l 3)) (l 0))) (l 16)) (f (f (f (l 10) (f (l 2) (l 14))) (f (f (f (f (l 13) (f (l 4) (l 15))) (f (l 1) (f (l 8) (l 17)))) (l 7)) (l 9))) (f (l 5) (l 11)))),
(f (f (f (l 2) (f (l 10) (l 9))) (f (l 13) (f (f (l 6) (l 17)) (f (f (l 5) (f (l 3) (f (l 4) (l 1)))) (l 8))))) (f (f (l 7) (f (f (f (l 11) (f (l 0) (l 12))) (l 15)) (l 14))) (l 16)))] (by decide +kernel)
def part1404 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part1404 : Found part1404 :=
  batch [
(f (l 11) (f (f (l 13) (l 1)) (f (f (f (f (l 7) (f (f (l 5) (f (l 16) (l 2))) (f (l 14) (f (f (f (f (l 0) (f (l 10) (l 3))) (l 8)) (l 17)) (l 12))))) (l 9)) (f (l 15) (l 4))) (l 6)))),
(f (f (l 1) (l 12)) (f (f (f (f (f (l 4) (f (f (f (l 15) (l 5)) (f (l 0) (f (l 11) (l 3)))) (l 13))) (l 17)) (f (f (f (l 9) (f (l 16) (l 14))) (f (l 2) (l 6))) (l 7))) (l 8)) (l 10))),
(f (f (f (l 6) (l 15)) (f (f (f (l 13) (l 1)) (l 11)) (l 9))) (f (f (l 17) (f (l 8) (f (l 7) (f (f (l 2) (f (l 3) (l 10))) (l 12))))) (f (l 14) (f (f (l 4) (f (l 5) (l 0))) (l 16))))),
(f (f (f (l 15) (f (f (l 12) (l 8)) (f (l 10) (f (l 2) (l 17))))) (f (l 14) (f (l 5) (f (l 3) (l 0))))) (f (f (l 7) (l 13)) (f (f (l 4) (f (f (l 6) (l 11)) (l 1))) (f (l 9) (l 16)))))] (by decide +kernel)
def part1408 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1408 : Found part1408 :=
  batch [
(f (l 1) (f (f (f (f (f (f (l 0) (l 14)) (f (l 5) (l 11))) (l 17)) (f (f (f (l 9) (f (f (f (f (l 15) (l 10)) (l 6)) (l 3)) (l 13))) (f (l 12) (l 2))) (l 7))) (f (l 4) (l 16))) (l 8))),
(f (l 9) (f (f (f (l 12) (l 1)) (f (f (l 13) (l 6)) (f (f (l 0) (f (l 4) (l 10))) (l 17)))) (f (f (f (f (f (l 7) (f (f (l 2) (f (l 3) (l 11))) (l 15))) (l 5)) (l 8)) (l 14)) (l 16)))),
(f (f (l 5) (l 13)) (f (f (f (f (l 14) (l 7)) (f (f (f (f (f (f (l 0) (f (l 12) (l 4))) (l 16)) (l 9)) (l 11)) (l 6)) (l 1))) (l 17)) (f (l 8) (f (f (l 2) (f (l 10) (l 3))) (l 15))))),
(f (f (f (l 7) (f (f (l 13) (f (f (l 10) (f (l 11) (l 1))) (l 9))) (f (l 16) (l 5)))) (l 2)) (f (f (l 17) (f (f (l 14) (f (l 0) (l 6))) (f (f (l 3) (f (l 4) (l 12))) (l 8)))) (l 15)))] (by decide +kernel)
def part1412 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part1412 : Found part1412 :=
  batch [
(f (f (l 1) (f (l 16) (l 8))) (f (f (l 5) (f (f (f (l 17) (f (l 12) (f (f (l 3) (l 10)) (l 2)))) (l 7)) (f (l 14) (f (f (l 4) (f (f (l 6) (l 15)) (f (l 0) (l 13)))) (l 9))))) (l 11))),
(f (f (f (l 15) (f (l 3) (l 0))) (f (f (l 10) (f (l 5) (l 13))) (l 14))) (f (f (l 7) (f (f (f (l 8) (l 17)) (f (f (l 11) (l 4)) (l 2))) (f (f (l 6) (l 16)) (f (l 1) (l 12))))) (l 9))),
(f (l 17) (f (f (f (l 15) (f (f (l 16) (f (f (l 2) (f (l 10) (l 6))) (f (f (l 14) (f (l 4) (f (l 1) (l 7)))) (l 12)))) (l 9))) (f (f (f (l 13) (l 5)) (f (l 11) (l 0))) (l 3))) (l 8))),
(f (f (f (f (l 5) (f (l 12) (l 0))) (f (l 16) (l 3))) (l 13)) (f (f (l 8) (f (l 7) (f (f (f (l 17) (f (f (l 4) (l 10)) (l 1))) (l 6)) (f (l 9) (f (l 11) (f (l 2) (l 15))))))) (l 14)))] (by decide +kernel)
def part1416 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1416 : Found part1416 :=
  batch [
(f (f (f (l 12) (l 5)) (f (f (f (l 0) (l 11)) (l 13)) (l 9))) (f (f (l 15) (f (f (l 16) (l 4)) (f (f (l 1) (f (l 7) (l 10))) (l 14)))) (f (f (f (l 17) (l 3)) (f (l 2) (l 8))) (l 6)))),
(f (f (l 16) (f (f (l 15) (f (f (l 14) (f (l 7) (l 1))) (f (l 8) (f (l 17) (f (l 11) (f (l 13) (l 3))))))) (f (l 5) (l 0)))) (f (l 6) (f (f (l 12) (f (f (l 4) (l 10)) (l 2))) (l 9)))),
(f (l 2) (f (f (f (f (l 8) (f (f (f (f (f (f (l 15) (l 3)) (f (l 5) (f (f (l 13) (l 0)) (l 10)))) (l 17)) (f (l 1) (l 9))) (l 14)) (l 12))) (l 6)) (f (l 7) (l 16))) (f (l 4) (l 11)))),
(f (f (f (f (f (f (l 3) (l 15)) (f (l 8) (l 2))) (f (f (l 7) (l 14)) (f (f (f (l 4) (l 16)) (f (f (f (l 6) (l 10)) (l 1)) (l 12))) (l 9)))) (f (l 5) (l 17))) (l 13)) (f (l 0) (l 11)))] (by decide +kernel)
def cert070 := ((part1400 ++ part1404) ++ (part1408 ++ (part1412 ++ part1416)))
theorem ok_cert070 : Found cert070 := (Six.append (Six.append ok_part1400 ok_part1404) (Six.append ok_part1408 (Six.append ok_part1412 ok_part1416)))
end Six
