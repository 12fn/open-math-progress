import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1320 := [
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1320 : Found part1320 :=
  batch [
(f (f (f (l 14) (l 8)) (f (l 0) (f (l 10) (l 3)))) (f (f (l 4) (l 17)) (f (f (f (f (f (f (f (l 13) (l 2)) (l 1)) (l 6)) (f (l 16) (l 5))) (f (l 9) (l 11))) (f (l 12) (l 15))) (l 7)))),
(f (l 1) (f (f (l 10) (l 4)) (f (f (f (f (f (l 17) (f (l 2) (f (l 0) (l 8)))) (l 7)) (f (l 15) (f (f (f (l 6) (f (f (l 11) (l 5)) (l 3))) (l 16)) (f (l 9) (l 13))))) (l 12)) (l 14)))),
(f (l 1) (f (f (l 6) (f (f (f (f (f (f (f (f (f (l 17) (l 4)) (l 0)) (l 7)) (l 8)) (f (l 13) (l 9))) (f (f (f (l 2) (l 15)) (l 10)) (l 12))) (l 16)) (l 5)) (l 14))) (f (l 3) (l 11)))),
(f (f (l 8) (l 15)) (f (f (f (f (l 7) (f (f (l 12) (l 3)) (l 1))) (f (l 5) (l 17))) (f (l 13) (f (f (f (l 11) (l 0)) (l 9)) (l 14)))) (f (l 6) (f (f (f (l 4) (l 16)) (l 2)) (l 10)))))] (by decide +kernel)
def part1324 := [
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part1324 : Found part1324 :=
  batch [
(f (f (f (f (l 6) (f (l 11) (l 2))) (l 15)) (f (l 17) (l 4))) (f (f (f (f (l 7) (f (f (l 1) (l 3)) (l 16))) (f (f (l 13) (l 5)) (l 12))) (l 9)) (f (f (l 14) (f (l 10) (l 0))) (l 8)))),
(f (f (f (l 17) (f (f (f (l 14) (f (l 1) (f (l 5) (l 11)))) (f (l 16) (l 7))) (l 8))) (f (f (l 15) (f (f (l 2) (f (l 4) (l 12))) (l 9))) (l 13))) (f (f (l 0) (f (l 3) (l 10))) (l 6))),
(f (l 9) (f (f (l 12) (f (f (l 3) (l 14)) (l 0))) (f (f (f (f (l 8) (f (f (l 13) (f (f (l 2) (l 16)) (l 1))) (f (l 10) (l 6)))) (f (l 15) (l 7))) (f (l 17) (f (l 11) (l 5)))) (l 4)))),
(f (l 14) (f (f (f (l 8) (l 13)) (f (f (l 16) (f (f (f (l 15) (f (l 5) (l 10))) (f (f (l 9) (f (l 0) (f (l 3) (l 17)))) (l 11))) (l 6))) (l 12))) (f (f (f (l 1) (l 4)) (l 2)) (l 7))))] (by decide +kernel)
def part1328 := [
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part1328 : Found part1328 :=
  batch [
(f (f (l 15) (l 2)) (f (l 1) (f (f (f (f (f (l 16) (f (f (l 5) (l 10)) (f (l 4) (f (l 14) (f (f (l 17) (l 8)) (f (f (l 3) (l 12)) (l 0))))))) (l 6)) (f (l 13) (l 9))) (l 7)) (l 11)))),
(f (f (f (l 12) (l 9)) (f (f (f (l 16) (l 4)) (f (f (l 3) (l 11)) (l 1))) (l 14))) (f (l 7) (f (l 0) (f (f (f (l 8) (l 15)) (f (l 17) (f (f (l 5) (l 10)) (f (l 13) (l 2))))) (l 6))))),
(f (f (f (f (f (l 8) (l 11)) (l 1)) (l 15)) (l 5)) (f (f (f (f (f (l 2) (l 14)) (f (l 10) (l 7))) (l 17)) (l 6)) (f (l 9) (f (f (l 4) (l 16)) (f (l 13) (f (l 0) (f (l 12) (l 3)))))))),
(f (l 0) (f (f (l 7) (f (f (f (f (f (f (l 11) (l 6)) (f (l 10) (f (f (f (f (l 1) (l 9)) (l 3)) (l 16)) (l 12)))) (f (l 14) (l 4))) (l 8)) (f (l 17) (l 5))) (l 13))) (f (l 15) (l 2))))] (by decide +kernel)
def part1332 := [
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9))))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part1332 : Found part1332 :=
  batch [
(f (f (f (f (l 7) (l 12)) (f (l 17) (l 3))) (l 5)) (f (f (f (l 10) (l 9)) (f (l 14) (l 0))) (f (f (f (f (f (l 8) (l 1)) (l 2)) (f (l 4) (l 16))) (f (l 11) (f (l 13) (l 6)))) (l 15)))),
(f (l 0) (f (f (f (f (l 4) (f (l 16) (f (f (l 2) (f (l 7) (l 1))) (l 11)))) (f (l 13) (l 8))) (l 12)) (f (f (f (l 9) (l 15)) (f (f (f (l 3) (f (l 14) (l 5))) (l 10)) (l 17))) (l 6)))),
(f (f (f (l 16) (f (f (f (l 1) (f (l 15) (l 2))) (f (l 8) (l 12))) (l 6))) (f (l 11) (l 5))) (f (f (l 10) (f (f (l 7) (l 13)) (f (f (f (l 0) (f (l 3) (l 17))) (l 4)) (l 9)))) (l 14))),
(f (f (f (f (l 2) (l 13)) (l 1)) (f (l 7) (l 15))) (f (f (f (f (l 14) (f (l 8) (l 12))) (f (l 9) (f (f (f (l 0) (f (l 3) (l 11))) (l 6)) (l 16)))) (f (l 17) (l 4))) (f (l 5) (l 10))))] (by decide +kernel)
def part1336 := [
(f (f (l 0) (l 1)) (f (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1336 : Found part1336 :=
  batch [
(f (f (l 1) (f (l 4) (l 14))) (f (f (f (f (l 17) (l 9)) (f (f (f (f (l 10) (f (l 0) (f (l 13) (l 6)))) (l 2)) (f (f (l 11) (l 8)) (f (l 3) (l 16)))) (f (l 15) (l 7)))) (l 5)) (l 12))),
(f (l 7) (f (f (f (f (l 17) (f (l 11) (l 1))) (l 3)) (f (f (f (l 0) (f (l 4) (l 14))) (l 10)) (l 8))) (f (f (f (l 9) (l 13)) (f (f (l 15) (f (f (l 12) (l 5)) (l 2))) (l 6))) (l 16)))),
(f (l 12) (f (f (f (f (f (l 14) (l 4)) (f (f (l 9) (l 11)) (l 16))) (f (f (f (f (f (f (l 17) (l 3)) (l 0)) (l 6)) (f (l 5) (l 10))) (l 8)) (l 7))) (f (l 2) (l 15))) (f (l 13) (l 1)))),
(f (l 10) (f (f (l 14) (f (f (f (l 4) (f (f (l 7) (f (f (f (f (l 1) (f (l 15) (l 5))) (f (l 11) (l 2))) (f (l 12) (l 3))) (f (l 8) (l 13)))) (l 9))) (f (l 6) (l 16))) (l 17))) (l 0)))] (by decide +kernel)
def cert066 := ((part1320 ++ part1324) ++ (part1328 ++ (part1332 ++ part1336)))
theorem ok_cert066 : Found cert066 := (Six.append (Six.append ok_part1320 ok_part1324) (Six.append ok_part1328 (Six.append ok_part1332 ok_part1336)))
end Six
