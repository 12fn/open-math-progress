import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1020 := [
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1020 : Found part1020 :=
  batch [
(f (f (f (f (f (f (l 16) (l 1)) (f (l 15) (f (l 6) (f (f (l 0) (f (l 14) (l 3))) (l 17))))) (l 12)) (f (l 7) (l 10))) (f (l 11) (l 5))) (f (f (l 13) (f (f (l 4) (l 9)) (l 2))) (l 8))),
(f (l 14) (f (f (f (f (l 13) (l 4)) (f (f (l 0) (l 12)) (f (l 5) (l 17)))) (f (l 6) (f (f (f (f (l 8) (f (l 16) (l 2))) (l 10)) (f (l 9) (l 3))) (f (l 11) (f (l 1) (l 15)))))) (l 7))),
(f (f (f (f (f (f (l 5) (l 16)) (f (f (f (l 8) (l 12)) (f (l 2) (f (l 14) (l 3)))) (l 4))) (l 7)) (l 15)) (f (f (l 17) (f (l 9) (l 6))) (f (l 0) (l 10)))) (f (l 13) (f (l 1) (l 11)))),
(f (f (f (f (f (f (l 12) (f (l 14) (l 5))) (l 13)) (l 2)) (f (l 1) (l 10))) (l 9)) (f (f (f (l 7) (f (l 15) (f (f (f (l 11) (l 6)) (f (f (l 4) (l 0)) (l 3))) (l 16)))) (l 17)) (l 8)))] (by decide +kernel)
def part1024 := [
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1024 : Found part1024 :=
  batch [
(f (l 6) (f (f (f (l 5) (f (f (l 10) (f (l 15) (l 0))) (f (f (f (f (f (l 3) (l 14)) (l 1)) (l 12)) (f (l 17) (l 8))) (l 4)))) (f (f (l 2) (l 16)) (f (l 9) (l 7)))) (f (l 11) (l 13)))),
(f (l 11) (f (f (l 2) (f (f (l 13) (f (f (l 6) (f (f (f (f (l 16) (f (l 4) (l 9))) (f (l 12) (f (f (l 5) (l 14)) (l 1)))) (l 8)) (f (l 17) (f (l 10) (l 0))))) (l 7))) (l 15))) (l 3))),
(f (f (l 4) (f (l 13) (f (l 15) (f (l 6) (f (l 10) (f (l 12) (l 1))))))) (f (f (l 8) (f (f (l 17) (l 5)) (f (l 11) (f (l 14) (f (l 2) (l 3)))))) (f (l 16) (f (l 0) (f (l 7) (l 9)))))),
(f (f (l 5) (f (f (f (l 1) (f (l 3) (l 9))) (f (l 14) (l 7))) (l 13))) (f (f (f (l 0) (l 16)) (f (l 11) (l 6))) (f (f (l 4) (l 15)) (f (f (l 10) (f (l 17) (l 2))) (f (l 8) (l 12))))))] (by decide +kernel)
def part1028 := [
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part1028 : Found part1028 :=
  batch [
(f (l 3) (f (f (f (l 14) (f (l 7) (f (f (f (l 16) (f (l 8) (f (f (f (f (f (f (l 2) (l 11)) (l 15)) (l 6)) (f (f (l 12) (l 4)) (l 10))) (l 1)) (l 17)))) (l 5)) (l 13)))) (l 0)) (l 9))),
(f (f (f (l 6) (f (f (l 14) (l 2)) (l 9))) (l 17)) (f (f (f (l 11) (f (l 15) (l 5))) (f (l 7) (f (l 13) (l 0)))) (f (f (f (l 1) (f (l 3) (l 12))) (f (l 4) (f (l 10) (l 16)))) (l 8)))),
(f (l 4) (f (f (l 15) (f (f (l 16) (f (f (l 10) (l 0)) (l 7))) (f (f (l 12) (l 1)) (f (l 8) (f (l 5) (f (f (l 6) (f (f (l 14) (f (l 2) (f (l 9) (l 3)))) (l 13))) (l 17))))))) (l 11))),
(f (f (f (l 3) (l 10)) (l 2)) (f (l 8) (f (l 17) (f (f (l 5) (f (f (l 11) (f (f (f (f (l 16) (l 7)) (f (l 0) (l 9))) (f (f (l 12) (f (l 1) (l 13))) (l 6))) (l 14))) (l 4))) (l 15)))))] (by decide +kernel)
def part1032 := [
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))]
theorem ok_part1032 : Found part1032 :=
  batch [
(f (f (f (f (l 5) (l 14)) (f (f (l 10) (l 1)) (l 15))) (l 7)) (f (l 6) (f (f (l 8) (f (l 12) (f (f (f (l 17) (l 2)) (f (l 11) (l 4))) (f (l 16) (f (l 0) (f (l 9) (l 3))))))) (l 13)))),
(f (f (l 4) (f (f (f (l 8) (l 2)) (f (l 11) (l 3))) (l 17))) (f (f (f (l 5) (l 15)) (f (f (f (f (f (l 13) (l 1)) (l 12)) (l 6)) (f (l 7) (f (f (l 0) (l 9)) (l 14)))) (l 16))) (l 10))),
(f (f (l 11) (l 3)) (f (l 1) (f (f (f (f (l 6) (f (f (f (l 15) (f (f (l 12) (f (l 13) (l 5))) (l 0))) (l 16)) (f (l 8) (l 17)))) (f (l 9) (l 2))) (f (l 10) (l 7))) (f (l 4) (l 14))))),
(f (l 13) (f (f (f (f (l 10) (l 7)) (f (l 0) (l 17))) (f (l 6) (f (f (f (f (l 15) (l 1)) (l 12)) (f (l 16) (f (f (l 5) (f (l 2) (f (l 3) (l 14)))) (l 9)))) (l 8)))) (f (l 4) (l 11))))] (by decide +kernel)
def part1036 := [
(f (f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1036 : Found part1036 :=
  batch [
(f (f (f (l 12) (l 8)) (f (l 0) (l 11))) (f (f (l 15) (f (f (f (l 14) (f (f (l 10) (l 3)) (l 1))) (f (l 6) (l 16))) (l 5))) (f (f (f (f (f (l 2) (l 13)) (l 9)) (l 7)) (l 17)) (l 4)))),
(f (f (f (l 6) (l 14)) (f (f (l 7) (f (l 17) (f (f (l 11) (l 4)) (l 2)))) (l 13))) (f (f (f (l 12) (l 8)) (f (l 1) (l 9))) (f (f (l 16) (f (f (l 0) (f (l 5) (l 10))) (l 3))) (l 15)))),
(f (f (f (l 15) (f (f (f (l 12) (l 6)) (f (l 2) (f (l 5) (l 9)))) (l 17))) (l 7)) (f (f (f (f (l 4) (l 14)) (f (l 10) (l 0))) (f (l 16) (l 8))) (f (l 3) (f (l 13) (f (l 11) (l 1)))))),
(f (l 17) (f (f (f (f (f (f (f (l 16) (l 1)) (f (l 11) (l 8))) (f (l 0) (f (f (l 10) (l 4)) (l 13)))) (l 12)) (l 15)) (f (f (l 9) (l 5)) (f (l 6) (f (l 2) (f (l 3) (l 14)))))) (l 7)))] (by decide +kernel)
def cert051 := ((part1020 ++ part1024) ++ (part1028 ++ (part1032 ++ part1036)))
theorem ok_cert051 : Found cert051 := (Six.append (Six.append ok_part1020 ok_part1024) (Six.append ok_part1028 (Six.append ok_part1032 ok_part1036)))
end Six
