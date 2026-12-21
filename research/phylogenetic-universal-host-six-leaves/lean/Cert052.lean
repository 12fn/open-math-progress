import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1040 := [
(f (f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part1040 : Found part1040 :=
  batch [
(f (f (f (l 16) (f (l 10) (l 2))) (l 4)) (f (f (f (f (l 6) (l 14)) (f (f (f (l 15) (f (l 11) (l 5))) (f (l 0) (f (l 17) (l 3)))) (l 7))) (f (l 12) (l 1))) (f (f (l 9) (l 13)) (l 8)))),
(f (l 14) (f (f (f (f (f (l 13) (f (f (l 10) (l 5)) (l 0))) (f (l 17) (l 3))) (l 8)) (f (f (f (f (f (l 9) (l 7)) (l 2)) (l 15)) (f (f (l 12) (l 1)) (f (l 4) (l 16)))) (l 11))) (l 6))),
(f (f (l 0) (f (l 5) (l 13))) (f (f (f (l 11) (l 3)) (l 15)) (f (f (f (l 16) (f (l 1) (l 9))) (f (f (f (l 17) (f (l 12) (l 4))) (f (l 10) (f (l 2) (f (l 14) (l 8))))) (l 6))) (l 7)))),
(f (f (l 17) (l 0)) (f (f (f (f (f (l 3) (l 13)) (f (f (l 5) (f (l 2) (l 11))) (l 14))) (l 8)) (f (f (f (f (l 15) (l 6)) (f (l 1) (l 9))) (f (l 16) (f (l 12) (l 4)))) (l 7))) (l 10)))] (by decide +kernel)
def part1044 := [
(f (f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1044 : Found part1044 :=
  batch [
(f (l 8) (f (f (l 13) (f (f (f (f (f (l 14) (f (l 4) (l 12))) (f (f (l 7) (f (l 2) (l 9))) (l 16))) (l 6)) (f (l 17) (f (l 0) (l 10)))) (l 5))) (f (l 15) (f (f (l 3) (l 11)) (l 1))))),
(f (l 2) (f (f (l 15) (f (f (l 12) (f (l 16) (f (l 7) (f (f (f (f (f (f (l 1) (f (l 5) (l 11))) (l 17)) (l 13)) (l 14)) (l 3)) (f (f (l 10) (l 0)) (l 8)))))) (l 6))) (f (l 9) (l 4)))),
(f (f (l 7) (l 12)) (f (f (l 4) (f (f (f (l 3) (f (l 14) (f (l 6) (f (f (l 15) (l 2)) (l 11))))) (f (f (f (l 9) (l 1)) (f (l 5) (l 13))) (f (l 8) (l 17)))) (l 16))) (f (l 10) (l 0)))),
(f (l 5) (f (f (f (f (l 1) (f (l 10) (l 3))) (f (l 14) (f (l 9) (l 8)))) (f (f (l 17) (l 2)) (l 12))) (f (f (f (l 11) (f (l 16) (l 7))) (f (f (l 4) (l 13)) (l 0))) (f (l 15) (l 6)))))] (by decide +kernel)
def part1048 := [
(f (f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part1048 : Found part1048 :=
  batch [
(f (f (f (f (f (f (l 13) (l 8)) (f (f (f (l 12) (l 6)) (f (l 16) (l 0))) (l 3))) (f (l 15) (l 7))) (f (l 1) (l 17))) (f (l 11) (l 4))) (f (f (f (l 2) (f (l 14) (l 5))) (l 10)) (l 9))),
(f (f (f (f (l 5) (f (l 12) (l 14))) (f (f (f (l 16) (l 8)) (f (f (f (f (f (l 6) (l 10)) (f (l 15) (l 0))) (l 4)) (l 13)) (l 7))) (f (l 11) (l 1)))) (l 17)) (f (l 2) (f (l 9) (l 3)))),
(f (f (l 15) (f (l 2) (l 10))) (f (f (l 6) (f (f (f (f (l 12) (l 0)) (l 7)) (f (l 4) (l 14))) (l 16))) (f (f (f (l 13) (f (l 3) (l 9))) (f (f (l 17) (l 8)) (f (l 1) (l 11)))) (l 5)))),
(f (f (l 10) (f (l 2) (f (l 3) (l 14)))) (f (f (l 17) (f (l 11) (l 5))) (f (f (f (l 16) (l 7)) (f (f (f (l 0) (f (l 13) (l 4))) (f (f (l 12) (l 6)) (f (l 15) (l 1)))) (l 9))) (l 8))))] (by decide +kernel)
def part1052 := [
(f (f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part1052 : Found part1052 :=
  batch [
(f (l 15) (f (f (f (f (f (f (l 16) (f (l 9) (l 3))) (f (f (l 0) (l 13)) (f (l 12) (l 5)))) (l 7)) (f (l 11) (l 1))) (f (f (f (l 2) (f (l 14) (l 6))) (f (l 10) (l 4))) (l 17))) (l 8))),
(f (f (f (l 8) (f (f (l 5) (l 9)) (f (l 0) (l 12)))) (l 16)) (f (f (l 6) (l 14)) (f (f (f (f (f (l 10) (f (l 13) (l 1))) (l 3)) (l 7)) (l 15)) (f (f (f (l 11) (l 4)) (l 2)) (l 17))))),
(f (f (f (l 11) (f (l 16) (l 0))) (l 7)) (f (f (l 12) (f (f (f (l 3) (l 17)) (f (l 13) (f (f (l 6) (f (l 1) (f (l 4) (l 9)))) (l 14)))) (l 5))) (f (f (l 10) (l 2)) (f (l 15) (l 8))))),
(f (l 10) (f (f (f (f (l 7) (f (f (l 3) (l 13)) (f (f (f (l 6) (l 9)) (l 1)) (l 15)))) (f (l 12) (l 8))) (l 16)) (f (f (f (l 0) (f (l 5) (l 17))) (l 11)) (f (f (l 14) (l 4)) (l 2)))))] (by decide +kernel)
def part1056 := [
(f (f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))]
theorem ok_part1056 : Found part1056 :=
  batch [
(f (f (f (l 14) (f (l 6) (l 2))) (l 11)) (f (f (f (f (l 4) (l 12)) (f (f (l 15) (f (f (l 3) (f (l 1) (l 9))) (l 7))) (f (l 13) (l 5)))) (l 16)) (f (f (l 17) (l 0)) (f (l 10) (l 8))))),
(f (f (f (f (l 11) (l 2)) (l 13)) (l 3)) (f (f (f (l 17) (l 4)) (f (l 9) (l 1))) (f (f (f (l 16) (l 8)) (f (l 6) (f (f (f (f (l 0) (l 14)) (f (l 10) (l 7))) (l 12)) (l 5)))) (l 15)))),
(f (f (l 10) (f (l 13) (l 0))) (f (l 3) (f (f (f (l 12) (f (l 15) (l 1))) (l 5)) (f (l 16) (f (f (f (f (l 6) (l 17)) (f (l 2) (f (l 9) (l 4)))) (f (l 7) (l 14))) (f (l 11) (l 8))))))),
(f (f (l 5) (f (l 17) (l 0))) (f (f (f (l 14) (f (l 1) (l 11))) (l 3)) (f (l 9) (f (f (l 10) (l 7)) (f (f (f (l 4) (f (f (l 12) (l 6)) (f (l 13) (l 2)))) (f (l 16) (l 8))) (l 15))))))] (by decide +kernel)
def cert052 := ((part1040 ++ part1044) ++ (part1048 ++ (part1052 ++ part1056)))
theorem ok_cert052 : Found cert052 := (Six.append (Six.append ok_part1040 ok_part1044) (Six.append ok_part1048 (Six.append ok_part1052 ok_part1056)))
end Six
