import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part440 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part440 : Found part440 :=
  batch [
(f (l 14) (f (f (l 3) (f (f (f (l 12) (l 4)) (l 9)) (f (f (l 16) (f (f (l 17) (l 6)) (f (f (l 15) (f (l 2) (f (f (l 0) (l 5)) (l 1)))) (f (l 7) (l 13))))) (l 10)))) (f (l 11) (l 8)))),
(f (f (f (l 0) (f (l 1) (l 12))) (l 8)) (f (f (f (l 15) (l 6)) (f (f (f (f (l 17) (l 10)) (l 4)) (f (f (l 2) (f (f (l 5) (l 16)) (l 11))) (f (f (l 7) (l 9)) (l 14)))) (l 13))) (l 3))),
(f (f (l 2) (f (f (l 5) (l 12)) (l 10))) (f (f (l 4) (f (f (l 15) (f (l 11) (f (l 0) (l 13)))) (l 8))) (f (f (l 3) (f (l 17) (f (f (f (f (l 9) (l 1)) (l 16)) (l 14)) (l 7)))) (l 6)))),
(f (l 3) (f (l 9) (f (f (f (l 5) (l 16)) (f (f (f (l 6) (f (f (f (f (f (f (l 0) (f (l 11) (l 7))) (l 4)) (l 14)) (f (l 2) (l 17))) (l 15)) (l 10))) (f (l 8) (l 12))) (l 13))) (l 1))))] (by decide +kernel)
def part444 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))]
theorem ok_part444 : Found part444 :=
  batch [
(f (l 7) (f (f (f (f (f (f (l 15) (f (l 1) (l 10))) (l 13)) (l 8)) (l 3)) (f (f (l 5) (l 11)) (f (l 2) (l 17)))) (f (f (f (l 4) (l 16)) (f (f (l 14) (l 6)) (f (l 0) (l 9)))) (l 12)))),
(f (f (f (l 7) (l 9)) (f (f (l 11) (f (f (l 4) (l 15)) (l 1))) (l 6))) (f (f (f (f (f (l 10) (f (l 0) (l 13))) (f (l 8) (l 14))) (l 3)) (f (l 5) (l 17))) (f (f (l 2) (l 16)) (l 12)))),
(f (l 10) (f (f (f (l 3) (f (f (l 6) (l 15)) (f (l 16) (f (f (f (f (l 11) (l 2)) (f (f (l 14) (l 5)) (l 1))) (f (l 9) (l 4))) (f (l 12) (l 7)))))) (f (l 8) (l 17))) (f (l 0) (l 13)))),
(f (f (f (f (f (f (f (l 13) (f (l 1) (f (l 10) (l 4)))) (l 6)) (l 17)) (l 7)) (f (l 15) (l 8))) (l 12)) (f (f (f (l 9) (l 3)) (f (l 2) (f (f (f (l 14) (l 5)) (l 0)) (l 11)))) (l 16)))] (by decide +kernel)
def part448 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part448 : Found part448 :=
  batch [
(f (f (f (l 5) (f (l 16) (f (f (l 3) (l 9)) (l 1)))) (f (l 8) (l 14))) (f (f (l 7) (l 15)) (f (f (f (l 10) (f (f (f (f (f (l 13) (l 2)) (l 0)) (l 11)) (l 6)) (l 4))) (l 17)) (l 12)))),
(f (l 11) (f (f (l 13) (l 3)) (f (f (f (f (f (f (l 6) (l 10)) (f (l 17) (f (f (l 4) (l 12)) (l 0)))) (l 8)) (f (l 5) (l 14))) (l 15)) (f (l 16) (f (f (l 1) (f (l 2) (l 9))) (l 7)))))),
(f (f (l 6) (l 17)) (f (f (l 5) (f (f (f (l 12) (f (l 9) (f (f (l 4) (l 13)) (l 0)))) (l 8)) (l 11))) (f (f (f (l 10) (f (f (l 3) (l 14)) (l 1))) (f (l 16) (l 7))) (f (l 15) (l 2))))),
(f (f (f (f (l 4) (f (l 11) (f (l 9) (f (l 12) (l 0))))) (f (l 2) (l 16))) (f (l 8) (l 15))) (f (f (f (l 10) (l 7)) (l 17)) (f (f (f (l 14) (l 6)) (f (l 1) (f (l 13) (l 3)))) (l 5))))] (by decide +kernel)
def part452 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part452 : Found part452 :=
  batch [
(f (l 14) (f (f (f (f (l 5) (l 13)) (f (f (f (l 15) (f (f (l 12) (f (f (l 6) (l 16)) (f (f (l 0) (f (l 7) (l 9))) (l 1)))) (l 10))) (f (l 8) (l 17))) (f (l 11) (l 4)))) (l 2)) (l 3))),
(f (f (l 8) (f (f (f (l 6) (f (f (l 16) (l 7)) (f (l 14) (f (f (l 0) (f (l 4) (l 12))) (l 1))))) (l 17)) (l 9))) (f (f (l 11) (f (l 3) (l 13))) (f (f (l 2) (l 15)) (f (l 10) (l 5))))),
(f (l 9) (f (f (l 1) (l 10)) (f (f (f (f (l 17) (l 8)) (f (l 15) (f (f (f (f (l 16) (l 5)) (l 0)) (f (l 6) (f (f (f (l 11) (l 4)) (l 2)) (l 13)))) (l 7)))) (l 12)) (f (l 14) (l 3))))),
(f (f (l 9) (l 16)) (f (f (f (l 14) (l 6)) (f (l 7) (f (l 2) (f (f (l 12) (l 3)) (l 11))))) (f (f (f (l 17) (f (f (l 5) (f (l 0) (l 1))) (l 4))) (f (l 8) (f (l 10) (l 13)))) (l 15))))] (by decide +kernel)
def part456 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part456 : Found part456 :=
  batch [
(f (f (l 17) (f (f (l 2) (f (l 11) (f (f (f (l 16) (f (l 5) (f (f (l 0) (f (l 4) (l 10))) (f (l 14) (l 6))))) (f (l 7) (l 15))) (l 8)))) (f (l 12) (l 3)))) (f (f (l 13) (l 1)) (l 9))),
(f (l 6) (f (l 11) (f (f (f (f (f (f (f (f (l 7) (f (l 0) (f (l 1) (l 10)))) (f (l 17) (l 4))) (l 13)) (l 15)) (f (f (l 2) (f (l 3) (l 14))) (f (l 8) (l 12)))) (l 16)) (l 5)) (l 9)))),
(f (f (l 16) (l 5)) (f (f (f (l 9) (f (l 10) (l 1))) (l 7)) (f (f (f (f (f (l 14) (f (f (f (f (l 11) (l 3)) (l 0)) (l 8)) (f (l 17) (l 4)))) (l 15)) (f (l 2) (l 12))) (l 6)) (l 13)))),
(f (f (l 13) (f (f (l 11) (l 3)) (l 1))) (f (f (f (f (f (l 5) (l 15)) (f (l 10) (f (l 14) (l 9)))) (f (f (l 7) (f (l 17) (f (f (l 4) (f (l 0) (l 12))) (l 2)))) (l 6))) (l 16)) (l 8)))] (by decide +kernel)
def cert022 := ((part440 ++ part444) ++ (part448 ++ (part452 ++ part456)))
theorem ok_cert022 : Found cert022 := (Six.append (Six.append ok_part440 ok_part444) (Six.append ok_part448 (Six.append ok_part452 ok_part456)))
end Six
