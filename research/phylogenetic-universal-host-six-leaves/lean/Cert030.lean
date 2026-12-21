import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part600 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part600 : Found part600 :=
  batch [
(f (f (l 13) (l 7)) (f (f (f (l 2) (f (l 15) (f (f (f (f (l 14) (f (l 16) (f (f (l 1) (l 11)) (l 9)))) (l 8)) (l 3)) (l 4)))) (l 5)) (f (f (f (l 10) (f (l 12) (l 0))) (l 6)) (l 17)))),
(f (f (l 7) (l 14)) (f (l 1) (f (f (f (l 16) (f (l 3) (f (f (f (l 11) (l 2)) (l 10)) (l 6)))) (f (f (f (f (l 17) (f (l 0) (l 9))) (l 8)) (f (l 4) (l 13))) (f (l 15) (l 5)))) (l 12)))),
(f (f (l 10) (l 13)) (f (f (l 16) (f (f (f (f (f (l 5) (l 12)) (f (l 2) (l 15))) (l 14)) (f (f (l 4) (f (f (f (l 11) (f (l 0) (f (l 1) (l 9)))) (l 17)) (l 6))) (l 7))) (l 3))) (l 8))),
(f (f (f (f (f (l 2) (f (l 4) (l 13))) (f (l 6) (l 17))) (f (l 7) (f (l 15) (f (f (l 0) (l 11)) (l 10))))) (l 5)) (f (f (f (l 8) (l 14)) (l 1)) (f (f (f (l 12) (l 3)) (l 9)) (l 16))))] (by decide +kernel)
def part604 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part604 : Found part604 :=
  batch [
(f (l 10) (f (f (l 17) (f (l 15) (f (f (l 6) (f (f (l 3) (f (l 16) (f (f (l 0) (f (l 2) (l 11))) (l 5)))) (l 8))) (f (l 9) (l 14))))) (f (f (l 1) (f (l 4) (l 13))) (f (l 12) (l 7))))),
(f (f (l 11) (l 2)) (f (f (f (l 7) (f (f (f (f (f (f (f (f (l 10) (f (l 13) (l 1))) (l 8)) (l 3)) (l 17)) (l 6)) (l 15)) (f (f (l 5) (f (l 9) (l 14))) (l 4))) (l 12))) (l 16)) (l 0))),
(f (f (l 11) (l 4)) (f (f (f (f (l 16) (f (l 1) (l 12))) (l 6)) (f (f (f (f (l 13) (f (f (l 17) (l 3)) (l 9))) (f (f (l 0) (f (l 10) (l 2))) (f (l 14) (l 7)))) (l 5)) (l 8))) (l 15))),
(f (f (f (l 4) (l 15)) (f (f (f (f (f (l 7) (f (f (f (l 11) (l 5)) (l 0)) (f (l 12) (l 3)))) (l 6)) (l 16)) (f (l 14) (f (f (l 1) (l 17)) (l 10)))) (l 13))) (f (l 8) (f (l 2) (l 9))))] (by decide +kernel)
def part608 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part608 : Found part608 :=
  batch [
(f (l 6) (f (f (l 16) (f (l 9) (f (l 1) (l 13)))) (f (l 4) (f (f (f (l 12) (f (l 8) (l 11))) (f (f (l 17) (l 3)) (f (f (l 5) (f (f (l 10) (l 2)) (l 0))) (l 14)))) (f (l 7) (l 15)))))),
(f (f (f (f (l 3) (l 15)) (f (l 6) (f (f (l 7) (f (l 17) (f (f (f (l 9) (l 5)) (f (l 1) (l 12))) (l 4)))) (f (l 14) (f (l 10) (l 2)))))) (f (l 8) (l 16))) (f (f (l 0) (l 13)) (l 11))),
(f (l 4) (f (f (f (f (f (f (f (l 3) (l 16)) (f (f (f (f (l 13) (l 0)) (l 12)) (l 15)) (l 5))) (f (l 2) (l 17))) (l 8)) (f (l 10) (l 6))) (f (l 14) (l 11))) (f (l 1) (f (l 9) (l 7))))),
(f (l 5) (f (f (f (f (l 12) (f (f (l 16) (l 8)) (l 1))) (f (l 14) (l 4))) (f (f (l 11) (l 0)) (l 17))) (f (f (f (l 13) (l 9)) (f (f (f (l 10) (l 2)) (f (l 6) (l 15))) (l 3))) (l 7))))] (by decide +kernel)
def part612 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))]
theorem ok_part612 : Found part612 :=
  batch [
(f (l 8) (f (f (l 10) (f (f (f (l 1) (l 12)) (f (l 16) (l 5))) (f (f (f (l 9) (l 3)) (l 2)) (l 15)))) (f (f (f (l 14) (l 4)) (f (f (l 11) (f (l 17) (l 0))) (f (l 6) (l 13)))) (l 7)))),
(f (l 6) (f (f (l 16) (f (f (f (f (l 10) (f (l 0) (f (l 2) (l 14)))) (f (l 8) (l 17))) (l 3)) (f (f (l 4) (f (f (f (l 12) (f (l 13) (l 1))) (l 7)) (l 15))) (f (l 9) (l 5))))) (l 11))),
(f (f (f (f (l 15) (l 6)) (f (l 0) (f (l 2) (l 10)))) (f (l 11) (f (l 16) (l 4)))) (f (f (l 9) (f (l 17) (l 8))) (f (f (f (f (l 13) (l 5)) (l 1)) (l 3)) (f (f (l 7) (l 12)) (l 14))))),
(f (l 14) (f (f (f (l 9) (f (l 4) (f (f (l 12) (f (f (l 10) (l 2)) (f (l 5) (f (f (l 15) (f (f (l 3) (f (f (l 13) (l 7)) (f (l 1) (l 11)))) (l 16))) (l 17))))) (l 6)))) (l 0)) (l 8)))] (by decide +kernel)
def part616 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (l 9) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part616 : Found part616 :=
  batch [
(f (f (l 14) (f (f (f (l 8) (f (l 10) (f (l 12) (l 2)))) (l 17)) (l 4))) (f (f (f (l 5) (f (l 11) (l 1))) (f (l 15) (l 7))) (f (l 16) (f (f (f (l 0) (f (l 9) (l 6))) (l 3)) (l 13))))),
(f (f (f (f (f (f (f (l 3) (l 10)) (f (l 1) (l 14))) (l 7)) (l 4)) (l 16)) (f (f (l 9) (f (l 0) (l 12))) (l 8))) (f (f (l 15) (l 5)) (f (f (f (l 17) (l 2)) (l 11)) (f (l 6) (l 13))))),
(f (f (f (f (l 9) (f (l 2) (l 17))) (f (l 7) (l 13))) (f (l 4) (l 15))) (f (f (f (f (l 6) (l 11)) (f (f (l 1) (f (l 3) (l 0))) (l 14))) (f (l 10) (f (l 5) (l 16)))) (f (l 8) (l 12)))),
(f (f (f (f (f (l 4) (l 16)) (f (f (l 6) (l 11)) (l 2))) (f (f (f (l 8) (l 14)) (f (f (l 5) (f (f (l 12) (l 0)) (l 9))) (l 17))) (l 15))) (f (l 13) (l 3))) (f (f (l 10) (l 7)) (l 1)))] (by decide +kernel)
def cert030 := ((part600 ++ part604) ++ (part608 ++ (part612 ++ part616)))
theorem ok_cert030 : Found cert030 := (Six.append (Six.append ok_part600 ok_part604) (Six.append ok_part608 (Six.append ok_part612 ok_part616)))
end Six
