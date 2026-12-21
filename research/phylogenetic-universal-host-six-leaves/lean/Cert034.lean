import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part680 := [
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part680 : Found part680 :=
  batch [
(f (f (f (l 10) (l 6)) (l 3)) (f (f (l 16) (f (l 9) (f (f (f (l 14) (f (f (l 5) (f (l 15) (f (l 0) (f (l 13) (l 2))))) (l 8))) (l 7)) (l 17)))) (f (f (f (l 4) (l 12)) (l 1)) (l 11)))),
(f (l 15) (f (f (f (f (l 13) (f (f (f (f (l 3) (l 10)) (l 0)) (f (l 14) (l 5))) (l 4))) (l 16)) (f (f (f (l 11) (f (l 12) (l 7))) (l 1)) (f (f (l 2) (l 17)) (f (l 6) (l 9))))) (l 8))),
(f (f (l 2) (f (l 5) (f (l 17) (f (l 0) (l 9))))) (f (l 14) (f (f (l 6) (f (f (f (f (l 3) (l 13)) (l 12)) (l 8)) (l 4))) (f (f (f (f (l 10) (f (l 7) (l 11))) (l 1)) (l 16)) (l 15))))),
(f (f (l 8) (f (l 3) (f (l 4) (l 14)))) (f (f (f (f (f (f (l 2) (f (l 9) (l 5))) (f (l 7) (f (f (l 12) (f (l 6) (f (l 0) (f (l 10) (l 1))))) (l 11)))) (l 17)) (l 15)) (l 16)) (l 13)))] (by decide +kernel)
def part684 := [
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part684 : Found part684 :=
  batch [
(f (f (l 12) (f (l 14) (f (l 9) (f (l 4) (l 11))))) (f (l 8) (f (f (l 16) (f (f (f (f (l 15) (f (l 1) (l 7))) (f (l 10) (f (l 13) (l 0)))) (l 2)) (f (l 5) (l 17)))) (f (l 3) (l 6))))),
(f (f (l 2) (l 16)) (f (f (f (f (l 1) (f (l 7) (l 15))) (f (f (f (f (l 8) (f (f (l 10) (l 3)) (l 0))) (l 17)) (f (l 14) (l 4))) (f (l 6) (l 12)))) (l 13)) (f (f (l 11) (l 5)) (l 9)))),
(f (f (l 12) (l 1)) (f (l 9) (f (f (l 11) (f (l 4) (f (l 5) (f (f (l 3) (l 17)) (f (f (f (l 2) (l 14)) (f (f (l 16) (f (l 10) (f (l 13) (l 0)))) (l 6))) (l 7)))))) (f (l 8) (l 15))))),
(f (f (l 15) (l 5)) (f (f (f (f (f (l 3) (f (f (l 12) (f (l 9) (l 13))) (l 6))) (f (f (f (l 11) (f (l 10) (l 14))) (l 8)) (l 2))) (f (l 7) (l 17))) (f (l 4) (l 16))) (f (l 1) (l 0))))] (by decide +kernel)
def part688 := [
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part688 : Found part688 :=
  batch [
(f (f (l 10) (f (l 11) (l 1))) (f (f (l 4) (f (f (f (l 15) (f (f (f (l 16) (l 6)) (f (f (l 3) (l 12)) (l 9))) (f (l 13) (f (l 2) (f (l 7) (l 0)))))) (f (l 5) (l 14))) (l 17))) (l 8))),
(f (f (f (l 17) (l 2)) (l 13)) (f (f (l 7) (f (l 8) (f (f (f (f (l 9) (l 3)) (l 0)) (l 11)) (l 5)))) (f (f (l 15) (l 4)) (f (f (f (f (l 14) (l 1)) (l 10)) (f (l 6) (l 12))) (l 16))))),
(f (l 17) (f (f (f (f (f (f (l 8) (l 14)) (f (l 2) (l 0))) (f (l 5) (l 13))) (f (f (f (l 6) (f (f (l 11) (l 3)) (l 9))) (l 16)) (l 7))) (f (f (l 10) (f (l 1) (l 15))) (l 12))) (l 4))),
(f (f (f (f (f (l 16) (f (f (l 1) (l 13)) (l 9))) (f (l 8) (l 14))) (l 5)) (f (f (l 3) (l 15)) (f (l 11) (l 7)))) (f (f (l 6) (l 17)) (f (f (l 12) (f (f (l 0) (l 4)) (l 2))) (l 10))))] (by decide +kernel)
def part692 := [
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part692 : Found part692 :=
  batch [
(f (l 1) (f (f (l 15) (f (f (f (l 12) (f (l 5) (f (l 6) (f (f (f (l 11) (l 4)) (l 3)) (l 13))))) (f (f (l 14) (f (l 17) (f (l 0) (f (l 9) (l 2))))) (l 8))) (f (l 16) (l 7)))) (l 10))),
(f (l 16) (f (f (f (f (f (l 17) (l 5)) (f (f (l 1) (f (f (l 7) (l 9)) (l 15))) (l 13))) (f (f (f (l 12) (l 4)) (l 2)) (f (f (l 8) (l 11)) (l 14)))) (l 6)) (f (l 0) (f (l 3) (l 10))))),
(f (f (l 12) (l 1)) (f (f (l 17) (f (f (f (f (l 4) (f (f (l 9) (f (l 2) (l 13))) (f (l 15) (l 6)))) (f (l 8) (l 14))) (f (l 3) (l 11))) (f (l 16) (l 5)))) (f (l 0) (f (l 10) (l 7))))),
(f (f (l 16) (f (f (l 9) (f (l 2) (l 15))) (l 5))) (f (f (f (f (l 14) (l 3)) (f (f (l 10) (f (l 13) (l 0))) (l 8))) (f (l 17) (l 6))) (f (f (l 12) (l 7)) (f (l 1) (f (l 4) (l 11))))))] (by decide +kernel)
def part696 := [
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))]
theorem ok_part696 : Found part696 :=
  batch [
(f (f (l 4) (l 12)) (f (f (f (f (f (l 14) (l 2)) (l 10)) (l 6)) (f (f (l 17) (f (f (l 13) (f (l 8) (f (f (l 7) (f (l 16) (f (l 0) (f (l 9) (l 3))))) (l 5)))) (l 15))) (l 11))) (l 1))),
(f (f (l 7) (f (f (l 0) (f (l 10) (l 3))) (l 17))) (f (f (l 14) (f (l 11) (l 2))) (f (f (f (l 6) (l 16)) (f (f (f (l 4) (l 13)) (f (l 5) (f (l 9) (l 1)))) (f (l 12) (l 8)))) (l 15)))),
(f (f (l 3) (f (l 4) (l 12))) (f (f (f (l 2) (f (f (l 7) (l 15)) (f (f (f (l 6) (f (f (l 13) (l 0)) (l 11))) (l 14)) (l 16)))) (f (l 10) (l 5))) (f (l 17) (f (f (l 1) (l 9)) (l 8))))),
(f (f (l 11) (f (l 2) (f (f (l 5) (f (l 14) (l 0))) (l 3)))) (f (l 9) (f (l 16) (f (f (l 7) (f (f (f (l 4) (l 15)) (f (f (l 10) (f (f (l 8) (l 13)) (l 1))) (l 17))) (l 6))) (l 12)))))] (by decide +kernel)
def cert034 := ((part680 ++ part684) ++ (part688 ++ (part692 ++ part696)))
theorem ok_cert034 : Found cert034 := (Six.append (Six.append ok_part680 ok_part684) (Six.append ok_part688 (Six.append ok_part692 ok_part696)))
end Six
