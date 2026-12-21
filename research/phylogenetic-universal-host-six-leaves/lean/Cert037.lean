import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part740 := [
(f (f (l 0) (f (f (l 1) (f (l 2) (f (l 3) (l 4)))) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (f (l 3) (l 4)))) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (f (l 3) (l 4)))) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (f (l 3) (l 4)))) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part740 : Found part740 :=
  batch [
(f (f (f (l 8) (f (f (l 17) (l 3)) (f (l 15) (f (f (f (f (f (l 9) (f (l 12) (l 6))) (l 14)) (f (l 13) (l 5))) (f (l 16) (l 4))) (f (l 7) (l 2)))))) (l 1)) (f (l 10) (f (l 0) (l 11)))),
(f (f (f (f (l 10) (f (l 12) (l 7))) (l 17)) (l 5)) (f (l 14) (f (f (l 2) (f (f (l 15) (l 6)) (f (f (l 13) (f (f (l 16) (l 1)) (f (f (l 9) (f (l 0) (l 11))) (l 4)))) (l 8)))) (l 3)))),
(f (l 15) (f (f (f (f (f (l 3) (f (f (l 12) (l 8)) (f (f (l 13) (f (l 14) (f (f (l 0) (f (l 4) (l 9))) (l 5)))) (l 11)))) (l 7)) (l 16)) (f (l 17) (l 1))) (f (l 2) (f (l 6) (l 10))))),
(f (l 9) (f (f (l 5) (l 15)) (f (f (l 11) (f (f (f (f (f (f (f (l 0) (f (l 10) (l 1))) (l 16)) (l 12)) (f (l 14) (l 6))) (l 8)) (f (f (l 7) (l 4)) (l 13))) (f (l 2) (l 17)))) (l 3))))] (by decide +kernel)
def part744 := [
(f (f (l 0) (f (f (l 1) (f (l 2) (f (l 3) (l 4)))) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (f (l 3) (l 4)))) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (f (l 3) (l 4)))) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (f (l 3) (l 4)))) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part744 : Found part744 :=
  batch [
(f (f (l 15) (f (f (f (f (l 3) (l 11)) (l 8)) (f (l 14) (f (l 1) (l 5)))) (l 16))) (f (f (f (l 4) (l 9)) (l 6)) (f (f (l 7) (f (l 12) (f (f (l 0) (l 13)) (f (l 10) (l 2))))) (l 17)))),
(f (l 7) (f (f (l 16) (f (l 10) (f (l 12) (l 0)))) (f (f (f (l 6) (l 15)) (f (l 14) (f (l 4) (f (f (l 3) (f (f (f (l 9) (f (l 1) (l 13))) (l 8)) (f (l 11) (l 17)))) (l 2))))) (l 5)))),
(f (f (l 0) (f (l 5) (l 11))) (f (l 1) (f (f (f (f (l 14) (l 8)) (f (f (l 15) (f (f (l 13) (l 3)) (f (f (f (l 6) (f (f (l 2) (l 12)) (l 10))) (l 4)) (l 16)))) (l 9))) (l 7)) (l 17)))),
(f (l 9) (f (l 1) (f (f (l 8) (f (f (f (l 12) (l 4)) (f (f (f (l 14) (f (f (f (l 3) (f (l 5) (f (l 13) (l 11)))) (l 16)) (l 7))) (f (f (l 10) (l 2)) (l 6))) (l 17))) (l 15))) (l 0))))] (by decide +kernel)
def part748 := [
(f (f (l 0) (f (f (l 1) (f (l 2) (f (l 3) (l 4)))) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (f (l 3) (l 4)))) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (f (l 3) (l 4)))) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (f (l 3) (l 4)))) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part748 : Found part748 :=
  batch [
(f (f (f (f (f (f (f (f (l 15) (f (f (l 16) (f (l 7) (f (l 0) (f (l 1) (l 10))))) (f (l 5) (l 13)))) (l 17)) (l 4)) (l 2)) (l 3)) (f (l 6) (f (l 12) (l 11)))) (l 14)) (f (l 9) (l 8))),
(f (f (l 14) (f (f (f (l 8) (l 15)) (l 0)) (l 5))) (f (l 7) (f (f (f (l 9) (f (f (f (l 4) (l 12)) (f (l 2) (f (f (f (f (l 6) (l 17)) (l 11)) (l 1)) (l 3)))) (l 16))) (l 10)) (l 13)))),
(f (f (l 6) (f (l 8) (f (l 3) (f (f (l 13) (l 0)) (l 10))))) (f (l 15) (f (f (f (f (f (l 17) (f (l 5) (l 12))) (l 1)) (f (f (l 7) (l 9)) (f (l 16) (l 4)))) (f (l 11) (l 2))) (l 14)))),
(f (f (f (l 14) (f (f (l 12) (l 8)) (f (f (l 13) (f (f (l 1) (f (l 5) (l 9))) (l 16))) (l 6)))) (f (l 11) (l 3))) (f (f (f (l 15) (f (f (l 7) (l 10)) (l 0))) (f (l 17) (l 2))) (l 4)))] (by decide +kernel)
def part752 := [
(f (f (l 0) (f (f (l 1) (f (l 2) (f (l 3) (l 4)))) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (f (l 3) (l 4)))) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (f (l 3) (l 4)))) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (f (l 3) (l 4)))) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))]
theorem ok_part752 : Found part752 :=
  batch [
(f (f (f (l 10) (l 7)) (f (f (l 0) (f (l 13) (l 6))) (l 4))) (f (l 9) (f (f (f (f (l 16) (f (f (f (l 14) (f (l 5) (l 12))) (l 3)) (f (l 1) (l 8)))) (l 15)) (f (l 17) (l 2))) (l 11)))),
(f (f (f (f (l 6) (f (l 9) (f (l 13) (l 3)))) (f (f (l 17) (l 12)) (l 7))) (f (l 15) (l 8))) (f (f (l 11) (f (l 1) (f (f (f (f (l 5) (l 14)) (l 0)) (l 2)) (l 10)))) (f (l 4) (l 16)))),
(f (f (f (l 15) (f (f (f (f (l 4) (l 11)) (f (f (f (l 0) (l 17)) (f (l 12) (l 2))) (l 8))) (l 3)) (l 14))) (l 7)) (f (f (f (l 16) (l 1)) (f (l 6) (l 9))) (f (f (l 5) (l 13)) (l 10)))),
(f (l 6) (f (f (l 1) (f (f (f (l 17) (f (f (l 11) (l 3)) (l 8))) (f (f (f (f (f (l 5) (f (l 0) (f (l 2) (l 10)))) (f (l 7) (l 14))) (l 16)) (l 15)) (f (l 12) (l 4)))) (l 13))) (l 9)))] (by decide +kernel)
def part756 := [
(f (f (l 0) (f (f (l 1) (f (l 2) (f (l 3) (l 4)))) (f (f (l 5) (l 6)) (f (l 7) (l 8))))) (f (l 9) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (f (l 3) (l 4)))) (f (f (l 5) (l 6)) (f (l 7) (l 8))))) (f (l 9) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (f (l 3) (l 4)))) (f (f (l 5) (l 6)) (f (l 7) (l 8))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (f (l 3) (l 4)))) (f (f (l 5) (l 6)) (f (l 7) (l 8))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part756 : Found part756 :=
  batch [
(f (f (l 6) (l 17)) (f (f (f (f (l 16) (l 3)) (f (l 13) (l 7))) (f (f (f (l 14) (l 4)) (f (f (l 8) (l 11)) (l 0))) (f (f (l 15) (f (l 9) (f (l 12) (l 1)))) (l 5)))) (f (l 2) (l 10)))),
(f (f (f (f (l 6) (l 14)) (f (l 12) (l 4))) (f (f (l 7) (f (f (l 0) (l 16)) (l 9))) (f (l 3) (l 10)))) (f (f (l 17) (f (f (l 11) (l 2)) (l 8))) (f (f (f (l 15) (l 1)) (l 5)) (l 13)))),
(f (f (l 7) (l 14)) (f (f (f (l 10) (f (l 5) (l 11))) (f (l 15) (l 4))) (f (f (l 16) (f (l 6) (l 2))) (f (f (f (l 13) (f (l 8) (l 1))) (f (l 9) (f (l 0) (l 12)))) (f (l 17) (l 3)))))),
(f (f (f (l 17) (f (l 7) (l 1))) (f (f (l 10) (f (l 6) (l 15))) (f (l 3) (l 12)))) (f (f (f (f (l 9) (f (l 11) (l 8))) (l 14)) (f (l 4) (l 13))) (f (l 16) (f (l 2) (f (l 0) (l 5))))))] (by decide +kernel)
def cert037 := ((part740 ++ part744) ++ (part748 ++ (part752 ++ part756)))
theorem ok_cert037 : Found cert037 := (Six.append (Six.append ok_part740 ok_part744) (Six.append ok_part748 (Six.append ok_part752 ok_part756)))
end Six
