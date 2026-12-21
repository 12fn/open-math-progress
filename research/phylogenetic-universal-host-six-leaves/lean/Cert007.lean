import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part140 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part140 : Found part140 :=
  batch [
(f (l 5) (f (f (f (l 15) (l 0)) (f (f (f (l 3) (f (l 12) (f (l 6) (f (l 16) (f (l 2) (l 1)))))) (f (f (l 17) (f (f (f (l 11) (l 10)) (l 4)) (l 14))) (l 7))) (f (l 8) (l 13)))) (l 9))),
(f (l 0) (f (f (f (f (f (l 17) (l 5)) (f (f (l 4) (f (l 9) (l 6))) (l 12))) (f (l 15) (f (f (f (f (f (l 13) (l 3)) (f (l 14) (f (l 1) (l 10)))) (l 2)) (l 8)) (l 16)))) (l 11)) (l 7))),
(f (f (f (l 14) (f (f (f (l 7) (l 12)) (l 2)) (l 6))) (f (f (l 8) (f (f (l 17) (l 4)) (l 9))) (l 11))) (f (f (l 16) (l 3)) (f (l 5) (f (f (f (f (l 1) (l 10)) (l 0)) (l 15)) (l 13))))),
(f (f (f (l 3) (l 13)) (f (l 8) (f (f (l 2) (l 12)) (l 9)))) (f (f (f (f (l 11) (l 6)) (l 0)) (l 17)) (f (f (f (l 16) (l 7)) (f (f (f (l 5) (f (l 1) (l 10))) (l 14)) (l 4))) (l 15))))] (by decide +kernel)
def part144 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part144 : Found part144 :=
  batch [
(f (f (f (l 13) (f (l 16) (f (l 3) (f (f (l 6) (l 12)) (l 0))))) (l 14)) (f (f (f (f (l 17) (l 4)) (f (f (f (l 2) (l 10)) (l 9)) (l 5))) (l 7)) (f (l 8) (f (l 15) (f (l 11) (l 1)))))),
(f (f (l 9) (f (l 8) (l 11))) (f (f (l 7) (f (f (l 12) (f (f (l 6) (l 14)) (f (l 0) (l 4)))) (l 5))) (f (l 17) (f (f (f (f (l 16) (f (l 1) (f (l 10) (l 2)))) (l 3)) (l 13)) (l 15))))),
(f (l 8) (f (f (f (l 9) (l 12)) (l 11)) (f (f (l 15) (f (l 14) (f (f (f (f (l 1) (f (l 10) (l 6))) (f (l 16) (l 4))) (l 13)) (f (f (l 5) (f (l 2) (l 0))) (f (l 17) (l 7)))))) (l 3)))),
(f (f (f (l 4) (f (l 8) (f (l 15) (f (l 1) (l 0))))) (f (f (l 17) (f (f (f (f (f (l 2) (l 11)) (l 9)) (l 6)) (l 14)) (l 12))) (l 5))) (f (f (l 16) (l 10)) (f (l 7) (f (l 3) (l 13)))))] (by decide +kernel)
def part148 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part148 : Found part148 :=
  batch [
(f (f (l 12) (f (f (f (l 6) (f (f (f (l 1) (f (l 9) (l 2))) (f (l 15) (l 7))) (l 13))) (f (l 16) (f (l 11) (l 3)))) (l 8))) (f (f (f (l 14) (f (l 10) (l 0))) (l 5)) (f (l 4) (l 17)))),
(f (f (f (f (f (f (f (l 17) (f (f (l 1) (f (l 15) (l 2))) (l 10))) (l 8)) (f (f (f (l 4) (l 13)) (l 12)) (f (l 14) (l 5)))) (l 6)) (l 16)) (l 7)) (f (f (l 9) (f (l 11) (l 0))) (l 3))),
(f (f (f (l 4) (f (f (l 13) (l 6)) (l 11))) (f (f (l 5) (f (f (l 9) (l 15)) (l 10))) (l 7))) (f (f (f (f (f (l 8) (f (f (l 1) (f (l 2) (l 0))) (l 17))) (l 12)) (l 3)) (l 14)) (l 16))),
(f (f (f (f (l 13) (f (l 5) (f (l 9) (f (l 12) (l 0))))) (l 17)) (f (l 15) (l 3))) (f (f (f (f (l 6) (l 11)) (l 16)) (f (f (f (l 7) (f (f (l 2) (l 14)) (l 1))) (l 10)) (l 4))) (l 8)))] (by decide +kernel)
def part152 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part152 : Found part152 :=
  batch [
(f (f (f (l 8) (f (f (f (l 12) (l 1)) (l 9)) (l 5))) (l 15)) (f (f (f (f (f (l 7) (l 0)) (f (l 11) (l 2))) (l 3)) (l 16)) (f (f (l 13) (f (l 17) (l 4))) (f (f (l 6) (l 10)) (l 14))))),
(f (f (f (f (l 8) (l 11)) (l 16)) (f (f (f (f (f (l 0) (f (l 2) (l 14))) (l 13)) (l 7)) (l 4)) (l 6))) (f (f (f (l 3) (l 10)) (l 17)) (f (l 12) (f (l 5) (f (f (l 15) (l 1)) (l 9)))))),
(f (f (l 14) (l 1)) (f (f (f (l 13) (l 3)) (f (f (f (l 7) (f (l 16) (l 12))) (f (f (l 8) (f (f (l 5) (f (l 15) (f (f (l 4) (l 10)) (l 0)))) (l 17))) (l 6))) (f (l 11) (l 2)))) (l 9))),
(f (f (l 6) (f (f (l 2) (f (f (l 9) (l 15)) (f (l 12) (l 3)))) (l 8))) (f (f (l 10) (f (l 13) (l 1))) (f (l 16) (f (l 17) (f (l 5) (f (f (l 7) (l 14)) (f (f (l 11) (l 4)) (l 0))))))))] (by decide +kernel)
def part156 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part156 : Found part156 :=
  batch [
(f (l 1) (f (l 11) (f (f (f (f (f (l 8) (f (f (l 7) (f (f (f (f (f (f (l 4) (l 12)) (l 0)) (l 6)) (l 15)) (l 17)) (f (l 2) (l 9)))) (l 16))) (l 13)) (l 3)) (f (l 14) (l 5))) (l 10)))),
(f (f (l 3) (l 15)) (f (f (l 10) (f (l 0) (l 11))) (f (l 8) (f (f (l 6) (f (l 13) (f (f (f (l 5) (f (f (l 4) (l 12)) (l 1))) (l 14)) (f (l 17) (l 7))))) (f (f (l 2) (l 16)) (l 9)))))),
(f (f (f (f (f (f (f (f (f (l 5) (f (f (l 9) (f (l 11) (l 2))) (l 12))) (f (l 16) (l 4))) (l 7)) (l 15)) (f (l 6) (l 17))) (l 8)) (l 1)) (l 13)) (f (f (l 3) (l 10)) (f (l 0) (l 14)))),
(f (f (f (f (f (f (l 6) (l 11)) (l 9)) (l 15)) (f (l 4) (f (l 5) (l 12)))) (f (f (l 14) (f (f (l 17) (f (f (l 8) (l 1)) (l 2))) (f (l 13) (l 3)))) (l 16))) (f (l 0) (f (l 10) (l 7))))] (by decide +kernel)
def cert007 := ((part140 ++ part144) ++ (part148 ++ (part152 ++ part156)))
theorem ok_cert007 : Found cert007 := (Six.append (Six.append ok_part140 ok_part144) (Six.append ok_part148 (Six.append ok_part152 ok_part156)))
end Six
