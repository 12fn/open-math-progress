import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part160 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part160 : Found part160 :=
  batch [
(f (f (f (f (f (f (l 17) (f (l 15) (f (l 5) (f (f (l 10) (f (l 1) (l 13))) (l 6))))) (f (f (l 12) (l 4)) (l 0))) (l 14)) (l 7)) (l 8)) (f (f (l 3) (f (l 9) (f (l 11) (l 2)))) (l 16))),
(f (f (f (f (l 0) (l 17)) (l 3)) (f (f (l 7) (f (l 2) (l 11))) (l 10))) (f (f (f (l 16) (f (l 8) (f (f (l 13) (l 9)) (l 12)))) (f (l 6) (f (l 14) (f (f (l 1) (l 5)) (l 4))))) (l 15))),
(f (f (l 14) (f (l 8) (f (f (f (f (l 3) (l 10)) (l 0)) (l 16)) (l 12)))) (f (f (f (f (l 11) (l 6)) (l 1)) (f (l 4) (l 17))) (f (f (f (l 7) (l 15)) (f (l 2) (l 9))) (f (l 13) (l 5))))),
(f (f (f (f (f (l 6) (l 14)) (f (l 0) (f (l 10) (l 1)))) (f (f (f (l 3) (f (l 2) (f (l 12) (l 8)))) (l 15)) (l 17))) (l 5)) (f (l 16) (f (f (l 7) (f (f (l 4) (l 11)) (l 9))) (l 13))))] (by decide +kernel)
def part164 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part164 : Found part164 :=
  batch [
(f (f (l 0) (l 4)) (f (f (f (f (f (f (l 16) (l 5)) (l 9)) (f (l 8) (f (f (f (l 3) (f (l 15) (f (l 1) (l 10)))) (l 12)) (f (l 7) (f (l 17) (l 11)))))) (f (l 6) (l 13))) (l 14)) (l 2))),
(f (l 10) (f (f (f (f (f (f (f (l 0) (f (l 1) (l 13))) (l 5)) (f (l 8) (l 15))) (f (l 7) (f (l 14) (f (f (l 9) (f (l 2) (l 11))) (f (l 16) (l 4)))))) (l 6)) (l 12)) (f (l 3) (l 17)))),
(f (l 0) (f (f (f (f (f (l 16) (f (l 7) (f (f (l 4) (l 11)) (l 1)))) (f (l 15) (f (f (f (l 10) (f (l 2) (f (l 12) (l 6)))) (l 17)) (l 5)))) (f (l 13) (l 3))) (f (l 14) (l 8))) (l 9))),
(f (l 12) (f (f (l 5) (l 16)) (f (l 3) (f (f (f (f (f (f (f (f (l 17) (l 2)) (f (f (l 4) (l 9)) (l 0))) (f (l 11) (l 8))) (l 10)) (f (l 1) (l 14))) (l 15)) (f (l 6) (l 13))) (l 7)))))] (by decide +kernel)
def part168 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))]
theorem ok_part168 : Found part168 :=
  batch [
(f (l 1) (f (f (l 0) (f (f (f (f (l 7) (l 15)) (f (f (l 14) (f (f (f (l 4) (l 13)) (f (f (l 11) (f (l 2) (l 12))) (f (l 6) (l 16)))) (l 3))) (l 9))) (l 5)) (f (l 17) (l 8)))) (l 10))),
(f (l 3) (f (l 9) (f (f (f (f (l 16) (f (l 8) (f (f (f (l 4) (l 17)) (f (f (l 14) (f (l 2) (l 10))) (f (l 7) (l 12)))) (l 6)))) (f (f (f (l 1) (l 13)) (l 11)) (l 5))) (l 15)) (l 0)))),
(f (f (f (l 12) (f (l 8) (f (l 14) (l 9)))) (f (f (l 6) (f (f (l 13) (l 7)) (f (f (f (l 15) (l 5)) (f (f (l 1) (l 11)) (l 0))) (l 3)))) (l 16))) (f (f (l 2) (l 10)) (f (l 4) (l 17)))),
(f (f (l 9) (l 1)) (f (f (l 12) (f (f (f (f (f (f (l 5) (l 13)) (l 10)) (f (f (l 15) (l 3)) (f (l 2) (l 6)))) (l 8)) (f (f (l 16) (f (l 7) (f (l 0) (l 11)))) (l 14))) (l 17))) (l 4)))] (by decide +kernel)
def part172 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part172 : Found part172 :=
  batch [
(f (f (f (l 6) (f (f (f (f (l 3) (f (f (l 2) (l 14)) (l 1))) (l 8)) (l 12)) (l 16))) (l 7)) (f (f (f (f (l 11) (f (l 0) (f (l 4) (l 13)))) (f (l 9) (l 5))) (l 17)) (f (l 10) (l 15)))),
(f (f (f (f (l 12) (l 5)) (f (l 0) (f (l 1) (l 16)))) (l 4)) (f (f (f (f (f (f (l 8) (l 17)) (f (f (l 2) (l 13)) (l 9))) (f (l 14) (f (l 3) (l 11)))) (f (l 15) (l 6))) (l 7)) (l 10))),
(f (f (l 2) (f (l 9) (l 4))) (f (f (l 7) (l 14)) (f (f (l 17) (f (f (f (l 3) (f (f (l 16) (f (l 10) (f (l 0) (f (l 1) (l 13))))) (l 6))) (f (l 8) (l 11))) (l 15))) (f (l 12) (l 5))))),
(f (f (f (l 2) (l 16)) (f (f (l 14) (l 3)) (f (f (l 11) (f (f (f (f (l 13) (f (l 7) (f (f (l 12) (l 1)) (l 0)))) (f (l 17) (f (l 4) (l 10)))) (l 6)) (l 15))) (l 8)))) (f (l 9) (l 5)))] (by decide +kernel)
def part176 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part176 : Found part176 :=
  batch [
(f (f (f (f (l 6) (l 15)) (f (l 0) (f (l 9) (l 3)))) (l 11)) (f (f (l 14) (f (f (l 7) (f (f (f (l 2) (l 13)) (f (f (l 1) (l 12)) (f (l 4) (l 16)))) (l 10))) (l 8))) (f (l 17) (l 5)))),
(f (f (f (f (f (l 2) (l 11)) (l 5)) (f (l 3) (l 14))) (f (l 9) (l 8))) (f (l 16) (f (f (f (l 6) (f (f (f (f (l 10) (l 4)) (f (l 17) (l 0))) (l 1)) (l 7))) (f (l 13) (l 12))) (l 15)))),
(f (f (l 8) (f (l 2) (f (l 9) (l 3)))) (f (f (l 16) (f (l 4) (f (f (l 11) (f (l 1) (l 14))) (f (l 5) (l 13))))) (f (l 7) (f (f (l 6) (l 17)) (f (l 12) (f (f (l 15) (l 0)) (l 10))))))),
(f (f (l 17) (l 9)) (f (f (l 3) (f (f (f (f (f (l 8) (f (f (l 5) (l 11)) (l 0))) (l 16)) (f (f (l 14) (l 4)) (f (f (l 6) (l 15)) (f (l 2) (l 1))))) (l 12)) (l 13))) (f (l 10) (l 7))))] (by decide +kernel)
def cert008 := ((part160 ++ part164) ++ (part168 ++ (part172 ++ part176)))
theorem ok_cert008 : Found cert008 := (Six.append (Six.append ok_part160 ok_part164) (Six.append ok_part168 (Six.append ok_part172 ok_part176)))
end Six
