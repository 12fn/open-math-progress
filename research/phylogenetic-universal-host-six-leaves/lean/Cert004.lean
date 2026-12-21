import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part80 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part80 : Found part80 :=
  batch [
(f (f (l 8) (f (l 12) (l 3))) (f (f (f (f (f (l 7) (f (f (l 14) (f (l 0) (f (l 9) (l 2)))) (l 13))) (f (l 6) (l 16))) (f (l 15) (l 5))) (f (l 1) (l 10))) (f (l 11) (f (l 4) (l 17))))),
(f (f (f (f (l 13) (l 5)) (f (f (l 3) (l 16)) (l 11))) (f (f (f (l 15) (f (f (l 2) (l 14)) (l 9))) (l 8)) (l 4))) (f (f (f (f (l 7) (l 17)) (f (l 0) (f (l 1) (l 10)))) (l 6)) (l 12))),
(f (f (l 2) (f (l 17) (l 5))) (f (f (f (f (l 12) (f (f (l 11) (l 1)) (l 7))) (l 16)) (f (f (f (l 15) (l 8)) (f (f (f (l 0) (l 10)) (l 6)) (l 3))) (l 13))) (f (l 14) (f (l 9) (l 4))))),
(f (f (l 6) (f (f (f (f (f (l 8) (l 15)) (l 9)) (l 3)) (l 12)) (l 16))) (f (f (f (f (l 7) (f (f (l 10) (l 1)) (l 0))) (f (l 4) (l 14))) (l 5)) (f (l 17) (f (l 11) (f (l 2) (l 13))))))] (by decide +kernel)
def part84 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))]
theorem ok_part84 : Found part84 :=
  batch [
(f (f (f (l 6) (f (f (f (f (l 13) (l 4)) (f (f (l 16) (f (l 12) (f (l 10) (l 1)))) (l 5))) (f (l 15) (f (l 2) (l 9)))) (l 8))) (l 17)) (f (f (f (l 0) (f (l 3) (l 11))) (l 14)) (l 7))),
(f (f (f (l 3) (f (f (l 15) (f (l 1) (l 9))) (l 5))) (f (l 11) (f (l 14) (l 8)))) (f (f (l 0) (l 10)) (f (f (f (l 13) (f (l 2) (f (l 4) (l 12)))) (f (l 6) (l 17))) (f (l 16) (l 7))))),
(f (f (l 7) (f (f (f (f (f (f (l 17) (f (f (l 0) (l 3)) (l 2))) (l 5)) (f (f (l 8) (l 13)) (l 11))) (f (f (l 6) (l 15)) (l 10))) (l 16)) (l 4))) (f (l 9) (f (f (l 12) (l 1)) (l 14)))),
(f (f (l 8) (l 16)) (f (f (f (l 5) (f (l 14) (l 2))) (f (l 4) (l 9))) (f (f (f (f (f (l 15) (f (f (l 10) (f (l 0) (f (l 13) (l 1)))) (l 17))) (l 6)) (f (l 11) (l 3))) (l 7)) (l 12))))] (by decide +kernel)
def part88 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (l 10) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part88 : Found part88 :=
  batch [
(f (f (f (l 3) (f (f (l 14) (f (f (l 1) (l 9)) (l 0))) (f (l 13) (l 8)))) (l 5)) (f (f (f (l 15) (f (f (l 16) (f (l 7) (l 12))) (f (l 2) (l 4)))) (l 10)) (f (l 17) (f (l 6) (l 11))))),
(f (l 16) (f (f (l 2) (f (l 11) (l 4))) (f (f (f (l 9) (f (l 15) (l 6))) (f (f (f (f (f (f (f (l 10) (l 1)) (l 0)) (l 7)) (f (l 3) (l 14))) (l 5)) (f (l 8) (l 12))) (l 17))) (l 13)))),
(f (f (l 8) (f (l 10) (f (f (l 5) (f (l 13) (l 12))) (f (l 4) (f (l 2) (f (l 7) (l 17))))))) (f (f (f (l 14) (f (l 0) (f (l 1) (l 9)))) (f (l 6) (l 16))) (f (l 11) (f (l 15) (l 3))))),
(f (l 1) (f (f (l 9) (f (f (f (l 14) (f (f (f (f (l 5) (f (l 6) (f (l 17) (f (l 12) (f (f (l 13) (l 3)) (l 11)))))) (f (f (l 2) (l 0)) (l 15))) (l 8)) (l 4))) (l 16)) (l 7))) (l 10)))] (by decide +kernel)
def part92 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part92 : Found part92 :=
  batch [
(f (l 7) (f (f (l 0) (f (l 12) (f (f (f (f (f (f (l 13) (f (l 14) (f (l 2) (f (l 5) (l 11))))) (l 6)) (l 16)) (f (f (l 15) (l 4)) (f (l 1) (f (l 8) (l 10))))) (l 17)) (l 3)))) (l 9))),
(f (l 12) (f (f (l 10) (f (l 14) (f (f (f (l 9) (f (l 11) (l 6))) (f (f (f (l 15) (f (l 8) (f (f (f (l 5) (l 16)) (f (l 1) (f (l 3) (l 0)))) (l 13)))) (l 4)) (l 17))) (l 7)))) (l 2))),
(f (f (f (l 5) (f (f (f (f (f (l 10) (f (l 0) (l 14))) (l 4)) (f (l 15) (l 8))) (f (f (f (l 12) (l 2)) (f (l 7) (l 1))) (l 16))) (l 17))) (l 13)) (f (f (l 9) (f (l 11) (l 3))) (l 6))),
(f (l 10) (f (f (f (l 13) (l 3)) (f (f (f (f (l 16) (f (f (l 6) (l 11)) (f (l 0) (f (l 2) (l 14))))) (f (f (l 4) (f (l 7) (f (l 9) (l 1)))) (l 15))) (f (l 17) (l 5))) (l 12))) (l 8)))] (by decide +kernel)
def part96 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part96 : Found part96 :=
  batch [
(f (f (l 2) (l 12)) (f (l 9) (f (f (f (f (f (l 13) (f (f (f (f (l 15) (l 4)) (f (l 6) (f (l 0) (f (l 1) (l 11))))) (l 7)) (l 8))) (l 17)) (f (l 14) (l 10))) (f (l 3) (l 16))) (l 5)))),
(f (l 0) (f (f (f (l 8) (l 13)) (f (f (l 14) (f (f (f (f (f (l 10) (f (l 12) (l 3))) (f (l 15) (l 5))) (f (l 7) (f (f (l 16) (l 1)) (l 9)))) (l 6)) (l 4))) (l 17))) (f (l 11) (l 2)))),
(f (f (f (l 16) (f (f (f (l 14) (l 5)) (f (l 10) (l 0))) (l 13))) (f (f (l 8) (f (f (l 2) (f (l 4) (f (l 1) (l 9)))) (l 15))) (f (l 12) (l 6)))) (f (f (l 3) (f (l 7) (l 17))) (l 11))),
(f (f (l 7) (l 15)) (f (f (f (f (l 16) (f (f (l 11) (l 2)) (l 9))) (f (l 14) (f (l 6) (f (f (f (l 13) (f (f (l 17) (l 1)) (l 10))) (l 5)) (l 8))))) (l 4)) (f (f (l 3) (l 12)) (l 0))))] (by decide +kernel)
def cert004 := ((part80 ++ part84) ++ (part88 ++ (part92 ++ part96)))
theorem ok_cert004 : Found cert004 := (Six.append (Six.append ok_part80 ok_part84) (Six.append ok_part88 (Six.append ok_part92 ok_part96)))
end Six
