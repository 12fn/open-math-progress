import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part320 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part320 : Found part320 :=
  batch [
(f (f (l 13) (l 4)) (f (l 10) (f (f (l 15) (f (f (l 11) (f (l 2) (l 14))) (f (l 16) (f (f (l 6) (l 12)) (f (f (l 17) (f (f (f (l 0) (f (l 1) (l 9))) (l 5)) (l 3))) (l 7)))))) (l 8)))),
(f (l 0) (f (f (l 11) (l 1)) (f (f (f (f (l 16) (f (l 4) (f (f (f (f (f (l 14) (l 2)) (f (l 8) (l 9))) (l 5)) (f (f (l 12) (l 3)) (l 10))) (l 7)))) (l 15)) (l 13)) (f (l 17) (l 6))))),
(f (f (f (l 6) (f (f (l 8) (f (l 15) (f (l 11) (f (l 12) (l 9))))) (l 2))) (l 7)) (f (f (l 17) (f (l 16) (f (f (f (l 10) (l 4)) (l 1)) (f (l 5) (l 14))))) (f (f (l 3) (l 13)) (l 0)))),
(f (f (f (f (f (f (l 13) (f (f (f (f (f (l 12) (f (f (l 14) (l 1)) (f (l 10) (l 6)))) (l 8)) (f (l 2) (l 11))) (l 16)) (l 15))) (l 5)) (f (l 17) (l 4))) (l 7)) (l 0)) (f (l 9) (l 3)))] (by decide +kernel)
def part324 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part324 : Found part324 :=
  batch [
(f (f (f (l 17) (f (f (l 8) (f (f (f (f (l 16) (l 7)) (l 10)) (f (l 13) (l 3))) (f (f (l 15) (l 5)) (f (f (l 0) (l 12)) (l 9))))) (l 4))) (f (f (l 14) (l 2)) (l 1))) (f (l 11) (l 6))),
(f (f (f (f (l 4) (l 13)) (f (f (f (l 0) (l 11)) (l 9)) (f (l 17) (l 5)))) (l 7)) (f (f (f (l 12) (f (l 6) (l 14))) (f (l 2) (l 16))) (f (f (f (l 15) (l 8)) (f (l 10) (l 1))) (l 3)))),
(f (f (f (l 2) (l 17)) (l 5)) (f (f (f (f (f (f (f (l 0) (l 4)) (l 1)) (f (l 16) (l 7))) (l 13)) (f (f (l 10) (f (l 15) (l 3))) (l 12))) (l 6)) (f (l 11) (f (f (l 8) (l 14)) (l 9))))),
(f (f (f (l 8) (f (f (f (l 17) (f (f (l 0) (l 5)) (l 1))) (l 12)) (l 4))) (f (l 11) (l 6))) (f (f (l 14) (f (l 16) (f (l 2) (f (f (l 13) (l 7)) (f (f (l 3) (l 9)) (l 15)))))) (l 10)))] (by decide +kernel)
def part328 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part328 : Found part328 :=
  batch [
(f (f (f (l 13) (l 9)) (l 5)) (f (f (f (l 16) (f (f (l 15) (f (f (f (l 10) (l 2)) (f (f (f (f (l 11) (l 1)) (l 0)) (l 12)) (l 7))) (l 17))) (l 6))) (l 8)) (f (f (l 4) (l 14)) (l 3)))),
(f (f (l 8) (f (f (f (l 16) (f (f (l 9) (f (l 12) (l 4))) (l 2))) (f (f (l 5) (l 14)) (f (f (l 1) (f (l 10) (l 3))) (l 7)))) (l 15))) (f (f (f (f (l 0) (l 13)) (l 11)) (l 17)) (l 6))),
(f (l 14) (f (f (f (f (f (f (f (l 12) (l 2)) (l 11)) (l 6)) (l 15)) (f (f (f (l 13) (f (l 1) (f (l 3) (l 9)))) (l 5)) (f (l 7) (l 16)))) (f (l 17) (l 8))) (f (l 0) (f (l 4) (l 10))))),
(f (f (f (f (l 13) (f (l 14) (l 11))) (l 8)) (f (f (f (l 16) (f (l 12) (f (f (l 15) (l 7)) (f (l 0) (f (l 3) (l 10)))))) (l 4)) (l 5))) (f (f (f (l 1) (f (l 6) (l 9))) (l 2)) (l 17)))] (by decide +kernel)
def part332 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part332 : Found part332 :=
  batch [
(f (f (l 13) (f (l 15) (f (f (l 2) (l 0)) (l 1)))) (f (f (f (f (f (l 8) (l 14)) (l 11)) (f (l 7) (f (f (l 3) (f (l 16) (f (l 6) (l 9)))) (l 12)))) (f (l 17) (f (l 10) (l 4)))) (l 5))),
(f (l 2) (f (l 9) (f (f (f (f (f (f (f (l 15) (l 5)) (f (l 0) (l 11))) (f (l 12) (f (f (f (l 6) (f (l 17) (f (l 10) (l 3)))) (f (l 13) (l 4))) (l 7)))) (l 8)) (l 16)) (l 14)) (l 1)))),
(f (f (l 10) (f (l 15) (l 1))) (f (f (f (l 12) (f (l 3) (l 14))) (f (f (l 5) (f (f (f (f (l 6) (f (l 16) (f (l 2) (l 9)))) (l 4)) (f (l 13) (l 8))) (l 17))) (f (l 11) (l 0)))) (l 7))),
(f (l 5) (f (f (l 15) (f (f (f (l 16) (f (f (l 1) (f (l 2) (l 9))) (l 7))) (l 13)) (f (f (f (f (f (l 0) (l 4)) (l 3)) (f (l 10) (f (l 8) (l 14)))) (f (l 17) (l 6))) (l 12)))) (l 11)))] (by decide +kernel)
def part336 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))]
theorem ok_part336 : Found part336 :=
  batch [
(f (f (l 11) (f (f (l 14) (l 6)) (f (l 8) (f (f (f (l 10) (f (l 13) (l 0))) (f (l 5) (l 15))) (l 3))))) (f (f (l 7) (f (f (l 1) (f (l 2) (l 9))) (l 16))) (f (l 17) (f (l 4) (l 12))))),
(f (l 11) (f (f (l 3) (f (f (f (f (l 9) (f (l 15) (l 8))) (f (f (f (f (l 7) (f (l 14) (f (l 0) (f (l 10) (l 1))))) (f (l 17) (l 2))) (l 6)) (l 12))) (f (l 13) (l 5))) (l 16))) (l 4))),
(f (f (l 0) (f (l 7) (l 13))) (f (f (f (f (f (f (l 15) (l 4)) (f (f (f (f (l 1) (f (l 3) (l 16))) (l 11)) (l 5)) (l 9))) (f (l 8) (l 10))) (l 17)) (f (l 6) (f (l 12) (l 14)))) (l 2))),
(f (l 15) (f (f (f (f (f (f (l 13) (f (l 3) (f (l 4) (l 10)))) (f (l 6) (f (l 2) (l 12)))) (l 11)) (l 16)) (f (l 17) (f (f (f (f (l 14) (l 1)) (l 0)) (f (l 9) (l 5))) (l 8)))) (l 7)))] (by decide +kernel)
def cert016 := ((part320 ++ part324) ++ (part328 ++ (part332 ++ part336)))
theorem ok_cert016 : Found cert016 := (Six.append (Six.append ok_part320 ok_part324) (Six.append ok_part328 (Six.append ok_part332 ok_part336)))
end Six
