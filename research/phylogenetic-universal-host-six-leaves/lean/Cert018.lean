import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part360 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part360 : Found part360 :=
  batch [
(f (l 7) (f (f (l 10) (f (l 11) (l 1))) (f (f (l 5) (f (f (f (l 14) (f (l 3) (l 9))) (f (f (l 15) (f (f (f (l 4) (l 12)) (f (l 2) (f (l 6) (l 0)))) (l 16))) (l 8))) (l 17))) (l 13)))),
(f (f (l 6) (f (l 16) (f (l 15) (f (f (l 17) (l 7)) (f (l 3) (f (f (f (l 13) (l 4)) (l 9)) (l 12))))))) (f (f (l 10) (l 8)) (f (f (f (f (l 11) (l 1)) (l 0)) (f (l 5) (l 14))) (l 2)))),
(f (f (l 9) (l 16)) (f (f (l 11) (l 6)) (f (f (f (f (f (f (l 2) (l 12)) (l 1)) (f (f (l 14) (l 4)) (f (f (l 7) (f (l 0) (f (l 10) (l 3)))) (l 17)))) (l 8)) (f (l 5) (l 15))) (l 13)))),
(f (f (l 4) (f (f (f (l 7) (f (l 0) (l 10))) (l 13)) (f (f (f (f (l 3) (l 17)) (f (l 5) (f (l 14) (f (l 15) (f (l 1) (l 12)))))) (f (l 16) (l 8))) (l 6)))) (f (l 9) (f (l 11) (l 2))))] (by decide +kernel)
def part364 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part364 : Found part364 :=
  batch [
(f (f (f (f (l 12) (f (f (f (f (l 14) (l 5)) (f (f (l 2) (l 15)) (f (l 6) (l 11)))) (f (l 17) (f (l 8) (f (l 13) (f (l 10) (l 1)))))) (l 7))) (f (l 16) (l 3))) (l 0)) (f (l 9) (l 4))),
(f (f (l 7) (f (f (f (l 10) (f (l 3) (l 15))) (l 4)) (l 11))) (f (f (l 2) (f (f (l 6) (f (l 16) (l 9))) (l 12))) (f (f (l 5) (l 17)) (f (f (l 0) (f (l 13) (l 1))) (f (l 14) (l 8)))))),
(f (f (f (l 11) (f (l 12) (l 5))) (l 6)) (f (f (f (f (l 8) (l 14)) (f (f (l 17) (l 0)) (l 10))) (f (l 3) (l 15))) (f (f (l 16) (f (f (l 13) (f (f (l 2) (l 9)) (l 1))) (l 7))) (l 4)))),
(f (f (l 4) (l 17)) (f (f (f (l 15) (f (f (l 11) (l 2)) (l 0))) (f (l 16) (l 8))) (f (f (f (f (f (l 13) (l 5)) (f (f (l 14) (l 3)) (l 9))) (l 7)) (f (f (l 1) (l 12)) (l 10))) (l 6))))] (by decide +kernel)
def part368 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))]
theorem ok_part368 : Found part368 :=
  batch [
(f (f (f (f (l 7) (l 14)) (f (f (f (l 16) (f (f (l 0) (f (l 4) (l 9))) (l 13))) (f (f (f (f (l 10) (f (l 15) (l 3))) (l 12)) (l 6)) (l 5))) (l 17))) (l 8)) (f (f (l 11) (l 2)) (l 1))),
(f (f (f (f (l 5) (f (f (l 14) (l 6)) (f (f (l 11) (l 2)) (l 15)))) (f (f (f (l 1) (f (l 3) (l 10))) (f (l 7) (l 16))) (l 12))) (f (l 4) (l 13))) (f (f (l 17) (l 0)) (f (l 9) (l 8)))),
(f (l 4) (f (f (l 2) (f (f (f (f (l 14) (l 8)) (f (f (l 10) (l 5)) (l 0))) (f (f (f (f (f (l 7) (l 11)) (l 1)) (f (l 3) (l 16))) (l 13)) (l 15))) (f (l 17) (f (l 6) (l 9))))) (l 12))),
(f (f (l 15) (l 3)) (f (f (f (l 5) (f (f (f (l 9) (f (l 7) (l 16))) (f (f (l 4) (f (f (f (l 0) (l 17)) (l 10)) (l 12))) (l 2))) (f (f (l 13) (l 11)) (l 6)))) (f (l 8) (l 14))) (l 1)))] (by decide +kernel)
def part372 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part372 : Found part372 :=
  batch [
(f (f (l 15) (l 4)) (f (f (f (f (f (l 14) (l 3)) (l 11)) (f (f (l 17) (l 8)) (f (f (f (l 6) (f (f (l 0) (f (l 13) (l 1))) (l 12))) (l 5)) (f (l 16) (l 7))))) (f (l 9) (l 2))) (l 10))),
(f (f (f (l 6) (f (f (f (l 17) (f (f (l 8) (f (l 9) (f (l 13) (l 3)))) (l 4))) (l 15)) (f (l 14) (f (l 2) (l 12))))) (f (l 7) (l 10))) (f (l 5) (f (f (l 16) (f (l 1) (l 0))) (l 11)))),
(f (f (l 15) (l 7)) (f (l 10) (f (f (f (f (l 17) (l 4)) (f (l 1) (l 11))) (f (l 14) (l 3))) (f (f (f (f (l 2) (l 12)) (f (l 5) (f (f (l 9) (f (l 13) (l 0))) (l 16)))) (l 8)) (l 6))))),
(f (f (l 5) (f (f (f (l 14) (f (l 11) (l 1))) (f (l 13) (l 7))) (l 17))) (f (f (l 16) (l 2)) (f (f (f (f (f (l 15) (f (f (l 3) (l 10)) (l 0))) (l 8)) (l 12)) (f (l 4) (l 9))) (l 6))))] (by decide +kernel)
def part376 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part376 : Found part376 :=
  batch [
(f (l 15) (f (l 1) (f (f (f (l 12) (f (f (f (f (l 6) (f (f (f (l 14) (l 8)) (f (l 11) (f (l 13) (l 2)))) (f (l 5) (l 9)))) (l 17)) (f (f (l 16) (l 10)) (l 7))) (l 3))) (l 4)) (l 0)))),
(f (f (l 7) (f (f (l 14) (l 3)) (l 1))) (f (f (f (l 11) (f (f (l 2) (f (f (l 16) (f (l 15) (f (f (f (f (l 0) (l 13)) (f (l 8) (l 9))) (l 4)) (l 17)))) (l 5))) (l 6))) (l 12)) (l 10))),
(f (f (l 0) (l 10)) (f (f (l 14) (l 6)) (f (f (f (f (f (l 7) (f (f (l 16) (f (f (l 1) (f (l 5) (l 9))) (l 15))) (l 2))) (f (l 17) (f (l 12) (l 4)))) (l 8)) (f (l 3) (l 11))) (l 13)))),
(f (f (f (f (l 0) (f (l 9) (l 5))) (l 16)) (f (l 12) (l 8))) (f (f (l 14) (f (f (f (f (l 15) (l 3)) (f (l 6) (f (l 1) (l 10)))) (f (l 2) (l 13))) (l 17))) (f (f (l 11) (l 4)) (l 7))))] (by decide +kernel)
def cert018 := ((part360 ++ part364) ++ (part368 ++ (part372 ++ part376)))
theorem ok_cert018 : Found cert018 := (Six.append (Six.append ok_part360 ok_part364) (Six.append ok_part368 (Six.append ok_part372 ok_part376)))
end Six
