import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part120 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part120 : Found part120 :=
  batch [
(f (f (l 14) (f (f (f (l 15) (l 2)) (f (l 5) (l 10))) (l 8))) (f (f (f (l 17) (f (f (f (l 9) (f (l 12) (l 1))) (l 16)) (l 6))) (l 4)) (f (f (f (l 11) (f (l 13) (l 0))) (l 7)) (l 3)))),
(f (f (f (l 9) (f (l 11) (l 2))) (l 7)) (f (f (f (f (l 0) (f (l 8) (l 10))) (l 15)) (f (l 12) (l 5))) (f (l 17) (f (f (f (f (l 13) (f (l 14) (f (l 1) (l 3)))) (l 6)) (l 16)) (l 4))))),
(f (f (l 15) (f (f (f (f (f (l 2) (f (l 3) (l 17))) (f (l 6) (l 11))) (f (l 14) (l 4))) (f (f (l 12) (f (l 9) (l 1))) (l 8))) (l 7))) (f (f (f (l 10) (f (l 0) (l 16))) (l 13)) (l 5))),
(f (f (l 10) (f (f (l 6) (f (f (f (l 2) (f (l 3) (l 0))) (l 15)) (f (l 8) (l 13)))) (l 17))) (f (l 9) (f (f (f (l 16) (l 7)) (f (f (l 12) (l 5)) (f (f (l 11) (l 1)) (l 14)))) (l 4))))] (by decide +kernel)
def part124 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part124 : Found part124 :=
  batch [
(f (f (f (l 14) (l 6)) (f (f (l 4) (l 9)) (l 0))) (f (f (l 7) (f (f (f (l 8) (f (f (f (l 2) (f (l 3) (l 11))) (l 15)) (f (l 12) (l 5)))) (l 16)) (l 17))) (f (l 10) (f (l 1) (l 13))))),
(f (f (f (f (l 4) (f (f (l 14) (f (f (f (l 0) (l 3)) (l 2)) (l 8))) (l 17))) (f (l 11) (l 7))) (l 15)) (f (f (f (l 16) (f (l 9) (f (l 1) (l 12)))) (f (l 13) (l 6))) (f (l 5) (l 10)))),
(f (l 6) (f (f (l 11) (l 15)) (f (f (l 9) (l 12)) (f (f (l 10) (f (l 5) (l 16))) (f (f (f (l 13) (f (f (f (l 14) (l 4)) (f (l 1) (f (l 2) (l 0)))) (l 3))) (f (l 7) (l 17))) (l 8)))))),
(f (f (f (f (f (f (l 12) (f (f (l 3) (f (f (l 0) (l 10)) (l 5))) (f (l 8) (l 14)))) (l 16)) (f (l 15) (l 7))) (f (l 11) (l 4))) (f (l 6) (l 13))) (f (f (f (l 9) (l 2)) (l 1)) (l 17)))] (by decide +kernel)
def part128 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))]
theorem ok_part128 : Found part128 :=
  batch [
(f (l 5) (f (f (f (f (f (f (l 11) (l 6)) (f (l 13) (l 0))) (f (f (f (f (l 17) (l 4)) (l 9)) (f (l 12) (l 3))) (f (l 15) (l 8)))) (l 14)) (f (f (l 1) (f (l 10) (l 2))) (l 7))) (l 16))),
(f (f (l 12) (f (l 14) (f (l 0) (f (l 1) (l 9))))) (f (f (f (l 7) (f (f (f (f (l 4) (l 10)) (l 17)) (f (f (f (l 5) (l 15)) (f (f (l 11) (l 3)) (l 2))) (l 13))) (l 16))) (l 6)) (l 8))),
(f (l 5) (f (f (f (f (l 14) (f (l 9) (l 1))) (l 8)) (f (f (f (f (f (f (f (l 2) (l 15)) (l 0)) (l 4)) (l 3)) (f (f (l 7) (l 13)) (l 10))) (l 12)) (f (l 11) (f (l 17) (l 6))))) (l 16))),
(f (l 4) (f (l 11) (f (f (f (f (f (l 7) (f (f (f (f (l 15) (l 2)) (l 12)) (f (f (l 1) (l 5)) (l 16))) (l 10))) (l 6)) (l 8)) (f (f (l 17) (f (l 0) (f (l 9) (l 3)))) (l 13))) (l 14))))] (by decide +kernel)
def part132 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part132 : Found part132 :=
  batch [
(f (l 17) (f (f (f (f (f (l 9) (f (l 1) (l 13))) (f (f (f (f (l 6) (l 15)) (f (f (l 3) (f (f (l 5) (l 12)) (l 0))) (l 8))) (l 7)) (l 16))) (f (f (l 2) (l 10)) (l 14))) (l 4)) (l 11))),
(f (f (l 0) (f (l 1) (l 9))) (f (f (l 16) (f (f (f (f (f (f (l 2) (l 17)) (f (l 13) (l 7))) (f (f (l 14) (l 11)) (l 4))) (f (l 10) (l 6))) (f (l 8) (l 15))) (f (l 3) (l 12)))) (l 5))),
(f (f (f (f (l 13) (f (f (l 4) (f (l 12) (l 2))) (l 17))) (l 8)) (l 6)) (f (f (f (f (f (f (l 10) (l 3)) (f (l 5) (f (l 0) (f (l 1) (l 14))))) (l 11)) (l 7)) (l 16)) (f (l 15) (l 9)))),
(f (f (f (l 4) (f (f (l 15) (f (f (f (f (f (l 7) (l 14)) (f (l 10) (f (l 11) (l 3)))) (l 5)) (f (l 9) (l 12))) (l 16))) (l 6))) (f (l 8) (l 17))) (f (f (l 1) (f (l 2) (l 0))) (l 13)))] (by decide +kernel)
def part136 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part136 : Found part136 :=
  batch [
(f (l 3) (f (f (l 0) (f (f (l 17) (f (f (l 15) (f (l 6) (f (f (l 12) (f (f (f (l 7) (l 10)) (f (l 1) (l 14))) (l 4))) (l 16)))) (f (l 5) (f (f (l 13) (l 2)) (l 11))))) (l 8))) (l 9))),
(f (f (f (l 16) (l 6)) (f (f (l 13) (l 8)) (f (f (l 1) (f (l 0) (l 4))) (l 2)))) (f (f (l 17) (f (l 12) (f (l 3) (l 5)))) (f (f (f (l 10) (f (l 11) (l 9))) (l 15)) (f (l 14) (l 7))))),
(f (l 5) (f (f (f (l 14) (f (l 17) (f (f (l 0) (f (l 10) (l 1))) (l 6)))) (l 16)) (f (f (l 8) (f (l 3) (f (l 13) (l 11)))) (f (f (f (l 9) (f (l 12) (l 2))) (l 7)) (f (l 4) (l 15)))))),
(f (f (f (f (l 1) (f (l 17) (l 3))) (f (f (f (l 15) (l 6)) (f (f (l 16) (l 4)) (f (f (l 0) (f (l 12) (l 2))) (l 8)))) (l 7))) (l 13)) (f (f (l 10) (f (l 11) (l 9))) (f (l 14) (l 5))))] (by decide +kernel)
def cert006 := ((part120 ++ part124) ++ (part128 ++ (part132 ++ part136)))
theorem ok_cert006 : Found cert006 := (Six.append (Six.append ok_part120 ok_part124) (Six.append ok_part128 (Six.append ok_part132 ok_part136)))
end Six
