import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part560 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part560 : Found part560 :=
  batch [
(f (f (l 11) (f (l 4) (f (l 9) (l 15)))) (f (l 2) (f (f (f (f (l 6) (l 10)) (f (f (f (l 12) (f (f (l 17) (l 3)) (l 1))) (l 5)) (l 7))) (f (l 14) (f (l 0) (l 13)))) (f (l 8) (l 16))))),
(f (f (l 7) (f (f (f (l 14) (f (l 8) (f (l 13) (l 9)))) (f (f (f (f (l 0) (f (l 12) (l 1))) (l 17)) (l 6)) (f (l 11) (f (l 4) (l 15))))) (f (l 16) (l 5)))) (f (l 2) (f (l 10) (l 3)))),
(f (f (f (l 15) (l 5)) (f (f (f (l 17) (f (l 6) (f (l 16) (f (f (l 14) (f (l 2) (f (l 1) (f (l 0) (l 3))))) (f (l 9) (l 8)))))) (f (l 13) (l 7))) (l 4))) (f (l 11) (f (l 10) (l 12)))),
(f (f (f (l 14) (f (f (f (l 17) (l 3)) (f (f (f (f (l 0) (f (l 13) (l 2))) (l 8)) (l 16)) (f (l 15) (f (l 7) (f (l 5) (f (l 10) (f (l 4) (l 11)))))))) (l 12))) (l 1)) (f (l 9) (l 6)))] (by decide +kernel)
def part564 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part564 : Found part564 :=
  batch [
(f (f (f (l 13) (l 4)) (l 2)) (f (f (f (f (f (f (f (l 6) (l 15)) (f (l 14) (f (f (l 1) (f (f (l 11) (f (l 12) (l 0))) (l 3))) (f (l 17) (l 8))))) (l 7)) (l 9)) (l 16)) (l 5)) (l 10))),
(f (f (l 17) (f (f (f (f (l 3) (f (l 5) (f (f (l 10) (l 2)) (l 0)))) (l 14)) (l 4)) (l 13))) (f (f (f (l 15) (f (l 6) (f (f (l 11) (l 1)) (l 9)))) (f (l 12) (l 8))) (f (l 7) (l 16)))),
(f (f (l 14) (l 5)) (f (f (f (f (f (l 12) (l 8)) (f (f (l 3) (l 15)) (l 2))) (f (f (l 4) (f (l 6) (f (l 9) (f (l 1) (l 11))))) (f (l 16) (l 7)))) (l 17)) (f (f (l 13) (l 0)) (l 10)))),
(f (l 2) (f (f (f (f (l 17) (f (f (f (l 16) (l 8)) (f (f (l 11) (l 4)) (f (l 0) (l 12)))) (f (f (l 14) (l 7)) (f (f (f (l 15) (l 1)) (l 10)) (l 5))))) (f (l 13) (l 3))) (l 6)) (l 9)))] (by decide +kernel)
def part568 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part568 : Found part568 :=
  batch [
(f (f (l 11) (f (l 13) (l 1))) (f (l 4) (f (f (f (l 14) (f (f (f (l 16) (f (l 6) (f (l 12) (f (f (l 3) (l 0)) (l 2))))) (f (l 10) (l 5))) (f (f (l 17) (l 9)) (l 7)))) (l 8)) (l 15)))),
(f (f (l 6) (f (f (l 17) (l 3)) (f (f (l 11) (f (l 13) (l 10))) (l 8)))) (f (f (l 15) (l 1)) (f (f (l 14) (f (f (f (l 12) (l 4)) (f (f (l 5) (l 9)) (f (l 0) (l 16)))) (l 7))) (l 2)))),
(f (f (l 12) (l 2)) (f (f (f (f (l 15) (l 4)) (f (f (l 8) (f (f (l 16) (f (f (f (l 14) (l 3)) (f (l 0) (f (l 1) (l 9)))) (l 11))) (l 17))) (f (l 6) (f (l 13) (l 5))))) (l 7)) (l 10))),
(f (l 11) (f (f (l 10) (f (f (f (f (l 8) (f (f (l 7) (f (f (f (f (l 9) (f (l 5) (l 12))) (l 15)) (f (l 4) (l 14))) (f (l 17) (l 1)))) (l 6))) (l 13)) (f (l 2) (l 16))) (l 3))) (l 0)))] (by decide +kernel)
def part572 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part572 : Found part572 :=
  batch [
(f (f (f (l 16) (l 8)) (f (f (f (l 0) (f (l 13) (l 2))) (l 6)) (l 3))) (f (f (f (l 10) (l 14)) (f (f (f (l 7) (f (l 17) (l 11))) (f (f (f (l 5) (l 9)) (l 1)) (l 4))) (l 15))) (l 12))),
(f (l 7) (f (f (f (l 10) (f (l 14) (l 1))) (f (l 13) (l 4))) (f (l 16) (f (f (f (l 2) (f (l 17) (l 8))) (f (l 12) (f (l 5) (l 9)))) (f (l 6) (f (l 15) (f (f (l 3) (l 11)) (l 0)))))))),
(f (f (l 13) (f (f (f (f (f (f (f (l 2) (f (f (l 11) (f (l 0) (l 12))) (l 3))) (l 15)) (f (l 9) (l 8))) (l 6)) (l 17)) (l 16)) (l 5))) (f (f (l 7) (l 14)) (f (l 1) (f (l 4) (l 10))))),
(f (f (f (l 6) (f (f (l 2) (f (l 4) (f (l 12) (l 11)))) (f (l 7) (l 16)))) (l 8)) (f (f (f (l 17) (f (l 3) (f (f (f (l 0) (l 13)) (l 9)) (l 5)))) (f (l 15) (f (l 1) (l 10)))) (l 14)))] (by decide +kernel)
def part576 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part576 : Found part576 :=
  batch [
(f (l 16) (f (f (f (l 8) (f (f (l 14) (f (l 2) (l 11))) (l 3))) (f (f (l 6) (f (l 9) (f (l 1) (l 13)))) (l 4))) (f (f (f (f (l 17) (l 5)) (f (l 0) (l 10))) (f (l 7) (l 12))) (l 15)))),
(f (f (f (l 3) (f (f (f (f (f (l 1) (f (l 11) (l 5))) (l 17)) (f (f (l 15) (f (l 4) (l 10))) (f (l 13) (l 8)))) (f (l 14) (l 6))) (l 7))) (l 12)) (f (f (l 0) (f (l 2) (l 9))) (l 16))),
(f (f (f (f (f (l 7) (l 16)) (f (l 9) (l 0))) (f (f (l 4) (f (l 12) (f (f (f (l 15) (l 2)) (l 10)) (l 14)))) (l 8))) (l 17)) (f (f (l 5) (l 13)) (f (f (l 1) (f (l 11) (l 3))) (l 6)))),
(f (f (f (l 2) (f (l 0) (l 4))) (l 14)) (f (f (l 11) (l 7)) (f (f (f (l 16) (f (f (f (f (l 17) (l 8)) (f (f (f (l 15) (l 1)) (f (l 9) (l 3))) (l 13))) (l 12)) (l 6))) (l 5)) (l 10))))] (by decide +kernel)
def cert028 := ((part560 ++ part564) ++ (part568 ++ (part572 ++ part576)))
theorem ok_cert028 : Found cert028 := (Six.append (Six.append ok_part560 ok_part564) (Six.append ok_part568 (Six.append ok_part572 ok_part576)))
end Six
