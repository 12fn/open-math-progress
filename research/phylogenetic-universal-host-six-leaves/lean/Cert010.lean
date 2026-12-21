import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part200 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part200 : Found part200 :=
  batch [
(f (f (f (l 9) (l 0)) (l 8)) (f (f (l 3) (f (f (f (l 11) (f (l 1) (l 14))) (f (l 13) (l 6))) (l 16))) (f (f (f (l 10) (f (f (l 2) (l 4)) (f (l 5) (l 12)))) (f (l 17) (l 7))) (l 15)))),
(f (f (f (f (l 11) (f (l 13) (l 1))) (f (l 4) (l 15))) (l 17)) (f (f (f (l 8) (l 12)) (f (f (f (f (l 14) (l 0)) (l 10)) (l 5)) (l 3))) (f (l 16) (f (l 7) (f (f (l 6) (l 9)) (l 2)))))),
(f (l 5) (f (l 11) (f (l 2) (f (l 17) (f (f (f (l 15) (f (l 9) (l 4))) (f (f (l 10) (f (l 7) (f (f (f (l 12) (l 6)) (f (f (l 1) (l 16)) (l 0))) (f (l 14) (l 3))))) (l 8))) (l 13)))))),
(f (f (f (l 9) (l 6)) (f (f (l 0) (f (l 12) (l 4))) (l 14))) (f (f (f (f (l 5) (f (f (l 10) (l 13)) (l 11))) (l 15)) (f (l 17) (f (f (f (l 3) (l 1)) (l 2)) (l 7)))) (f (l 16) (l 8))))] (by decide +kernel)
def part204 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part204 : Found part204 :=
  batch [
(f (f (l 1) (f (l 11) (l 4))) (f (f (f (l 14) (l 5)) (f (f (f (f (l 2) (f (l 3) (l 13))) (f (f (l 10) (f (l 0) (l 12))) (f (l 17) (l 6)))) (l 15)) (l 7))) (f (l 8) (f (l 9) (l 16))))),
(f (f (f (f (f (l 7) (f (l 12) (l 10))) (l 4)) (f (l 15) (l 6))) (f (l 14) (l 8))) (f (f (f (f (f (l 5) (l 16)) (f (f (l 1) (f (l 2) (l 0))) (l 13))) (l 17)) (l 3)) (f (l 9) (l 11)))),
(f (f (l 5) (f (l 16) (f (f (f (l 3) (f (f (f (l 10) (l 1)) (l 0)) (f (l 14) (l 8)))) (l 13)) (l 17)))) (f (l 11) (f (l 15) (f (l 6) (f (f (l 7) (f (l 9) (f (l 12) (l 2)))) (l 4)))))),
(f (f (f (f (f (l 1) (f (l 2) (l 14))) (f (l 13) (l 7))) (l 3)) (f (l 17) (l 5))) (f (f (f (f (l 16) (l 8)) (f (l 12) (f (l 10) (f (l 0) (l 15))))) (f (f (l 4) (l 9)) (l 11))) (l 6)))] (by decide +kernel)
def part208 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part208 : Found part208 :=
  batch [
(f (f (l 16) (f (l 5) (l 11))) (f (f (f (l 17) (f (l 0) (f (l 3) (l 9)))) (f (f (f (l 15) (l 7)) (l 10)) (l 12))) (f (f (l 4) (f (f (l 14) (l 6)) (f (f (l 2) (l 13)) (l 1)))) (l 8)))),
(f (f (l 10) (f (l 17) (l 0))) (f (f (f (l 3) (l 12)) (f (l 6) (f (f (l 15) (f (l 2) (l 9))) (f (f (f (l 4) (f (f (f (l 11) (l 1)) (l 7)) (l 16))) (f (l 5) (l 13))) (l 14))))) (l 8))),
(f (f (l 13) (f (l 11) (l 1))) (f (f (f (f (f (f (l 9) (f (l 12) (l 0))) (f (l 6) (l 16))) (l 4)) (f (l 8) (l 15))) (f (l 3) (f (l 7) (f (l 14) (f (l 2) (l 10)))))) (f (l 17) (l 5)))),
(f (f (f (l 12) (l 0)) (l 11)) (f (f (f (f (f (l 4) (f (l 17) (f (f (l 15) (f (l 1) (f (l 9) (l 2)))) (l 8)))) (f (f (l 13) (l 6)) (l 10))) (l 7)) (f (l 14) (l 3))) (f (l 5) (l 16))))] (by decide +kernel)
def part212 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part212 : Found part212 :=
  batch [
(f (f (l 5) (l 14)) (f (f (f (l 3) (l 10)) (l 1)) (f (f (f (f (f (f (l 6) (f (l 16) (f (f (l 4) (l 11)) (l 0)))) (l 12)) (l 8)) (f (f (l 15) (l 2)) (f (l 7) (l 9)))) (l 17)) (l 13)))),
(f (f (l 13) (f (f (l 10) (l 3)) (l 0))) (f (f (l 6) (l 17)) (f (f (f (f (f (l 9) (l 16)) (f (l 5) (l 14))) (f (f (l 12) (l 4)) (f (l 8) (f (f (l 11) (l 2)) (l 1))))) (l 7)) (l 15)))),
(f (f (l 11) (f (f (f (l 1) (f (l 2) (l 9))) (f (l 8) (l 14))) (l 4))) (f (f (f (f (l 15) (f (l 10) (l 6))) (f (f (l 0) (f (l 13) (l 3))) (l 7))) (f (l 12) (f (l 17) (l 5)))) (l 16))),
(f (l 11) (f (f (l 9) (f (f (l 2) (f (l 14) (l 3))) (l 10))) (f (f (f (l 16) (f (l 4) (l 12))) (f (f (f (f (l 15) (f (f (l 0) (l 8)) (l 1))) (f (l 13) (l 5))) (l 17)) (l 6))) (l 7))))] (by decide +kernel)
def part216 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))]
theorem ok_part216 : Found part216 :=
  batch [
(f (l 3) (f (f (f (f (l 5) (f (f (f (l 12) (f (l 13) (l 4))) (f (f (l 17) (l 6)) (f (f (l 0) (f (l 11) (l 2))) (l 14)))) (l 8))) (f (f (l 7) (l 10)) (f (l 16) (l 1)))) (l 15)) (l 9))),
(f (l 15) (f (f (f (l 3) (l 16)) (f (f (l 10) (l 0)) (f (l 8) (l 14)))) (f (f (f (f (l 11) (f (f (l 7) (f (f (f (l 12) (l 1)) (l 5)) (l 13))) (f (l 9) (l 6)))) (l 2)) (l 17)) (l 4)))),
(f (l 1) (f (f (l 10) (f (f (l 5) (f (f (f (f (l 11) (l 8)) (f (l 7) (f (f (f (l 12) (f (l 0) (f (l 17) (l 2)))) (f (l 6) (l 9))) (l 3)))) (l 15)) (f (l 4) (l 14)))) (l 16))) (l 13))),
(f (f (l 13) (l 5)) (f (f (f (l 16) (f (f (f (f (f (f (l 0) (f (l 1) (l 14))) (l 8)) (f (l 4) (l 11))) (l 6)) (f (l 7) (f (l 10) (l 17)))) (l 15))) (l 12)) (f (l 2) (f (l 3) (l 9)))))] (by decide +kernel)
def cert010 := ((part200 ++ part204) ++ (part208 ++ (part212 ++ part216)))
theorem ok_cert010 : Found cert010 := (Six.append (Six.append ok_part200 ok_part204) (Six.append ok_part208 (Six.append ok_part212 ok_part216)))
end Six
