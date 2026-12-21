import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part240 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part240 : Found part240 :=
  batch [
(f (f (l 16) (f (f (l 6) (l 9)) (l 0))) (f (f (l 14) (f (f (f (l 8) (l 17)) (f (f (l 11) (l 3)) (l 2))) (l 5))) (f (f (l 13) (l 7)) (f (f (f (l 10) (f (l 1) (l 12))) (l 15)) (l 4))))),
(f (f (f (f (l 16) (l 5)) (l 6)) (f (l 12) (f (l 4) (f (f (l 8) (l 14)) (l 10))))) (f (f (f (f (l 0) (f (l 11) (l 1))) (l 15)) (l 13)) (f (f (l 7) (l 17)) (f (f (l 2) (l 9)) (l 3))))),
(f (f (f (f (l 8) (l 15)) (f (l 3) (f (l 0) (f (l 9) (l 1))))) (f (f (l 5) (f (f (l 4) (l 14)) (f (f (f (l 10) (f (l 2) (l 13))) (l 16)) (l 7)))) (l 17))) (f (l 11) (f (l 6) (l 12)))),
(f (l 10) (f (f (l 15) (f (f (f (f (f (f (l 16) (l 2)) (f (l 9) (l 4))) (l 14)) (f (l 6) (f (l 17) (f (l 12) (f (f (l 1) (f (l 3) (l 0))) (l 8)))))) (f (l 7) (l 5))) (l 13))) (l 11)))] (by decide +kernel)
def part244 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part244 : Found part244 :=
  batch [
(f (f (f (l 14) (f (f (l 12) (l 0)) (l 9))) (l 6)) (f (f (f (f (f (l 16) (l 4)) (f (f (l 10) (l 1)) (l 8))) (f (l 15) (l 3))) (l 17)) (f (f (f (l 11) (f (l 13) (l 2))) (l 5)) (l 7)))),
(f (l 11) (f (f (f (f (l 17) (f (f (f (l 14) (f (l 6) (f (f (l 2) (l 12)) (l 10)))) (f (l 4) (l 13))) (f (f (l 1) (f (l 0) (l 7))) (l 3)))) (f (l 16) (l 8))) (l 5)) (f (l 9) (l 15)))),
(f (l 15) (f (f (f (f (f (l 12) (l 6)) (l 10)) (f (f (l 7) (l 16)) (f (f (l 9) (l 0)) (f (l 3) (l 13))))) (f (f (f (l 14) (l 5)) (f (f (f (l 11) (l 2)) (l 1)) (l 8))) (l 17))) (l 4))),
(f (f (l 11) (f (f (f (f (l 8) (f (l 10) (f (f (f (l 13) (f (l 9) (l 4))) (l 16)) (f (l 12) (f (l 3) (f (l 6) (l 0))))))) (f (l 5) (l 15))) (l 17)) (l 7))) (f (l 1) (f (l 2) (l 14))))] (by decide +kernel)
def part248 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part248 : Found part248 :=
  batch [
(f (f (l 11) (l 0)) (f (l 10) (f (f (f (l 14) (f (f (f (l 5) (l 15)) (f (f (l 12) (f (f (l 1) (l 3)) (l 16))) (l 8))) (f (l 4) (f (f (l 13) (l 7)) (f (l 9) (l 2)))))) (l 17)) (l 6)))),
(f (f (l 12) (l 8)) (f (l 2) (f (l 9) (f (f (f (f (f (l 10) (l 6)) (l 1)) (l 15)) (f (f (f (l 17) (l 5)) (f (l 7) (f (f (f (l 11) (l 3)) (f (l 14) (l 0))) (l 13)))) (l 4))) (l 16))))),
(f (l 10) (f (f (l 3) (f (f (f (l 6) (l 12)) (f (f (f (f (l 5) (l 11)) (l 0)) (l 15)) (f (l 17) (f (f (l 4) (f (f (l 9) (f (l 13) (l 2))) (l 7))) (l 14))))) (l 8))) (f (l 16) (l 1)))),
(f (f (l 15) (f (l 11) (l 8))) (f (f (f (l 4) (f (f (l 2) (l 12)) (l 7))) (l 17)) (f (f (f (l 3) (l 13)) (f (f (l 16) (f (f (l 6) (l 14)) (f (l 0) (f (l 1) (l 9))))) (l 5))) (l 10))))] (by decide +kernel)
def part252 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part252 : Found part252 :=
  batch [
(f (f (l 6) (f (l 10) (f (l 15) (l 3)))) (f (f (f (f (l 17) (f (f (l 8) (l 12)) (f (f (l 1) (f (l 9) (l 2))) (l 14)))) (f (l 4) (l 16))) (l 0)) (f (f (l 11) (f (l 13) (l 5))) (l 7)))),
(f (f (l 10) (l 4)) (f (f (f (f (f (f (l 1) (f (l 2) (l 14))) (l 3)) (f (l 8) (l 12))) (l 17)) (l 5)) (f (f (f (l 15) (f (l 0) (l 9))) (l 7)) (f (f (l 13) (l 6)) (f (l 16) (l 11)))))),
(f (f (l 11) (f (l 17) (l 7))) (f (f (f (l 2) (f (l 1) (l 3))) (f (l 15) (l 6))) (f (f (f (f (l 12) (l 4)) (f (f (f (l 13) (l 8)) (f (f (l 0) (l 10)) (l 16))) (l 5))) (l 14)) (l 9)))),
(f (f (f (f (f (l 6) (l 13)) (f (f (l 2) (l 9)) (l 0))) (f (l 16) (l 5))) (f (l 8) (f (l 12) (l 17)))) (f (f (l 4) (f (l 15) (f (l 7) (f (l 10) (l 1))))) (f (l 11) (f (l 14) (l 3)))))] (by decide +kernel)
def part256 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part256 : Found part256 :=
  batch [
(f (f (f (l 15) (l 2)) (l 1)) (f (f (f (f (l 11) (l 7)) (f (f (f (f (f (l 12) (f (l 5) (l 17))) (f (l 6) (f (l 0) (f (l 9) (l 4))))) (l 14)) (l 16)) (l 10))) (l 8)) (f (l 3) (l 13)))),
(f (f (f (l 13) (f (f (l 8) (l 15)) (f (f (f (l 2) (l 12)) (l 0)) (l 5)))) (l 16)) (f (f (f (f (l 11) (l 3)) (f (f (l 1) (f (l 14) (l 6))) (l 9))) (l 4)) (f (f (l 7) (l 17)) (l 10)))),
(f (f (l 3) (l 16)) (f (f (l 1) (f (l 9) (l 2))) (f (f (l 7) (f (f (f (f (f (f (l 11) (f (l 17) (l 0))) (l 8)) (f (l 10) (f (l 6) (l 14)))) (f (l 12) (l 5))) (l 4)) (l 15))) (l 13)))),
(f (f (f (f (f (f (l 13) (f (l 3) (f (l 9) (f (l 15) (l 1))))) (f (l 8) (l 17))) (l 14)) (l 4)) (f (l 7) (l 11))) (f (f (l 10) (l 5)) (f (l 6) (f (f (l 0) (f (l 2) (l 12))) (l 16)))))] (by decide +kernel)
def cert012 := ((part240 ++ part244) ++ (part248 ++ (part252 ++ part256)))
theorem ok_cert012 : Found cert012 := (Six.append (Six.append ok_part240 ok_part244) (Six.append ok_part248 (Six.append ok_part252 ok_part256)))
end Six
