import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part60 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part60 : Found part60 :=
  batch [
(f (f (l 12) (f (l 4) (f (f (l 7) (l 17)) (f (f (l 10) (l 3)) (l 0))))) (f (f (l 8) (f (f (f (l 9) (f (l 11) (l 2))) (l 14)) (f (l 16) (l 6)))) (f (f (f (l 1) (l 13)) (l 15)) (l 5)))),
(f (l 16) (f (f (l 5) (f (l 15) (f (f (l 6) (f (f (l 4) (f (l 12) (f (f (l 13) (f (f (l 1) (l 11)) (l 9))) (l 7)))) (l 2))) (f (l 17) (l 8))))) (f (f (f (l 3) (l 10)) (l 0)) (l 14)))),
(f (f (l 17) (f (f (l 5) (f (f (f (l 7) (l 15)) (f (l 0) (l 12))) (l 4))) (f (f (l 8) (f (f (f (l 11) (l 2)) (l 1)) (l 13))) (l 16)))) (f (f (l 9) (f (l 14) (l 6))) (f (l 10) (l 3)))),
(f (f (f (l 12) (f (l 2) (l 13))) (f (f (l 17) (l 1)) (f (l 0) (l 8)))) (f (f (l 14) (l 5)) (f (l 7) (f (f (l 16) (f (l 9) (l 11))) (f (l 15) (f (f (l 3) (f (l 10) (l 6))) (l 4)))))))] (by decide +kernel)
def part64 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (l 9) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part64 : Found part64 :=
  batch [
(f (l 7) (f (f (f (f (f (f (f (l 11) (l 3)) (l 1)) (f (l 4) (l 13))) (l 16)) (f (l 8) (f (l 15) (f (f (l 6) (l 10)) (l 0))))) (f (f (l 9) (f (l 12) (l 2))) (f (l 5) (l 17)))) (l 14))),
(f (f (f (f (f (l 15) (f (l 10) (l 4))) (f (f (l 7) (l 1)) (l 3))) (f (l 5) (f (l 12) (l 16)))) (l 8)) (f (f (f (l 11) (l 2)) (f (f (f (l 14) (l 9)) (l 13)) (l 6))) (f (l 17) (l 0)))),
(f (f (f (l 0) (l 2)) (f (l 17) (l 5))) (f (f (l 14) (f (f (f (l 11) (f (f (f (f (l 8) (l 9)) (l 1)) (f (f (l 4) (l 16)) (l 10))) (l 13))) (l 6)) (f (f (l 7) (l 15)) (l 12)))) (l 3))),
(f (f (l 11) (f (l 1) (f (l 4) (l 15)))) (f (l 7) (f (f (l 12) (f (l 5) (l 17))) (f (f (f (f (l 0) (f (l 16) (l 3))) (l 13)) (f (f (l 10) (f (l 9) (f (l 14) (l 2)))) (l 6))) (l 8)))))] (by decide +kernel)
def part68 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part68 : Found part68 :=
  batch [
(f (f (f (f (l 8) (l 16)) (f (f (l 3) (f (f (l 6) (l 9)) (f (l 1) (l 12)))) (l 7))) (l 15)) (f (f (f (l 4) (f (f (f (l 10) (l 2)) (l 0)) (f (l 5) (l 17)))) (f (l 14) (l 13))) (l 11))),
(f (l 10) (f (f (f (l 6) (f (l 16) (f (f (l 14) (f (f (f (l 17) (f (f (l 3) (l 11)) (l 9))) (f (l 13) (l 7))) (f (f (l 8) (l 15)) (f (f (l 4) (l 0)) (l 1))))) (l 12)))) (l 5)) (l 2))),
(f (f (f (l 7) (f (f (l 11) (f (l 1) (l 12))) (l 15))) (l 3)) (f (f (f (f (l 17) (f (f (f (l 14) (l 2)) (l 0)) (l 5))) (f (l 13) (f (f (l 16) (l 4)) (l 9)))) (f (l 8) (l 10))) (l 6))),
(f (f (l 14) (f (f (l 1) (l 17)) (l 12))) (f (f (l 5) (f (l 9) (l 0))) (f (f (f (f (f (f (l 4) (f (l 3) (f (l 2) (l 8)))) (l 15)) (l 13)) (l 16)) (f (l 10) (f (l 11) (l 6)))) (l 7))))] (by decide +kernel)
def part72 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part72 : Found part72 :=
  batch [
(f (l 1) (f (f (l 10) (f (f (f (l 3) (f (f (l 8) (f (l 7) (f (f (f (l 5) (f (l 0) (f (l 17) (l 4)))) (f (f (l 15) (f (l 2) (l 9))) (l 13))) (l 14)))) (l 12))) (l 6)) (l 16))) (l 11))),
(f (f (f (l 1) (l 16)) (f (l 12) (l 6))) (f (f (f (f (l 14) (l 8)) (f (l 10) (l 0))) (l 17)) (f (f (f (f (l 2) (f (l 3) (l 13))) (l 7)) (f (f (f (l 4) (l 11)) (l 9)) (l 15))) (l 5)))),
(f (l 10) (f (f (f (l 14) (l 5)) (f (l 4) (f (l 8) (f (l 6) (f (f (l 15) (f (f (l 0) (l 12)) (l 7))) (f (f (l 11) (f (l 13) (f (f (l 9) (l 2)) (l 1)))) (l 16))))))) (f (l 17) (l 3)))),
(f (f (l 17) (f (f (f (l 13) (l 12)) (f (f (l 6) (f (f (l 7) (f (l 1) (f (l 3) (l 9)))) (l 4))) (l 14))) (l 5))) (f (f (l 15) (f (f (l 11) (l 8)) (l 0))) (f (f (l 2) (l 16)) (l 10))))] (by decide +kernel)
def part76 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part76 : Found part76 :=
  batch [
(f (f (l 13) (f (f (f (f (l 2) (l 11)) (l 10)) (l 7)) (l 16))) (f (f (f (l 5) (f (f (f (f (l 3) (l 15)) (f (l 0) (f (l 9) (l 6)))) (l 8)) (l 14))) (l 17)) (f (l 1) (f (l 12) (l 4))))),
(f (f (f (f (l 9) (f (l 17) (l 0))) (l 5)) (f (l 3) (l 13))) (f (f (f (l 12) (f (f (f (f (l 14) (l 7)) (f (f (f (l 10) (l 4)) (l 2)) (l 15))) (f (l 1) (l 16))) (l 6))) (l 8)) (l 11))),
(f (f (l 6) (l 10)) (f (f (f (f (f (f (l 7) (f (l 12) (l 14))) (f (l 4) (f (f (l 0) (f (l 1) (l 9))) (f (l 5) (l 15))))) (l 11)) (f (f (l 8) (l 13)) (l 16))) (l 3)) (f (l 2) (l 17)))),
(f (l 5) (f (f (f (l 13) (f (l 4) (f (f (f (l 7) (f (l 16) (l 9))) (f (f (l 8) (f (l 14) (l 11))) (f (f (f (l 15) (f (l 2) (l 12))) (l 6)) (l 3)))) (l 10)))) (f (l 17) (l 1))) (l 0)))] (by decide +kernel)
def cert003 := ((part60 ++ part64) ++ (part68 ++ (part72 ++ part76)))
theorem ok_cert003 : Found cert003 := (Six.append (Six.append ok_part60 ok_part64) (Six.append ok_part68 (Six.append ok_part72 ok_part76)))
end Six
