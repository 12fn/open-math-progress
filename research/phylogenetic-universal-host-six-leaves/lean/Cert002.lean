import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part40 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part40 : Found part40 :=
  batch [
(f (l 4) (f (l 10) (f (f (l 2) (l 16)) (f (f (f (f (f (l 0) (l 17)) (l 11)) (f (f (f (l 1) (f (l 3) (l 13))) (l 8)) (f (l 15) (f (l 12) (l 5))))) (f (f (l 6) (l 9)) (l 14))) (l 7))))),
(f (f (f (f (l 0) (l 11)) (l 16)) (f (f (f (f (l 2) (l 13)) (l 12)) (f (f (l 1) (l 15)) (l 3))) (l 8))) (f (f (l 7) (f (f (f (l 14) (l 9)) (f (f (l 17) (l 5)) (l 10))) (l 4))) (l 6))),
(f (f (f (l 16) (f (f (f (f (l 13) (f (l 2) (f (l 4) (l 0)))) (l 3)) (l 11)) (l 8))) (f (l 7) (f (l 17) (l 12)))) (f (f (l 6) (f (l 10) (f (l 1) (l 14)))) (f (f (l 5) (l 9)) (l 15)))),
(f (l 10) (f (f (f (f (l 15) (l 5)) (l 2)) (f (l 11) (f (l 17) (f (l 7) (f (l 6) (f (f (l 9) (f (f (f (l 0) (f (l 13) (l 4))) (l 1)) (l 12))) (f (l 16) (l 8)))))))) (f (l 3) (l 14))))] (by decide +kernel)
def part44 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (l 9) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (l 9) (f (l 10) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part44 : Found part44 :=
  batch [
(f (l 10) (f (f (f (f (f (l 6) (f (f (f (f (l 17) (f (l 3) (l 12))) (l 5)) (f (f (l 4) (l 13)) (l 11))) (l 8))) (l 14)) (l 15)) (f (f (l 9) (f (l 0) (f (l 2) (l 16)))) (l 1))) (l 7))),
(f (f (f (f (l 4) (l 15)) (f (l 1) (l 9))) (f (l 2) (l 13))) (f (f (l 11) (l 7)) (f (f (f (l 5) (f (l 16) (f (l 14) (f (f (l 17) (f (f (l 3) (l 12)) (l 0))) (l 8))))) (l 6)) (l 10)))),
(f (f (l 10) (f (f (f (f (f (f (f (f (l 6) (l 16)) (f (f (l 9) (l 2)) (l 0))) (l 8)) (f (l 4) (f (l 12) (f (l 13) (l 3))))) (l 15)) (l 17)) (f (l 7) (l 14))) (l 5))) (f (l 1) (l 11))),
(f (f (l 12) (l 7)) (f (f (l 15) (f (f (l 16) (f (f (f (f (l 0) (l 11)) (l 10)) (l 14)) (f (l 4) (f (l 1) (f (l 17) (l 6)))))) (f (l 5) (f (f (l 8) (f (l 13) (l 2))) (l 3))))) (l 9)))] (by decide +kernel)
def part48 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (l 9) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (l 9) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (l 9) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (l 9) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part48 : Found part48 :=
  batch [
(f (f (l 14) (l 2)) (f (f (l 12) (f (f (f (l 6) (l 15)) (f (l 3) (f (f (l 5) (f (f (l 13) (f (f (l 1) (l 17)) (l 9))) (f (f (f (l 4) (l 11)) (l 0)) (l 7)))) (l 8)))) (l 16))) (l 10))),
(f (f (f (l 16) (f (l 11) (l 8))) (f (l 14) (l 4))) (f (f (f (l 1) (f (l 0) (l 6))) (l 12)) (f (f (f (f (f (l 15) (l 7)) (f (f (l 10) (l 2)) (l 9))) (f (l 13) (l 3))) (l 17)) (l 5)))),
(f (f (l 9) (f (f (f (f (l 2) (l 14)) (l 0)) (l 17)) (f (l 13) (f (l 15) (l 5))))) (f (f (f (l 10) (f (l 7) (l 11))) (l 12)) (f (f (f (f (f (l 3) (l 16)) (l 1)) (l 8)) (l 4)) (l 6)))),
(f (f (f (f (f (f (f (l 10) (l 0)) (l 9)) (l 12)) (f (l 8) (l 17))) (l 3)) (f (l 15) (l 6))) (f (l 11) (f (f (f (f (f (l 5) (f (l 1) (l 2))) (l 14)) (f (l 13) (l 4))) (l 16)) (l 7))))] (by decide +kernel)
def part52 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (l 9) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (l 9) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (l 9) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (l 9) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part52 : Found part52 :=
  batch [
(f (f (f (l 17) (f (f (f (f (l 4) (f (l 6) (f (l 16) (f (f (l 12) (l 1)) (l 0))))) (l 7)) (f (f (l 10) (l 13)) (l 5))) (l 15))) (l 8)) (f (f (f (f (l 3) (l 9)) (l 2)) (l 14)) (l 11))),
(f (l 9) (f (f (l 16) (f (f (f (f (l 10) (l 1)) (f (l 15) (l 5))) (f (l 7) (f (f (f (l 14) (l 11)) (l 8)) (f (l 6) (f (l 17) (f (f (l 4) (l 0)) (l 2))))))) (l 13))) (f (l 3) (l 12)))),
(f (f (f (l 7) (f (f (f (l 14) (l 0)) (l 9)) (l 13))) (f (l 16) (l 5))) (f (f (f (l 15) (f (f (l 8) (l 17)) (f (f (l 2) (f (l 1) (l 3))) (l 12)))) (l 6)) (f (l 10) (f (l 11) (l 4))))),
(f (f (f (f (l 6) (f (l 14) (f (l 9) (f (l 4) (l 12))))) (f (l 7) (l 17))) (l 8)) (f (f (f (l 16) (f (f (f (l 2) (l 11)) (l 10)) (l 5))) (l 3)) (f (f (f (l 15) (l 1)) (l 0)) (l 13))))] (by decide +kernel)
def part56 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part56 : Found part56 :=
  batch [
(f (l 11) (f (f (l 9) (l 13)) (f (f (f (l 6) (f (f (l 2) (f (l 0) (l 3))) (f (f (l 16) (f (f (l 12) (f (f (f (l 17) (l 1)) (l 10)) (l 5))) (l 15))) (l 7)))) (f (l 4) (l 14))) (l 8)))),
(f (f (f (f (f (l 6) (f (f (l 13) (f (l 14) (f (f (l 1) (l 9)) (l 0)))) (l 7))) (f (l 8) (l 17))) (f (l 2) (l 10))) (l 15)) (f (f (l 11) (f (l 16) (l 5))) (f (f (l 12) (l 4)) (l 3)))),
(f (l 9) (f (f (f (f (l 1) (l 7)) (l 13)) (f (l 5) (f (l 6) (f (l 16) (f (f (f (f (f (f (l 0) (l 12)) (l 10)) (l 8)) (f (l 14) (f (l 4) (l 2)))) (l 17)) (l 15)))))) (f (l 3) (l 11)))),
(f (f (f (l 9) (l 4)) (l 3)) (f (l 16) (f (f (f (f (f (f (f (l 14) (l 2)) (f (l 0) (f (l 11) (l 8)))) (l 13)) (l 17)) (f (l 15) (l 6))) (l 5)) (f (f (l 1) (l 12)) (f (l 7) (l 10))))))] (by decide +kernel)
def cert002 := ((part40 ++ part44) ++ (part48 ++ (part52 ++ part56)))
theorem ok_cert002 : Found cert002 := (Six.append (Six.append ok_part40 ok_part44) (Six.append ok_part48 (Six.append ok_part52 ok_part56)))
end Six
