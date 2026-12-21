import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part340 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part340 : Found part340 :=
  batch [
(f (l 1) (f (f (f (l 15) (l 6)) (f (f (l 14) (l 4)) (f (f (f (l 17) (f (f (l 9) (l 13)) (f (l 5) (l 10)))) (l 8)) (f (f (l 7) (f (l 0) (f (l 12) (l 3)))) (l 16))))) (f (l 2) (l 11)))),
(f (f (l 16) (f (l 12) (f (f (l 6) (f (f (f (l 3) (f (f (f (l 4) (f (l 9) (l 1))) (f (l 2) (l 15))) (l 14))) (l 17)) (f (l 13) (l 7)))) (l 5)))) (f (l 11) (f (f (l 10) (l 8)) (l 0)))),
(f (l 0) (f (l 10) (f (f (l 7) (l 14)) (f (f (f (l 8) (f (f (f (f (l 1) (f (l 2) (l 11))) (l 6)) (f (l 4) (l 16))) (l 15))) (f (l 12) (f (l 3) (f (l 17) (f (l 5) (l 9)))))) (l 13))))),
(f (f (l 11) (l 6)) (f (f (l 8) (f (l 9) (f (l 0) (l 14)))) (f (f (l 16) (l 7)) (f (f (f (f (l 13) (f (l 1) (l 3))) (l 4)) (f (f (l 17) (f (f (l 12) (l 2)) (l 10))) (l 5))) (l 15)))))] (by decide +kernel)
def part344 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part344 : Found part344 :=
  batch [
(f (l 10) (f (f (l 2) (l 13)) (f (f (l 8) (f (f (f (l 17) (l 7)) (f (f (l 5) (l 12)) (f (l 11) (f (l 1) (l 15))))) (f (f (l 16) (l 4)) (f (f (l 0) (f (l 3) (l 9))) (l 6))))) (l 14)))),
(f (l 15) (f (f (f (f (l 16) (l 7)) (f (l 8) (f (f (f (l 13) (l 2)) (f (f (l 5) (f (l 9) (f (l 0) (l 10)))) (f (l 3) (l 14)))) (l 12)))) (f (l 17) (l 6))) (f (l 1) (f (l 11) (l 4))))),
(f (f (l 14) (f (l 1) (l 3))) (f (f (l 8) (f (f (f (l 6) (f (l 2) (f (l 4) (l 9)))) (l 15)) (f (f (f (l 7) (l 10)) (f (l 13) (l 0))) (l 16)))) (f (f (f (l 11) (l 12)) (l 5)) (l 17)))),
(f (f (f (f (l 12) (l 0)) (l 9)) (f (l 5) (l 14))) (f (f (l 17) (l 3)) (f (l 7) (f (f (f (f (f (l 8) (f (l 1) (l 2))) (l 16)) (l 13)) (f (f (l 15) (l 4)) (l 10))) (f (l 6) (l 11))))))] (by decide +kernel)
def part348 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part348 : Found part348 :=
  batch [
(f (f (l 5) (l 15)) (f (f (f (l 14) (l 9)) (l 10)) (f (f (l 8) (f (f (f (f (f (f (f (l 1) (l 11)) (l 0)) (l 4)) (l 13)) (l 16)) (f (f (l 12) (l 7)) (f (l 3) (l 17)))) (l 6))) (l 2)))),
(f (f (f (f (l 17) (f (f (l 0) (f (l 5) (l 11))) (l 6))) (f (f (f (l 3) (f (f (l 4) (l 13)) (l 12))) (l 7)) (l 14))) (f (l 2) (l 16))) (f (l 8) (f (l 10) (f (f (l 15) (l 1)) (l 9))))),
(f (f (l 1) (f (l 3) (l 12))) (f (f (f (l 15) (f (l 8) (f (l 9) (f (l 0) (l 11))))) (f (f (f (f (l 14) (l 2)) (f (l 6) (l 10))) (f (l 13) (l 4))) (f (l 16) (l 7)))) (f (l 5) (l 17)))),
(f (l 3) (f (l 10) (f (l 9) (f (f (f (l 6) (l 16)) (f (l 5) (f (f (f (f (l 14) (l 4)) (l 12)) (f (f (l 15) (l 8)) (f (f (l 0) (l 2)) (l 1)))) (f (f (l 11) (l 17)) (l 7))))) (l 13)))))] (by decide +kernel)
def part352 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part352 : Found part352 :=
  batch [
(f (f (l 14) (f (f (f (l 13) (f (l 15) (l 4))) (f (f (f (f (l 12) (f (f (l 0) (f (l 9) (l 3))) (l 5))) (l 8)) (l 6)) (f (f (l 11) (l 16)) (l 7)))) (l 17))) (f (l 1) (f (l 2) (l 10)))),
(f (f (l 4) (l 14)) (f (f (f (l 6) (f (f (f (l 5) (l 13)) (f (f (l 15) (f (f (l 10) (l 1)) (l 0))) (l 8))) (f (f (l 16) (l 2)) (l 12)))) (l 7)) (f (f (f (l 17) (l 3)) (l 9)) (l 11)))),
(f (l 2) (f (f (l 0) (f (f (l 17) (l 7)) (f (f (l 13) (l 4)) (f (l 6) (f (f (f (l 15) (f (f (f (f (l 3) (l 10)) (l 9)) (l 16)) (l 8))) (l 5)) (f (l 12) (f (l 14) (l 1)))))))) (l 11))),
(f (f (f (l 14) (l 2)) (f (f (l 17) (l 5)) (f (l 1) (l 12)))) (f (f (l 9) (l 8)) (f (f (f (f (f (f (f (l 0) (l 11)) (l 10)) (l 15)) (f (l 13) (l 4))) (f (l 16) (l 3))) (l 7)) (l 6))))] (by decide +kernel)
def part356 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part356 : Found part356 :=
  batch [
(f (l 12) (f (f (f (f (f (f (l 4) (f (l 10) (f (l 0) (l 11)))) (l 8)) (l 14)) (f (f (f (l 16) (f (l 13) (f (f (f (l 15) (l 3)) (f (l 1) (l 6))) (l 5)))) (l 17)) (l 7))) (l 9)) (l 2))),
(f (f (f (f (l 0) (f (l 3) (l 10))) (f (l 5) (l 15))) (l 7)) (f (f (f (l 13) (l 6)) (f (f (f (f (l 11) (l 8)) (f (l 17) (l 2))) (l 14)) (l 4))) (f (l 16) (f (l 9) (f (l 1) (l 12)))))),
(f (l 14) (f (f (l 8) (f (f (f (l 10) (f (l 1) (l 12))) (f (l 4) (l 17))) (f (l 15) (f (l 6) (f (l 5) (f (l 16) (f (f (l 13) (f (f (l 2) (l 9)) (l 0))) (l 7)))))))) (f (l 11) (l 3)))),
(f (f (f (l 3) (f (f (f (l 2) (l 17)) (f (l 5) (f (f (l 8) (l 15)) (f (l 16) (f (f (l 11) (l 1)) (l 10)))))) (l 7))) (f (l 4) (l 12))) (f (f (l 13) (f (l 9) (f (l 0) (l 14)))) (l 6)))] (by decide +kernel)
def cert017 := ((part340 ++ part344) ++ (part348 ++ (part352 ++ part356)))
theorem ok_cert017 : Found cert017 := (Six.append (Six.append ok_part340 ok_part344) (Six.append ok_part348 (Six.append ok_part352 ok_part356)))
end Six
