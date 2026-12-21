import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part400 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part400 : Found part400 :=
  batch [
(f (l 15) (f (l 9) (f (f (l 2) (f (l 13) (f (f (l 3) (f (f (f (f (l 16) (f (l 8) (f (f (l 12) (l 1)) (l 0)))) (l 5)) (l 14)) (f (l 6) (l 10)))) (f (f (l 17) (l 7)) (l 4))))) (l 11)))),
(f (f (l 7) (f (f (l 15) (l 3)) (f (f (f (f (l 17) (l 4)) (f (f (l 11) (l 10)) (l 5))) (f (f (l 8) (f (f (f (l 2) (l 0)) (l 1)) (l 12))) (l 16))) (f (l 6) (l 14))))) (f (l 9) (l 13))),
(f (f (f (l 16) (l 4)) (l 9)) (f (f (f (l 14) (f (l 6) (f (f (f (f (f (l 0) (l 17)) (l 10)) (l 11)) (l 7)) (l 3)))) (f (f (l 1) (f (l 15) (l 2))) (f (l 13) (l 5)))) (f (l 12) (l 8)))),
(f (f (f (l 17) (f (f (l 11) (l 3)) (l 6))) (f (f (f (l 5) (f (l 16) (f (l 0) (f (l 2) (l 10))))) (f (l 7) (l 13))) (l 15))) (f (l 8) (f (f (f (l 9) (f (l 1) (l 12))) (l 4)) (l 14))))] (by decide +kernel)
def part404 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part404 : Found part404 :=
  batch [
(f (f (l 2) (f (l 3) (f (l 17) (f (f (f (l 11) (l 13)) (l 12)) (l 7))))) (f (f (l 15) (f (l 6) (f (f (l 4) (f (l 16) (f (l 10) (f (f (l 5) (l 0)) (f (l 1) (l 14)))))) (l 8)))) (l 9))),
(f (f (l 16) (f (f (f (l 4) (f (l 5) (l 12))) (f (l 11) (l 14))) (l 7))) (f (f (f (l 8) (f (f (l 17) (l 2)) (f (l 0) (f (l 1) (l 9))))) (f (l 13) (f (l 3) (l 10)))) (f (l 15) (l 6)))),
(f (f (f (f (f (f (f (f (l 12) (l 6)) (f (l 10) (l 0))) (l 3)) (l 16)) (f (f (l 13) (l 4)) (f (l 8) (l 9)))) (l 15)) (l 5)) (f (l 17) (f (f (l 14) (f (l 1) (f (l 2) (l 11)))) (l 7)))),
(f (f (l 14) (f (f (f (f (f (l 10) (l 4)) (l 1)) (l 16)) (l 13)) (l 8))) (f (f (f (f (f (l 0) (f (l 5) (l 17))) (l 2)) (f (l 12) (l 7))) (f (l 11) (l 6))) (f (f (l 3) (l 15)) (l 9))))] (by decide +kernel)
def part408 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))]
theorem ok_part408 : Found part408 :=
  batch [
(f (f (f (l 12) (f (f (f (f (l 2) (f (l 7) (l 15))) (f (l 4) (f (l 11) (f (l 14) (l 8))))) (f (f (l 6) (f (l 16) (f (l 0) (f (l 3) (l 10))))) (l 13))) (l 17))) (l 1)) (f (l 9) (l 5))),
(f (f (l 11) (l 4)) (f (f (f (f (f (l 9) (l 16)) (l 3)) (f (f (l 6) (f (f (f (f (l 17) (f (l 2) (f (l 8) (l 10)))) (l 13)) (l 5)) (l 15))) (l 12))) (l 7)) (f (f (l 1) (l 14)) (l 0)))),
(f (f (l 4) (f (f (l 12) (f (l 2) (f (f (f (l 17) (f (l 0) (f (l 13) (l 5)))) (f (l 8) (l 14))) (f (l 3) (l 15))))) (f (l 6) (l 10)))) (f (f (l 11) (l 7)) (f (f (l 1) (l 9)) (l 16)))),
(f (f (f (l 11) (f (l 1) (l 16))) (l 3)) (f (f (l 9) (f (l 4) (l 13))) (f (l 10) (f (f (l 7) (f (f (l 8) (f (f (l 5) (f (f (l 12) (l 2)) (l 0))) (l 14))) (f (l 6) (l 17)))) (l 15)))))] (by decide +kernel)
def part412 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (l 9) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part412 : Found part412 :=
  batch [
(f (f (f (l 7) (f (f (f (l 5) (l 13)) (f (l 1) (f (l 4) (l 9)))) (l 11))) (f (l 6) (l 16))) (f (f (f (f (l 15) (l 8)) (f (l 3) (f (l 0) (l 10)))) (f (l 12) (f (l 2) (l 14)))) (l 17))),
(f (f (f (f (l 10) (l 8)) (f (l 7) (f (f (l 12) (l 6)) (f (f (f (l 14) (l 2)) (l 1)) (l 9))))) (l 16)) (f (f (f (f (l 17) (f (l 0) (l 11))) (f (l 5) (l 13))) (f (l 3) (l 15))) (l 4))),
(f (l 9) (f (l 13) (f (f (f (f (f (f (l 12) (l 7)) (l 17)) (f (f (l 5) (f (f (f (l 1) (l 10)) (l 0)) (l 16))) (f (l 14) (l 4)))) (f (l 6) (f (l 11) (f (l 3) (l 15))))) (l 8)) (l 2)))),
(f (f (f (f (l 5) (l 17)) (f (f (f (l 7) (l 11)) (f (f (f (f (l 9) (f (l 0) (l 12))) (l 6)) (l 4)) (l 15))) (f (l 16) (l 2)))) (l 14)) (f (l 3) (f (l 8) (f (l 10) (f (l 13) (l 1))))))] (by decide +kernel)
def part416 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (l 9) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (l 9) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (l 9) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (l 9) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part416 : Found part416 :=
  batch [
(f (l 13) (f (f (f (l 16) (f (l 4) (f (l 8) (f (f (l 12) (l 0)) (l 10))))) (f (l 15) (f (f (f (f (l 1) (f (l 11) (l 5))) (l 3)) (l 17)) (f (f (f (l 2) (l 14)) (l 9)) (l 7))))) (l 6))),
(f (f (l 7) (f (l 12) (l 1))) (f (f (l 17) (f (f (f (f (l 0) (f (l 3) (l 11))) (f (l 5) (l 14))) (f (f (l 2) (l 13)) (l 6))) (l 16))) (f (f (f (l 9) (f (l 10) (l 4))) (l 8)) (l 15)))),
(f (f (l 16) (f (l 8) (f (l 11) (f (l 1) (l 12))))) (f (f (f (f (l 2) (f (f (l 7) (l 10)) (l 15))) (f (l 5) (l 14))) (f (f (l 3) (f (l 6) (f (f (l 13) (l 0)) (l 9)))) (l 17))) (l 4))),
(f (l 2) (f (f (l 0) (f (l 17) (f (l 13) (f (f (f (l 6) (f (l 3) (l 1))) (f (f (l 16) (f (f (l 4) (f (l 12) (l 8))) (f (f (l 14) (l 7)) (f (l 9) (l 10))))) (l 15))) (l 5))))) (l 11)))] (by decide +kernel)
def cert020 := ((part400 ++ part404) ++ (part408 ++ (part412 ++ part416)))
theorem ok_cert020 : Found cert020 := (Six.append (Six.append ok_part400 ok_part404) (Six.append ok_part408 (Six.append ok_part412 ok_part416)))
end Six
