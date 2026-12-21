import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part380 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part380 : Found part380 :=
  batch [
(f (l 14) (f (f (f (l 13) (f (l 17) (l 4))) (l 8)) (f (f (f (l 6) (f (l 7) (f (f (l 11) (f (l 9) (f (l 12) (l 0)))) (f (l 3) (l 16))))) (l 15)) (f (f (f (l 2) (l 10)) (l 1)) (l 5))))),
(f (f (l 17) (f (l 5) (f (f (l 7) (f (f (l 10) (f (l 12) (l 2))) (l 16))) (l 15)))) (f (f (l 3) (f (l 6) (f (l 11) (l 0)))) (f (f (f (l 4) (l 14)) (f (f (l 1) (l 13)) (l 9))) (l 8)))),
(f (l 5) (f (f (l 1) (f (l 2) (l 12))) (f (f (f (f (l 15) (f (f (l 11) (l 3)) (l 0))) (f (l 16) (f (f (f (l 9) (f (l 8) (l 10))) (l 4)) (f (l 14) (l 6))))) (f (l 7) (l 17))) (l 13)))),
(f (f (f (f (l 7) (l 13)) (f (f (f (l 17) (f (l 15) (f (f (f (l 11) (l 3)) (f (f (f (l 9) (l 1)) (l 12)) (l 5))) (l 16)))) (l 8)) (l 2))) (f (f (l 6) (l 10)) (l 0))) (f (l 4) (l 14)))] (by decide +kernel)
def part384 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part384 : Found part384 :=
  batch [
(f (l 4) (f (f (f (f (l 13) (f (f (f (l 6) (l 17)) (f (f (f (l 0) (f (l 1) (l 11))) (f (l 2) (l 14))) (l 7))) (l 8))) (l 16)) (f (l 15) (l 3))) (f (f (l 10) (f (l 9) (l 12))) (l 5)))),
(f (f (f (f (f (l 8) (l 10)) (f (l 13) (l 3))) (f (l 5) (f (f (l 12) (f (l 1) (f (l 0) (l 2)))) (l 17)))) (l 15)) (f (f (f (l 6) (l 14)) (f (l 4) (f (f (l 11) (l 7)) (l 9)))) (l 16))),
(f (f (f (l 16) (l 8)) (f (f (f (f (l 15) (f (l 0) (l 5))) (l 2)) (l 7)) (f (l 6) (l 12)))) (f (f (l 17) (f (l 11) (f (l 4) (l 13)))) (f (f (f (l 1) (l 10)) (l 9)) (f (l 3) (l 14))))),
(f (l 8) (f (l 11) (f (f (f (f (f (l 10) (f (l 16) (l 5))) (f (l 14) (l 2))) (l 7)) (l 6)) (f (l 17) (f (f (f (l 3) (l 13)) (f (l 15) (f (f (l 1) (l 9)) (l 0)))) (f (l 4) (l 12)))))))] (by decide +kernel)
def part388 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part388 : Found part388 :=
  batch [
(f (f (l 1) (f (l 15) (l 4))) (f (f (f (l 6) (f (f (f (l 14) (l 2)) (f (l 9) (f (l 0) (l 10)))) (f (l 8) (l 17)))) (f (f (l 13) (f (l 12) (l 7))) (f (l 3) (f (l 5) (l 16))))) (l 11))),
(f (f (f (l 11) (f (l 2) (l 14))) (f (l 15) (f (l 10) (l 6)))) (f (f (f (l 12) (f (l 7) (l 0))) (f (l 16) (l 3))) (f (f (l 4) (f (f (l 13) (f (l 9) (f (l 17) (l 1)))) (l 5))) (l 8)))),
(f (l 15) (f (f (f (l 3) (f (f (f (l 10) (f (f (l 6) (f (l 9) (f (l 16) (l 0)))) (l 12))) (l 5)) (f (l 11) (l 4)))) (f (l 14) (l 7))) (f (f (f (l 1) (f (l 13) (l 2))) (l 8)) (l 17)))),
(f (f (l 8) (f (f (f (l 17) (l 7)) (f (l 14) (f (f (l 12) (l 2)) (l 0)))) (l 6))) (f (f (l 11) (f (f (f (l 4) (l 16)) (f (f (f (l 1) (l 13)) (l 9)) (f (l 5) (l 15)))) (l 3))) (l 10)))] (by decide +kernel)
def part392 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part392 : Found part392 :=
  batch [
(f (f (l 5) (f (f (f (l 6) (f (l 17) (f (f (f (l 13) (l 2)) (f (f (l 11) (l 1)) (l 0))) (l 8)))) (f (f (l 14) (l 7)) (f (f (l 16) (l 4)) (l 10)))) (l 3))) (f (f (l 9) (l 12)) (l 15))),
(f (f (f (l 6) (f (f (l 0) (f (l 13) (l 2))) (f (f (l 5) (l 14)) (f (f (l 12) (f (l 16) (f (l 1) (f (l 3) (l 9))))) (f (l 15) (l 7)))))) (f (l 8) (l 17))) (f (f (l 11) (l 10)) (l 4))),
(f (f (l 15) (f (f (l 1) (l 11)) (l 10))) (f (f (l 4) (l 13)) (f (f (f (f (l 3) (f (l 16) (l 9))) (l 8)) (f (l 5) (f (l 6) (f (f (f (l 0) (f (l 12) (l 2))) (l 14)) (l 17))))) (l 7)))),
(f (f (f (l 14) (f (f (l 10) (l 5)) (l 15))) (f (f (f (l 12) (f (f (l 4) (f (f (f (l 1) (l 11)) (l 0)) (l 6))) (f (l 16) (l 7)))) (f (f (l 2) (l 13)) (l 9))) (l 8))) (f (l 17) (l 3)))] (by decide +kernel)
def part396 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part396 : Found part396 :=
  batch [
(f (l 7) (f (f (f (f (f (l 14) (l 8)) (f (f (l 11) (f (l 5) (l 13))) (l 2))) (l 6)) (f (f (f (l 10) (f (l 17) (l 1))) (l 3)) (f (f (l 9) (f (l 0) (l 12))) (f (l 4) (l 16))))) (l 15))),
(f (l 14) (f (f (f (f (f (l 10) (l 11)) (l 5)) (l 12)) (f (l 3) (l 17))) (f (f (l 6) (f (f (l 15) (f (f (f (l 1) (l 0)) (l 7)) (l 4))) (f (l 13) (f (l 9) (f (l 2) (l 16)))))) (l 8)))),
(f (l 8) (f (f (f (f (f (l 17) (f (f (l 15) (f (f (f (l 10) (f (l 14) (l 3))) (f (l 16) (f (f (f (l 12) (l 5)) (l 1)) (l 4)))) (f (l 7) (l 9)))) (l 6))) (l 13)) (l 2)) (l 0)) (l 11))),
(f (f (l 10) (l 3)) (f (l 0) (f (f (l 11) (f (l 6) (f (f (f (f (l 14) (f (f (f (f (l 13) (l 2)) (l 12)) (f (f (l 1) (f (l 4) (l 9))) (l 16))) (l 7))) (l 8)) (l 17)) (l 5)))) (l 15))))] (by decide +kernel)
def cert019 := ((part380 ++ part384) ++ (part388 ++ (part392 ++ part396)))
theorem ok_cert019 : Found cert019 := (Six.append (Six.append ok_part380 ok_part384) (Six.append ok_part388 (Six.append ok_part392 ok_part396)))
end Six
