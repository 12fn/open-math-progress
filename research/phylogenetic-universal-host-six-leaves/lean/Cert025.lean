import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part500 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part500 : Found part500 :=
  batch [
(f (l 4) (f (f (l 3) (f (l 17) (f (l 15) (f (f (l 6) (f (f (l 5) (f (f (l 8) (f (l 0) (l 9))) (f (l 14) (l 1)))) (l 13))) (f (l 16) (f (f (l 10) (f (l 12) (l 2))) (l 7))))))) (l 11))),
(f (f (l 11) (f (l 12) (l 1))) (f (f (f (l 14) (f (l 3) (l 9))) (f (f (f (l 8) (l 16)) (f (l 10) (l 13))) (f (f (f (l 2) (f (l 0) (l 4))) (f (l 17) (l 7))) (l 5)))) (f (l 15) (l 6)))),
(f (l 1) (f (f (l 10) (f (l 6) (f (f (f (f (f (l 2) (l 12)) (f (l 11) (l 7))) (l 4)) (l 17)) (f (f (f (l 13) (f (f (f (l 9) (l 0)) (l 5)) (l 15))) (f (l 3) (l 14))) (l 8))))) (l 16))),
(f (f (l 10) (l 7)) (f (f (l 0) (f (l 11) (l 3))) (f (f (l 2) (f (l 4) (l 9))) (f (f (l 16) (f (l 5) (f (f (f (l 6) (f (l 8) (f (l 12) (f (l 1) (l 13))))) (l 15)) (l 14)))) (l 17)))))] (by decide +kernel)
def part504 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part504 : Found part504 :=
  batch [
(f (f (l 4) (f (f (l 15) (f (l 16) (f (l 10) (f (l 3) (l 11))))) (l 6))) (f (f (f (f (f (l 12) (l 2)) (l 9)) (l 7)) (f (l 5) (l 14))) (f (f (f (l 17) (l 8)) (f (l 0) (l 1))) (l 13)))),
(f (f (l 6) (f (l 12) (f (f (l 3) (l 13)) (l 9)))) (f (f (f (f (l 17) (f (l 1) (l 10))) (f (f (f (l 11) (f (l 5) (f (f (l 0) (f (l 14) (l 2))) (l 8)))) (l 16)) (l 15))) (l 7)) (l 4))),
(f (f (l 5) (f (l 11) (f (f (l 16) (l 1)) (l 9)))) (f (f (f (f (l 3) (f (l 4) (l 10))) (f (l 6) (l 15))) (l 13)) (f (f (f (f (l 7) (f (l 0) (f (l 2) (l 14)))) (l 8)) (l 12)) (l 17)))),
(f (f (f (f (f (l 8) (l 11)) (f (l 0) (f (l 17) (l 3)))) (l 14)) (l 16)) (f (f (f (l 5) (f (l 10) (f (l 12) (l 2)))) (f (l 4) (f (f (l 7) (l 15)) (f (f (l 1) (l 13)) (l 9))))) (l 6)))] (by decide +kernel)
def part508 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part508 : Found part508 :=
  batch [
(f (l 7) (f (f (f (f (l 17) (f (f (l 1) (l 13)) (l 10))) (f (l 5) (l 14))) (f (l 15) (l 4))) (f (f (f (f (l 16) (f (l 0) (l 11))) (f (l 12) (l 8))) (l 3)) (f (l 2) (f (l 9) (l 6)))))),
(f (f (l 17) (f (l 5) (f (f (f (l 2) (f (l 0) (f (l 14) (l 7)))) (l 9)) (l 16)))) (f (f (l 15) (f (l 8) (f (f (l 12) (l 1)) (l 10)))) (f (f (f (l 11) (f (l 3) (l 13))) (l 6)) (l 4)))),
(f (f (f (f (f (f (l 2) (l 17)) (l 7)) (f (f (l 11) (l 4)) (l 14))) (l 16)) (f (l 6) (f (f (l 1) (l 10)) (l 0)))) (f (f (l 8) (f (f (f (l 9) (l 12)) (l 5)) (f (l 3) (l 15)))) (l 13))),
(f (l 11) (f (f (f (l 14) (f (f (l 8) (l 13)) (f (l 15) (l 2)))) (f (f (f (l 9) (f (l 7) (l 12))) (f (f (l 5) (f (l 0) (f (l 1) (l 16)))) (l 4))) (f (l 17) (f (l 6) (l 10))))) (l 3)))] (by decide +kernel)
def part512 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part512 : Found part512 :=
  batch [
(f (f (f (l 5) (f (l 16) (f (f (l 15) (l 8)) (f (f (f (l 17) (f (l 11) (l 0))) (f (l 12) (l 6))) (l 2))))) (f (f (l 7) (f (l 14) (f (f (l 3) (l 13)) (l 10)))) (l 4))) (f (l 1) (l 9))),
(f (f (f (f (f (f (l 1) (f (l 10) (l 3))) (f (l 6) (l 12))) (f (l 16) (l 4))) (l 7)) (l 17)) (f (f (f (f (l 13) (l 0)) (l 11)) (l 8)) (f (f (f (f (l 9) (l 5)) (l 2)) (l 15)) (l 14)))),
(f (f (f (f (f (f (f (l 16) (l 0)) (f (f (f (l 7) (f (f (l 1) (l 17)) (l 9))) (f (l 13) (l 3))) (l 15))) (f (l 12) (l 6))) (l 8)) (f (l 14) (l 11))) (l 4)) (f (f (l 10) (l 5)) (l 2))),
(f (f (f (l 5) (l 17)) (f (l 0) (f (l 1) (l 10)))) (f (f (f (f (l 14) (f (f (l 6) (f (l 15) (f (f (f (l 16) (f (l 9) (l 2))) (l 8)) (f (l 13) (l 3))))) (l 11))) (l 12)) (l 7)) (l 4)))] (by decide +kernel)
def part516 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))]
theorem ok_part516 : Found part516 :=
  batch [
(f (l 4) (f (f (f (f (f (f (f (f (l 6) (f (l 14) (l 10))) (f (l 17) (f (f (f (l 11) (l 3)) (l 1)) (l 8)))) (l 7)) (f (l 12) (f (l 15) (l 2)))) (f (l 5) (l 13))) (l 16)) (l 0)) (l 9))),
(f (f (f (f (l 3) (f (f (l 10) (f (l 16) (l 2))) (l 7))) (f (l 15) (f (l 8) (f (f (f (l 12) (l 4)) (f (f (l 11) (l 6)) (f (f (l 1) (l 13)) (l 0)))) (l 17))))) (l 5)) (f (l 9) (l 14))),
(f (l 5) (f (f (f (l 16) (f (f (f (l 6) (f (f (l 17) (f (l 12) (l 8))) (f (l 9) (f (l 2) (f (l 3) (l 14)))))) (l 7)) (f (l 15) (f (l 11) (l 1))))) (l 4)) (f (f (l 0) (l 13)) (l 10)))),
(f (l 17) (f (f (f (l 5) (f (f (f (l 12) (f (l 14) (l 0))) (l 8)) (f (l 15) (l 3)))) (f (f (f (l 9) (f (l 4) (l 13))) (f (f (l 2) (l 16)) (f (l 11) (l 6)))) (l 7))) (f (l 1) (l 10))))] (by decide +kernel)
def cert025 := ((part500 ++ part504) ++ (part508 ++ (part512 ++ part516)))
theorem ok_cert025 : Found cert025 := (Six.append (Six.append ok_part500 ok_part504) (Six.append ok_part508 (Six.append ok_part512 ok_part516)))
end Six
