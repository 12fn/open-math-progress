import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1060 := [
(f (f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1060 : Found part1060 :=
  batch [
(f (l 10) (f (f (f (f (l 3) (f (f (l 9) (l 8)) (l 13))) (f (f (f (f (f (l 14) (f (l 7) (f (l 4) (f (f (l 11) (l 5)) (l 2))))) (l 16)) (f (l 12) (l 6))) (l 15)) (l 1))) (l 17)) (l 0))),
(f (l 12) (f (f (f (f (l 17) (l 5)) (f (l 0) (l 10))) (f (f (f (f (f (l 13) (l 9)) (l 7)) (l 3)) (f (f (f (l 6) (l 11)) (l 16)) (l 1))) (f (l 8) (l 14)))) (f (l 15) (f (l 2) (l 4))))),
(f (f (l 7) (l 9)) (f (l 3) (f (f (l 16) (f (f (f (f (f (l 14) (l 1)) (f (l 10) (l 6))) (f (f (f (l 12) (l 5)) (l 2)) (l 17))) (f (l 8) (l 11))) (l 15))) (f (l 4) (f (l 13) (l 0)))))),
(f (l 0) (f (f (f (l 16) (l 5)) (f (f (f (f (f (l 13) (l 1)) (f (l 10) (l 4))) (f (f (l 11) (l 3)) (f (l 17) (l 7)))) (f (l 15) (l 6))) (f (f (l 8) (l 14)) (f (l 2) (l 9))))) (l 12)))] (by decide +kernel)
def part1064 := [
(f (f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))]
theorem ok_part1064 : Found part1064 :=
  batch [
(f (f (f (l 5) (l 9)) (f (l 14) (l 1))) (f (f (f (f (f (f (f (f (l 4) (f (l 12) (l 2))) (f (l 16) (l 7))) (f (l 13) (l 6))) (l 8)) (l 10)) (l 15)) (f (l 3) (l 17))) (f (l 0) (l 11)))),
(f (f (l 11) (f (l 16) (l 4))) (f (f (f (f (l 9) (l 7)) (f (l 13) (l 2))) (f (f (f (f (f (l 5) (l 14)) (l 10)) (f (l 6) (f (l 15) (l 3)))) (f (l 17) (l 8))) (f (l 1) (l 12)))) (l 0))),
(f (l 0) (f (f (l 9) (l 4)) (f (f (f (l 12) (f (l 7) (l 13))) (f (f (f (f (f (f (l 14) (l 3)) (l 8)) (l 11)) (f (l 10) (f (l 6) (f (l 16) (l 1))))) (f (l 2) (l 17))) (l 5))) (l 15)))),
(f (f (f (l 11) (l 3)) (f (f (l 15) (f (f (f (f (l 0) (l 12)) (l 14)) (l 8)) (f (l 2) (f (l 17) (l 6))))) (f (l 7) (l 16)))) (f (l 5) (f (f (l 10) (f (l 1) (f (l 13) (l 4)))) (l 9))))] (by decide +kernel)
def part1068 := [
(f (f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))]
theorem ok_part1068 : Found part1068 :=
  batch [
(f (f (l 14) (f (f (l 7) (l 11)) (l 0))) (f (f (f (f (l 16) (f (f (l 4) (l 12)) (l 2))) (f (l 13) (f (f (l 6) (l 9)) (l 1)))) (f (l 15) (l 8))) (f (f (l 10) (f (l 17) (l 5))) (l 3)))),
(f (l 8) (f (f (f (l 14) (l 0)) (f (f (f (f (l 6) (l 17)) (f (f (f (f (l 16) (l 3)) (f (l 9) (l 7))) (f (l 15) (f (l 4) (l 11)))) (l 5))) (f (l 12) (l 1))) (f (l 2) (l 13)))) (l 10))),
(f (l 14) (f (f (f (f (f (f (l 15) (l 3)) (f (f (l 2) (f (f (l 5) (l 13)) (l 9))) (f (l 16) (f (l 11) (l 1))))) (f (l 12) (l 8))) (f (l 17) (l 6))) (f (f (l 0) (l 10)) (l 7))) (l 4))),
(f (f (f (l 12) (f (l 15) (l 4))) (f (l 2) (l 13))) (f (f (l 16) (l 0)) (f (f (l 11) (f (l 8) (f (f (f (l 3) (f (l 10) (l 5))) (f (l 14) (f (l 6) (l 9)))) (l 7)))) (f (l 1) (l 17)))))] (by decide +kernel)
def part1072 := [
(f (f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1072 : Found part1072 :=
  batch [
(f (f (f (l 6) (l 12)) (f (f (f (f (l 15) (l 7)) (l 1)) (f (l 2) (f (f (l 5) (l 13)) (l 9)))) (l 17))) (f (f (l 11) (f (f (l 14) (l 8)) (l 0))) (f (f (l 16) (l 3)) (f (l 4) (l 10))))),
(f (f (f (l 17) (l 0)) (f (l 10) (l 6))) (f (f (l 3) (f (l 13) (l 8))) (f (f (l 16) (f (f (l 12) (f (f (f (l 9) (f (f (f (l 1) (l 11)) (l 15)) (l 4))) (l 7)) (l 5))) (l 2))) (l 14)))),
(f (l 7) (f (f (f (f (f (l 3) (l 13)) (f (f (f (f (l 11) (l 0)) (l 5)) (l 17)) (l 2))) (l 15)) (f (f (f (f (l 1) (l 16)) (f (l 9) (l 4))) (f (l 12) (f (l 8) (l 14)))) (l 6))) (l 10))),
(f (f (f (f (l 8) (f (l 9) (l 3))) (l 16)) (f (f (f (l 15) (f (f (l 4) (l 12)) (l 1))) (f (f (f (l 14) (l 2)) (l 10)) (l 6))) (f (l 17) (l 7)))) (f (f (l 11) (f (l 13) (l 0))) (l 5)))] (by decide +kernel)
def part1076 := [
(f (f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))]
theorem ok_part1076 : Found part1076 :=
  batch [
(f (l 8) (f (f (f (f (f (f (l 4) (l 12)) (l 3)) (l 14)) (f (l 5) (f (l 1) (l 10)))) (f (l 0) (f (f (l 17) (l 7)) (f (f (f (l 2) (l 16)) (f (l 9) (f (l 13) (l 6)))) (l 15))))) (l 11))),
(f (l 2) (f (f (l 5) (f (f (f (l 8) (f (l 9) (f (l 0) (l 14)))) (f (f (f (l 16) (f (f (l 10) (l 4)) (l 3))) (f (f (l 1) (l 12)) (f (l 6) (l 13)))) (f (l 17) (l 7)))) (l 15))) (l 11))),
(f (l 17) (f (f (f (l 9) (f (f (f (f (l 12) (l 6)) (f (f (l 16) (f (l 3) (f (l 10) (l 5)))) (f (l 8) (f (f (l 13) (l 0)) (l 11))))) (l 15)) (f (f (l 14) (l 4)) (l 1)))) (l 7)) (l 2))),
(f (f (f (f (f (f (f (l 13) (l 1)) (f (l 6) (l 11))) (f (l 0) (f (l 4) (l 17)))) (l 15)) (l 16)) (l 8)) (f (f (f (f (l 3) (l 10)) (l 7)) (f (l 2) (f (l 12) (f (l 14) (l 5))))) (l 9)))] (by decide +kernel)
def cert053 := ((part1060 ++ part1064) ++ (part1068 ++ (part1072 ++ part1076)))
theorem ok_cert053 : Found cert053 := (Six.append (Six.append ok_part1060 ok_part1064) (Six.append ok_part1068 (Six.append ok_part1072 ok_part1076)))
end Six
