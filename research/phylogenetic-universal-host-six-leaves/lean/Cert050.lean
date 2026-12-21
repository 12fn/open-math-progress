import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1000 := [
(f (f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (l 4))) (f (f (l 5) (l 6)) (f (l 7) (l 8))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (l 4))) (f (f (l 5) (l 6)) (f (l 7) (l 8))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (l 4))) (f (f (l 5) (l 6)) (f (l 7) (l 8))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1000 : Found part1000 :=
  batch [
(f (l 7) (f (f (f (f (f (f (f (f (f (l 15) (f (l 10) (l 4))) (f (f (l 17) (f (f (l 0) (f (l 14) (l 3))) (l 12))) (l 6))) (l 9)) (l 8)) (l 5)) (f (l 2) (l 16))) (l 13)) (l 1)) (l 11))),
(f (f (f (f (l 12) (l 6)) (l 1)) (f (l 4) (l 15))) (f (f (f (l 2) (l 10)) (l 16)) (f (f (f (f (f (l 3) (l 13)) (f (f (l 0) (f (l 5) (l 9))) (l 17))) (l 8)) (f (l 7) (l 14))) (l 11)))),
(f (f (f (l 9) (l 5)) (f (f (f (l 7) (f (f (l 0) (f (l 14) (l 6))) (f (l 11) (l 3)))) (l 16)) (l 15))) (f (f (l 8) (f (l 13) (f (f (l 12) (l 2)) (l 1)))) (f (f (l 17) (l 4)) (l 10)))),
(f (f (f (f (f (l 6) (l 13)) (f (l 11) (f (l 0) (l 15)))) (f (l 16) (f (f (l 7) (f (l 10) (l 2))) (l 3)))) (f (l 17) (l 8))) (f (f (f (l 5) (l 14)) (l 9)) (f (f (l 12) (l 4)) (l 1))))] (by decide +kernel)
def part1004 := [
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part1004 : Found part1004 :=
  batch [
(f (f (f (l 3) (f (l 5) (f (f (l 13) (l 0)) (l 11)))) (l 15)) (f (f (f (l 7) (f (l 9) (l 1))) (l 17)) (f (f (f (l 8) (f (f (f (f (l 12) (l 4)) (l 10)) (l 2)) (l 16))) (l 14)) (l 6)))),
(f (f (f (l 11) (l 3)) (l 0)) (f (l 8) (f (f (l 14) (l 4)) (f (f (f (l 15) (f (f (f (f (l 9) (f (l 5) (l 13))) (f (l 12) (l 2))) (f (l 17) (l 7))) (f (l 10) (l 1)))) (l 6)) (l 16))))),
(f (l 2) (f (f (l 8) (f (l 16) (f (f (f (f (f (f (l 17) (l 0)) (f (l 11) (l 6))) (f (f (f (l 12) (l 3)) (l 1)) (l 9))) (l 15)) (f (l 10) (l 7))) (f (l 5) (l 14))))) (f (l 4) (l 13)))),
(f (l 10) (f (f (f (f (f (f (f (f (l 3) (f (f (l 9) (l 7)) (l 2))) (l 16)) (l 13)) (l 15)) (l 14)) (f (f (f (f (l 11) (l 4)) (l 0)) (f (l 6) (l 17))) (l 5))) (l 8)) (f (l 1) (l 12))))] (by decide +kernel)
def part1008 := [
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))]
theorem ok_part1008 : Found part1008 :=
  batch [
(f (f (f (l 10) (f (l 3) (l 15))) (l 2)) (f (f (f (l 17) (l 8)) (f (l 12) (f (l 9) (l 1)))) (f (f (f (f (l 14) (f (f (l 4) (f (l 5) (f (l 0) (l 11)))) (l 16))) (l 13)) (l 7)) (l 6)))),
(f (l 3) (f (f (l 17) (f (l 1) (f (f (f (l 7) (f (f (l 12) (f (l 4) (l 13))) (f (l 5) (f (f (l 9) (l 2)) (l 15))))) (f (l 6) (l 16))) (f (f (l 14) (l 8)) (f (l 11) (l 0)))))) (l 10))),
(f (f (f (f (f (f (l 12) (f (l 0) (l 16))) (l 5)) (f (f (l 15) (l 8)) (l 10))) (l 6)) (f (l 17) (l 7))) (f (f (f (l 14) (f (l 4) (f (l 9) (l 1)))) (f (f (l 13) (l 3)) (l 2))) (l 11))),
(f (f (f (l 1) (l 11)) (l 14)) (f (f (f (f (l 10) (f (l 2) (l 15))) (f (l 8) (f (f (f (l 13) (f (l 0) (f (l 9) (l 3)))) (f (l 12) (f (l 7) (l 17)))) (l 6)))) (f (l 16) (l 4))) (l 5)))] (by decide +kernel)
def part1012 := [
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part1012 : Found part1012 :=
  batch [
(f (f (f (f (l 0) (l 13)) (f (l 9) (l 3))) (f (l 12) (l 7))) (f (f (l 11) (f (l 2) (l 17))) (f (f (f (l 8) (l 16)) (f (f (f (f (l 5) (l 10)) (f (l 1) (l 15))) (l 14)) (l 4))) (l 6)))),
(f (l 2) (f (l 12) (f (f (f (f (f (l 7) (l 17)) (f (f (l 3) (l 9)) (l 0))) (f (l 11) (l 5))) (f (f (f (l 4) (f (f (l 10) (f (l 1) (l 13))) (l 6))) (l 14)) (f (l 8) (l 16)))) (l 15)))),
(f (f (f (f (l 1) (l 11)) (f (l 13) (l 4))) (f (l 8) (l 17))) (f (f (l 9) (f (l 2) (l 16))) (f (f (f (f (l 15) (f (f (l 12) (l 0)) (l 5))) (f (l 10) (f (l 14) (l 3)))) (l 7)) (l 6)))),
(f (l 12) (f (f (f (f (l 16) (l 6)) (f (f (f (l 5) (f (l 9) (f (l 13) (l 0)))) (f (l 4) (f (f (l 8) (l 11)) (f (l 15) (l 2))))) (l 17))) (l 7)) (f (l 14) (f (f (l 10) (l 3)) (l 1)))))] (by decide +kernel)
def part1016 := [
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (f (l 1) (l 2))) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))]
theorem ok_part1016 : Found part1016 :=
  batch [
(f (f (f (l 1) (f (l 10) (l 3))) (l 13)) (f (f (f (f (f (l 8) (f (f (l 2) (l 14)) (l 9))) (l 15)) (f (f (l 16) (f (f (l 4) (l 11)) (l 0))) (f (l 5) (l 12)))) (l 7)) (f (l 17) (l 6)))),
(f (l 7) (f (f (f (f (l 15) (f (l 6) (f (l 11) (l 1)))) (l 3)) (l 13)) (f (f (f (f (l 10) (f (l 0) (l 12))) (l 8)) (f (f (f (l 14) (l 5)) (f (l 9) (l 2))) (f (l 16) (l 4)))) (l 17)))),
(f (f (f (l 14) (f (l 0) (f (l 4) (l 11)))) (f (l 5) (l 12))) (f (f (l 16) (f (l 8) (f (l 1) (l 9)))) (f (f (f (l 13) (l 7)) (f (f (l 2) (f (l 10) (l 6))) (f (l 3) (l 17)))) (l 15)))),
(f (f (l 5) (f (l 15) (f (l 2) (l 11)))) (f (f (f (l 4) (f (l 10) (f (l 12) (l 0)))) (f (f (f (l 17) (l 7)) (f (l 14) (f (f (l 3) (l 9)) (l 1)))) (f (l 16) (l 6)))) (f (l 8) (l 13))))] (by decide +kernel)
def cert050 := ((part1000 ++ part1004) ++ (part1008 ++ (part1012 ++ part1016)))
theorem ok_cert050 : Found cert050 := (Six.append (Six.append ok_part1000 ok_part1004) (Six.append ok_part1008 (Six.append ok_part1012 ok_part1016)))
end Six
