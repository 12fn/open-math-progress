import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1280 := [
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part1280 : Found part1280 :=
  batch [
(f (f (f (l 1) (f (l 4) (l 10))) (l 8)) (f (f (f (l 13) (l 7)) (f (f (f (l 3) (f (l 9) (l 11))) (f (l 16) (f (f (f (l 6) (f (f (l 12) (l 2)) (l 0))) (l 14)) (l 5)))) (l 17))) (l 15))),
(f (l 3) (f (f (f (l 14) (f (l 5) (f (l 6) (f (l 10) (f (l 1) (l 12)))))) (l 2)) (f (f (l 15) (f (l 9) (f (f (f (l 4) (f (l 13) (l 0))) (f (l 8) (l 11))) (f (l 7) (l 16))))) (l 17)))),
(f (l 0) (f (f (f (l 16) (f (f (f (l 17) (f (l 14) (f (l 2) (f (l 7) (l 1))))) (f (l 15) (l 4))) (f (f (f (l 3) (f (l 11) (l 6))) (f (l 12) (l 5))) (l 8)))) (f (l 10) (l 9))) (l 13))),
(f (f (l 10) (f (l 6) (l 13))) (f (f (f (l 14) (l 7)) (f (f (f (l 12) (f (l 17) (f (l 5) (l 3)))) (f (f (f (l 11) (l 4)) (l 1)) (l 15))) (l 9))) (f (f (l 2) (f (l 0) (l 8))) (l 16))))] (by decide +kernel)
def part1284 := [
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1284 : Found part1284 :=
  batch [
(f (f (l 10) (f (l 2) (l 15))) (f (l 9) (f (f (l 14) (f (f (l 13) (f (f (f (l 12) (l 6)) (f (l 0) (l 4))) (l 17))) (l 5))) (f (f (f (f (l 1) (f (l 11) (l 8))) (l 3)) (l 16)) (l 7))))),
(f (f (f (f (l 10) (l 4)) (l 1)) (f (l 16) (l 8))) (f (f (f (f (l 0) (f (l 11) (l 2))) (f (l 14) (l 6))) (l 13)) (f (f (l 9) (f (f (f (l 17) (f (l 15) (l 12))) (l 5)) (l 3))) (l 7)))),
(f (f (f (f (l 9) (l 13)) (f (f (f (l 11) (l 2)) (l 0)) (l 15))) (f (f (l 4) (l 16)) (f (l 3) (l 10)))) (f (f (f (l 8) (l 14)) (f (f (l 1) (f (l 17) (l 6))) (f (l 5) (l 12)))) (l 7))),
(f (l 16) (f (f (l 10) (f (f (l 5) (f (l 8) (f (l 12) (f (f (l 13) (l 3)) (l 1))))) (l 7))) (f (f (l 9) (f (f (f (f (f (l 11) (l 2)) (l 0)) (f (l 6) (l 17))) (l 14)) (l 4))) (l 15))))] (by decide +kernel)
def part1288 := [
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part1288 : Found part1288 :=
  batch [
(f (f (l 9) (l 14)) (f (f (f (f (f (l 15) (f (l 2) (l 13))) (f (f (f (f (f (l 0) (f (l 12) (l 4))) (l 16)) (l 6)) (l 11)) (l 8))) (l 7)) (f (l 5) (l 17))) (f (l 1) (f (l 10) (l 3))))),
(f (l 16) (f (f (f (f (l 15) (f (l 5) (f (l 1) (f (l 2) (l 11))))) (f (l 12) (l 4))) (f (f (f (l 14) (f (l 10) (l 6))) (f (f (l 0) (f (l 3) (l 17))) (f (l 13) (l 7)))) (l 9))) (l 8))),
(f (l 10) (f (f (f (f (l 16) (l 13)) (f (l 15) (f (l 8) (f (f (f (l 11) (l 4)) (l 0)) (l 3))))) (l 17)) (f (f (f (f (l 12) (l 5)) (f (f (l 1) (f (l 2) (l 14))) (l 6))) (l 9)) (l 7)))),
(f (l 11) (f (f (f (f (l 9) (f (f (f (l 15) (l 4)) (f (f (f (l 1) (l 3)) (f (l 17) (l 8))) (l 13))) (f (l 14) (l 7)))) (f (f (l 10) (l 5)) (l 2))) (f (l 6) (l 12))) (f (l 0) (l 16))))] (by decide +kernel)
def part1292 := [
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1292 : Found part1292 :=
  batch [
(f (f (f (f (l 8) (f (f (l 15) (l 5)) (f (f (l 7) (f (l 12) (f (l 14) (f (l 0) (l 3))))) (l 16)))) (f (f (l 4) (l 11)) (l 2))) (l 6)) (f (l 9) (f (f (l 10) (f (l 17) (l 1))) (l 13)))),
(f (f (f (l 6) (f (f (f (f (f (f (l 7) (f (l 10) (f (l 12) (l 1)))) (f (l 15) (l 5))) (f (l 14) (l 2))) (f (l 17) (l 8))) (l 16)) (l 3))) (f (l 11) (l 9))) (f (f (l 13) (l 4)) (l 0))),
(f (f (f (f (f (l 13) (l 2)) (l 8)) (f (f (f (l 3) (f (l 9) (l 16))) (f (f (l 6) (f (f (l 12) (l 0)) (l 11))) (f (l 14) (l 5)))) (f (l 7) (l 17)))) (l 15)) (f (l 1) (f (l 4) (l 10)))),
(f (f (f (l 11) (f (l 12) (l 0))) (f (l 16) (l 6))) (f (f (f (l 3) (l 5)) (l 14)) (f (f (l 9) (f (f (f (f (l 17) (f (l 2) (f (l 4) (l 10)))) (l 13)) (l 8)) (l 7))) (f (l 15) (l 1)))))] (by decide +kernel)
def part1296 := [
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1296 : Found part1296 :=
  batch [
(f (l 9) (f (f (l 2) (f (f (l 5) (f (f (f (f (f (l 16) (l 4)) (f (f (f (l 12) (l 3)) (l 6)) (l 14))) (l 8)) (f (l 17) (l 1))) (f (f (l 11) (f (l 13) (l 0))) (l 7)))) (l 15))) (l 10))),
(f (f (l 8) (f (f (l 10) (l 7)) (l 5))) (f (f (l 6) (f (f (f (f (f (l 1) (l 14)) (f (l 9) (l 11))) (f (l 13) (l 4))) (l 17)) (f (l 3) (l 16)))) (f (f (f (l 2) (l 12)) (l 0)) (l 15)))),
(f (l 13) (f (f (f (l 12) (f (f (l 7) (f (l 16) (f (l 11) (l 1)))) (f (f (l 6) (f (f (l 9) (l 17)) (f (f (f (l 10) (l 4)) (l 3)) (l 14)))) (f (l 0) (l 15))))) (f (l 2) (l 8))) (l 5))),
(f (l 14) (f (f (f (f (f (l 0) (f (l 2) (l 11))) (l 9)) (l 5)) (f (f (f (l 7) (f (f (l 15) (l 3)) (l 1))) (f (f (l 4) (l 12)) (l 16))) (f (l 8) (f (l 17) (l 13))))) (f (l 6) (l 10))))] (by decide +kernel)
def cert064 := ((part1280 ++ part1284) ++ (part1288 ++ (part1292 ++ part1296)))
theorem ok_cert064 : Found cert064 := (Six.append (Six.append ok_part1280 ok_part1284) (Six.append ok_part1288 (Six.append ok_part1292 ok_part1296)))
end Six
