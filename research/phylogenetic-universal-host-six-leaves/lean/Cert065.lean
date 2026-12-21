import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1300 := [
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1300 : Found part1300 :=
  batch [
(f (f (f (l 17) (f (f (f (l 9) (f (l 16) (l 13))) (f (f (f (l 5) (f (f (f (l 3) (l 12)) (l 0)) (l 8))) (f (l 7) (f (l 10) (l 14)))) (l 11))) (f (l 6) (l 15)))) (l 2)) (f (l 1) (l 4))),
(f (f (l 9) (l 11)) (f (f (f (f (l 10) (l 16)) (l 7)) (f (f (f (f (f (l 13) (l 2)) (l 1)) (l 15)) (l 8)) (l 4))) (f (f (l 17) (l 5)) (f (f (l 0) (f (l 14) (l 3))) (f (l 12) (l 6)))))),
(f (l 12) (f (l 2) (f (l 1) (f (f (f (f (l 7) (f (l 11) (f (l 14) (l 0)))) (f (l 16) (f (f (l 9) (f (l 17) (f (l 4) (f (l 3) (f (l 5) (l 10)))))) (l 13)))) (f (l 15) (l 6))) (l 8))))),
(f (f (l 16) (l 6)) (f (f (f (f (f (l 5) (f (l 2) (f (l 11) (l 4)))) (l 15)) (f (l 12) (l 8))) (f (f (l 9) (f (l 17) (l 1))) (l 13))) (f (l 14) (f (l 7) (f (f (l 3) (l 10)) (l 0))))))] (by decide +kernel)
def part1304 := [
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part1304 : Found part1304 :=
  batch [
(f (l 1) (f (f (l 6) (l 10)) (f (f (f (l 14) (f (l 9) (f (f (l 5) (f (l 17) (f (f (f (l 4) (f (l 8) (l 11))) (l 15)) (l 13)))) (l 7)))) (f (l 12) (f (f (l 0) (l 2)) (l 16)))) (l 3)))),
(f (f (f (l 10) (l 4)) (l 0)) (f (f (l 15) (f (f (l 2) (f (f (f (f (f (f (l 16) (l 7)) (f (l 11) (f (l 13) (l 1)))) (f (l 12) (l 6))) (l 14)) (l 5)) (l 3))) (l 9))) (f (l 17) (l 8)))),
(f (f (l 6) (f (f (l 14) (f (f (f (f (l 7) (f (l 0) (f (l 13) (l 3)))) (f (l 12) (f (l 16) (l 5)))) (f (f (l 11) (l 8)) (f (l 1) (l 17)))) (l 9))) (l 4))) (f (l 10) (f (l 2) (l 15)))),
(f (f (f (l 11) (f (f (l 17) (l 7)) (f (l 13) (f (l 8) (f (f (l 4) (f (l 3) (f (l 5) (l 0)))) (l 15)))))) (f (l 9) (f (l 1) (f (l 10) (l 2))))) (f (f (l 14) (l 12)) (f (l 6) (l 16))))] (by decide +kernel)
def part1308 := [
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part1308 : Found part1308 :=
  batch [
(f (f (l 1) (f (l 12) (l 2))) (f (f (f (l 16) (f (f (f (f (f (f (f (f (l 5) (l 11)) (f (l 0) (f (l 4) (l 14)))) (l 10)) (l 9)) (l 6)) (l 3)) (l 17)) (l 7))) (l 13)) (f (l 15) (l 8)))),
(f (f (f (f (l 8) (l 14)) (f (l 0) (f (l 3) (l 10)))) (l 17)) (f (f (f (l 5) (f (l 11) (f (f (f (l 9) (l 15)) (f (f (l 4) (l 1)) (l 2))) (l 12)))) (l 6)) (f (f (l 16) (l 13)) (l 7)))),
(f (f (f (l 15) (l 7)) (f (l 2) (f (f (l 13) (f (f (l 10) (l 5)) (f (f (l 6) (f (l 0) (l 17))) (l 8)))) (l 11)))) (f (f (l 14) (l 9)) (f (f (l 16) (f (f (l 1) (l 4)) (l 3))) (l 12)))),
(f (l 6) (f (f (f (f (l 14) (f (l 3) (l 11))) (f (l 10) (f (l 8) (f (f (f (l 0) (f (l 13) (l 2))) (f (l 7) (l 16))) (l 5))))) (f (f (l 15) (f (f (l 12) (l 4)) (l 1))) (l 9))) (l 17)))] (by decide +kernel)
def part1312 := [
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1312 : Found part1312 :=
  batch [
(f (f (f (f (f (f (l 1) (f (l 11) (l 2))) (l 7)) (l 17)) (f (l 8) (f (f (f (l 12) (l 5)) (f (l 15) (l 6))) (l 14)))) (l 16)) (f (f (l 10) (f (f (l 3) (l 13)) (f (l 0) (l 9)))) (l 4))),
(f (l 8) (f (f (f (l 16) (f (f (f (f (l 15) (f (l 14) (f (f (f (l 17) (f (l 2) (f (l 1) (l 5)))) (l 12)) (l 7)))) (f (l 3) (f (l 11) (l 4)))) (l 9)) (f (l 13) (l 6)))) (l 0)) (l 10))),
(f (f (f (l 11) (l 3)) (l 1)) (f (f (f (l 17) (l 6)) (f (f (f (f (f (l 5) (l 2)) (l 12)) (l 9)) (f (f (l 16) (l 8)) (f (l 13) (f (l 4) (f (l 10) (l 0)))))) (l 15))) (f (l 14) (l 7)))),
(f (l 2) (f (f (l 17) (f (f (f (f (l 8) (f (f (f (l 7) (f (f (f (l 11) (l 4)) (l 14)) (l 13))) (f (l 16) (f (f (l 3) (l 10)) (l 1)))) (l 15))) (l 12)) (l 9)) (l 5))) (f (l 0) (l 6))))] (by decide +kernel)
def part1316 := [
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part1316 : Found part1316 :=
  batch [
(f (l 10) (f (f (f (l 15) (l 6)) (f (f (f (f (f (l 14) (l 2)) (f (f (l 5) (f (f (l 16) (f (l 1) (f (l 11) (l 3)))) (f (l 9) (l 12)))) (l 7))) (l 17)) (l 8)) (l 4))) (f (l 13) (l 0)))),
(f (f (f (l 12) (f (l 0) (l 16))) (l 9)) (f (f (f (f (f (l 17) (f (f (l 11) (f (f (l 13) (l 8)) (f (f (l 5) (l 1)) (l 2)))) (l 6))) (f (l 10) (l 3))) (l 15)) (f (l 14) (l 7))) (l 4))),
(f (f (l 10) (l 5)) (f (f (f (f (f (l 13) (l 8)) (f (f (f (l 4) (l 16)) (f (f (l 17) (l 6)) (f (f (l 15) (l 2)) (l 1)))) (l 3))) (f (l 11) (l 9))) (l 12)) (f (f (l 14) (l 7)) (l 0)))),
(f (f (f (f (l 4) (f (f (f (l 0) (f (l 14) (l 3))) (l 9)) (l 12))) (f (f (f (l 10) (l 5)) (f (f (l 16) (l 2)) (l 1))) (l 8))) (f (l 13) (f (l 6) (l 15)))) (f (l 11) (f (l 7) (l 17))))] (by decide +kernel)
def cert065 := ((part1300 ++ part1304) ++ (part1308 ++ (part1312 ++ part1316)))
theorem ok_cert065 : Found cert065 := (Six.append (Six.append ok_part1300 ok_part1304) (Six.append ok_part1308 (Six.append ok_part1312 ok_part1316)))
end Six
