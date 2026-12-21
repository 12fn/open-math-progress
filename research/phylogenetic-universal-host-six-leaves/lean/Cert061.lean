import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1220 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1220 : Found part1220 :=
  batch [
(f (l 1) (f (f (f (f (l 17) (l 10)) (f (f (l 12) (f (f (l 13) (f (l 15) (l 0))) (f (l 7) (f (f (f (f (l 9) (l 16)) (f (f (l 11) (l 4)) (l 2))) (l 6)) (l 14))))) (l 8))) (l 3)) (l 5))),
(f (l 1) (f (f (f (l 7) (f (f (f (f (l 17) (f (f (l 8) (f (l 3) (l 2))) (l 5))) (f (f (f (l 6) (f (l 12) (l 0))) (f (l 14) (f (l 4) (l 10)))) (l 9))) (l 15)) (l 16))) (l 11)) (l 13))),
(f (f (f (l 14) (f (f (l 2) (l 12)) (l 0))) (l 17)) (f (f (f (l 7) (f (f (f (l 1) (l 5)) (l 3)) (l 8))) (f (l 15) (f (f (l 9) (f (l 11) (f (l 13) (l 10)))) (f (l 4) (l 16))))) (l 6))),
(f (f (f (l 5) (f (f (f (l 14) (l 1)) (l 10)) (l 9))) (l 15)) (f (f (l 7) (f (f (f (l 3) (f (l 6) (f (f (l 0) (l 2)) (l 13)))) (l 17)) (f (l 8) (l 11)))) (f (f (l 12) (l 4)) (l 16))))] (by decide +kernel)
def part1224 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1224 : Found part1224 :=
  batch [
(f (f (l 2) (l 14)) (f (f (l 11) (f (l 8) (f (f (f (l 3) (l 15)) (f (f (f (l 4) (f (l 6) (l 12))) (f (f (f (l 13) (l 1)) (l 10)) (f (l 9) (l 17)))) (l 7))) (f (l 5) (l 16))))) (l 0))),
(f (f (f (l 8) (f (f (l 16) (f (l 2) (f (l 3) (l 0)))) (f (l 14) (l 6)))) (f (f (f (f (f (l 10) (l 4)) (l 9)) (l 15)) (l 5)) (l 13))) (f (f (l 7) (f (l 11) (f (l 1) (l 12)))) (l 17))),
(f (f (l 5) (f (f (l 10) (f (l 4) (l 12))) (l 6))) (f (f (f (f (l 13) (f (l 16) (f (f (l 2) (f (l 7) (l 0))) (l 3)))) (f (l 9) (l 15))) (f (l 11) (f (l 14) (l 1)))) (f (l 17) (l 8)))),
(f (f (f (f (l 7) (l 12)) (l 3)) (f (l 5) (l 17))) (f (l 9) (f (f (l 15) (f (f (l 10) (l 0)) (f (f (f (l 6) (f (f (l 14) (f (l 1) (l 2))) (l 11))) (l 4)) (f (l 16) (l 8))))) (l 13))))] (by decide +kernel)
def part1228 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1228 : Found part1228 :=
  batch [
(f (f (f (f (l 13) (f (f (l 14) (l 7)) (f (l 1) (f (l 3) (l 11))))) (l 17)) (l 8)) (f (f (f (l 16) (l 4)) (f (l 10) (l 9))) (f (f (l 12) (f (f (l 2) (f (l 5) (l 0))) (l 15))) (l 6)))),
(f (f (f (f (l 12) (l 8)) (f (f (f (l 2) (f (l 3) (l 10))) (l 9)) (f (l 6) (l 16)))) (l 14)) (f (f (f (f (f (l 4) (f (l 11) (l 5))) (l 7)) (l 15)) (f (l 13) (l 0))) (f (l 1) (l 17)))),
(f (l 17) (f (f (f (f (l 14) (f (f (l 4) (l 10)) (l 1))) (l 9)) (f (f (l 15) (f (f (l 2) (l 16)) (f (f (f (f (l 0) (f (l 11) (l 8))) (f (l 12) (l 3))) (l 6)) (l 13)))) (l 7))) (l 5))),
(f (f (f (f (f (f (f (l 11) (f (l 5) (l 13))) (l 8)) (f (l 15) (l 7))) (l 14)) (f (f (f (l 4) (l 1)) (l 12)) (l 17))) (l 9)) (f (f (f (l 16) (l 6)) (f (f (l 2) (l 0)) (l 10))) (l 3)))] (by decide +kernel)
def part1232 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part1232 : Found part1232 :=
  batch [
(f (l 1) (f (l 11) (f (f (f (l 9) (l 13)) (f (l 6) (f (f (f (f (l 12) (l 4)) (l 2)) (l 5)) (f (l 15) (f (f (f (l 0) (f (l 14) (l 3))) (f (l 7) (l 10))) (f (l 8) (l 16))))))) (l 17)))),
(f (f (f (f (l 7) (f (l 12) (l 16))) (f (l 3) (f (l 15) (f (f (l 9) (l 0)) (l 2))))) (l 6)) (f (f (l 17) (f (l 8) (f (f (l 1) (l 11)) (l 13)))) (f (l 14) (f (l 4) (f (l 10) (l 5)))))),
(f (f (l 5) (l 15)) (f (f (f (l 16) (f (f (f (f (f (f (l 14) (l 1)) (l 6)) (f (l 3) (l 11))) (f (l 9) (l 10))) (f (l 13) (f (l 17) (l 4)))) (l 8))) (l 12)) (f (f (l 7) (l 0)) (l 2)))),
(f (l 14) (f (f (l 1) (f (f (f (l 10) (l 5)) (f (l 17) (f (f (f (f (f (l 16) (f (l 4) (l 11))) (f (f (l 13) (l 6)) (f (f (l 3) (l 0)) (l 15)))) (l 12)) (l 9)) (l 8)))) (l 7))) (l 2)))] (by decide +kernel)
def part1236 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part1236 : Found part1236 :=
  batch [
(f (l 17) (f (f (l 0) (f (f (l 10) (l 9)) (f (f (f (f (f (l 3) (l 11)) (f (l 8) (f (f (l 2) (l 16)) (l 1)))) (f (f (l 14) (l 12)) (l 6))) (f (l 7) (f (l 13) (l 15)))) (l 5)))) (l 4))),
(f (l 8) (f (f (l 16) (f (f (l 13) (f (f (f (l 4) (l 12)) (l 7)) (l 5))) (f (f (f (f (f (l 3) (f (l 6) (f (l 10) (l 2)))) (l 9)) (l 17)) (l 14)) (f (l 1) (l 15))))) (f (l 0) (l 11)))),
(f (f (f (l 0) (l 16)) (l 11)) (f (f (f (f (l 13) (l 2)) (f (l 6) (l 10))) (f (l 3) (l 17))) (f (f (f (f (f (l 5) (f (l 14) (l 12))) (f (f (l 15) (l 4)) (l 1))) (l 8)) (l 7)) (l 9)))),
(f (l 6) (f (f (f (l 15) (f (f (l 5) (f (l 17) (f (l 1) (f (l 3) (l 10))))) (l 12))) (f (f (l 8) (f (f (l 7) (f (f (f (l 14) (l 4)) (l 2)) (l 13))) (l 16))) (l 9))) (f (l 0) (l 11))))] (by decide +kernel)
def cert061 := ((part1220 ++ part1224) ++ (part1228 ++ (part1232 ++ part1236)))
theorem ok_cert061 : Found cert061 := (Six.append (Six.append ok_part1220 ok_part1224) (Six.append ok_part1228 (Six.append ok_part1232 ok_part1236)))
end Six
