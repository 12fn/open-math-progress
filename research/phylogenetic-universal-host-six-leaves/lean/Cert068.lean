import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1360 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part1360 : Found part1360 :=
  batch [
(f (f (l 5) (f (f (f (l 14) (f (l 6) (f (f (f (f (l 4) (l 11)) (l 1)) (l 8)) (l 15)))) (f (l 16) (l 9))) (f (f (l 17) (f (l 0) (l 3))) (l 13)))) (f (f (l 2) (l 10)) (f (l 12) (l 7)))),
(f (f (f (l 15) (f (f (l 5) (l 0)) (l 4))) (f (l 6) (l 12))) (f (f (f (f (f (f (l 2) (f (l 10) (l 3))) (l 14)) (l 9)) (f (f (l 1) (l 13)) (l 11))) (f (l 7) (l 17))) (f (l 8) (l 16)))),
(f (f (f (f (l 3) (f (f (f (f (l 14) (l 7)) (f (l 17) (l 1))) (f (l 8) (f (f (l 6) (f (l 2) (l 13))) (f (l 11) (f (l 15) (l 4)))))) (f (l 16) (l 9)))) (l 5)) (l 10)) (f (l 0) (l 12))),
(f (f (l 6) (f (l 10) (f (l 2) (l 12)))) (f (f (f (l 5) (l 14)) (f (l 9) (f (f (f (l 7) (f (f (f (l 11) (l 3)) (l 0)) (l 13))) (f (l 8) (l 17))) (f (f (l 4) (l 16)) (l 1))))) (l 15)))] (by decide +kernel)
def part1364 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part1364 : Found part1364 :=
  batch [
(f (f (f (f (f (f (f (l 9) (f (l 11) (f (l 10) (l 13)))) (l 5)) (f (l 2) (l 15))) (l 17)) (f (f (f (l 3) (f (l 0) (l 4))) (f (l 7) (l 16))) (f (l 12) (l 6)))) (l 8)) (f (l 1) (l 14))),
(f (f (f (l 2) (f (l 10) (l 3))) (f (l 15) (l 9))) (f (f (f (f (f (l 12) (f (l 14) (l 0))) (f (l 8) (l 16))) (f (f (f (l 11) (l 5)) (l 17)) (f (l 1) (l 4)))) (f (l 13) (l 7))) (l 6))),
(f (f (l 2) (f (l 15) (l 4))) (f (f (f (f (f (f (f (l 6) (l 0)) (l 14)) (f (l 13) (l 3))) (l 8)) (f (l 7) (l 17))) (f (f (l 10) (f (l 16) (l 1))) (f (l 9) (l 11)))) (f (l 12) (l 5)))),
(f (l 17) (f (f (f (f (l 2) (l 15)) (f (l 10) (l 4))) (f (l 16) (l 3))) (f (f (f (l 7) (f (f (f (l 8) (f (f (l 13) (l 5)) (l 1))) (l 14)) (f (l 11) (l 6)))) (f (l 9) (l 12))) (l 0))))] (by decide +kernel)
def part1368 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1368 : Found part1368 :=
  batch [
(f (l 11) (f (l 3) (f (l 8) (f (l 15) (f (f (f (l 12) (l 6)) (l 2)) (f (f (l 16) (f (l 17) (f (l 0) (f (f (f (f (l 10) (f (l 13) (l 5))) (l 4)) (l 14)) (f (l 1) (l 9)))))) (l 7))))))),
(f (f (l 15) (f (l 13) (f (l 7) (f (f (l 2) (f (l 12) (l 5))) (l 16))))) (f (f (l 9) (f (f (l 1) (f (l 14) (l 4))) (f (l 6) (l 11)))) (f (l 8) (f (l 17) (f (f (l 3) (l 10)) (l 0)))))),
(f (l 7) (f (f (f (f (l 17) (f (f (f (l 6) (f (f (l 1) (l 11)) (l 14))) (f (l 5) (l 12))) (l 8))) (f (f (l 9) (f (l 16) (f (l 0) (l 10)))) (l 13))) (f (f (l 4) (l 2)) (l 3))) (l 15))),
(f (f (f (f (f (f (f (f (f (l 1) (f (l 3) (l 10))) (f (l 5) (l 17))) (f (l 14) (l 4))) (l 9)) (l 15)) (f (l 16) (l 7))) (l 11)) (l 12)) (f (f (l 0) (f (l 8) (l 13))) (f (l 6) (l 2))))] (by decide +kernel)
def part1372 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part1372 : Found part1372 :=
  batch [
(f (l 2) (f (f (l 15) (f (f (f (l 8) (f (f (l 13) (f (f (l 16) (l 5)) (l 1))) (l 3))) (l 7)) (f (f (f (f (l 12) (l 6)) (l 0)) (f (f (l 10) (l 4)) (l 17))) (l 14)))) (f (l 9) (l 11)))),
(f (f (l 17) (l 4)) (f (f (f (l 11) (f (l 13) (l 2))) (l 7)) (f (l 8) (f (f (f (f (l 12) (l 6)) (f (f (l 9) (l 14)) (f (f (l 3) (f (l 10) (l 5))) (l 15)))) (l 1)) (f (l 16) (l 0)))))),
(f (l 14) (f (l 2) (f (f (f (f (l 7) (f (f (l 4) (l 13)) (l 12))) (l 5)) (f (l 9) (l 17))) (f (f (f (l 8) (l 10)) (f (f (l 15) (l 3)) (l 1))) (f (f (l 0) (l 11)) (f (l 16) (l 6))))))),
(f (f (f (f (l 3) (f (l 5) (f (l 12) (l 0)))) (f (l 16) (l 9))) (l 10)) (f (f (f (f (f (f (f (l 14) (l 6)) (f (l 2) (l 11))) (l 4)) (l 13)) (f (l 8) (l 17))) (l 7)) (f (l 15) (l 1))))] (by decide +kernel)
def part1376 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part1376 : Found part1376 :=
  batch [
(f (f (l 15) (l 3)) (f (f (f (f (l 8) (f (f (f (f (l 12) (l 4)) (f (l 14) (f (l 9) (l 1)))) (l 16)) (l 7))) (f (f (l 10) (f (l 0) (f (l 5) (l 13)))) (l 17))) (f (l 11) (l 6))) (l 2))),
(f (l 13) (f (f (f (f (l 8) (f (f (l 7) (f (f (f (l 4) (l 11)) (l 0)) (l 17))) (l 5))) (f (f (f (f (l 3) (l 10)) (l 1)) (l 16)) (f (l 12) (f (l 6) (l 14))))) (f (l 9) (l 15))) (l 2))),
(f (f (f (f (f (f (f (l 12) (f (l 16) (l 1))) (l 4)) (f (f (f (l 10) (l 9)) (l 2)) (l 15))) (f (l 11) (l 7))) (l 17)) (l 6)) (f (f (f (l 14) (f (l 3) (f (l 0) (l 5)))) (l 13)) (l 8))),
(f (f (f (l 15) (l 8)) (f (l 11) (l 0))) (f (f (f (f (l 12) (f (f (f (l 5) (f (l 6) (f (l 13) (l 3)))) (l 14)) (f (l 10) (l 9)))) (l 7)) (f (l 1) (l 17))) (f (l 2) (f (l 4) (l 16)))))] (by decide +kernel)
def cert068 := ((part1360 ++ part1364) ++ (part1368 ++ (part1372 ++ part1376)))
theorem ok_cert068 : Found cert068 := (Six.append (Six.append ok_part1360 ok_part1364) (Six.append ok_part1368 (Six.append ok_part1372 ok_part1376)))
end Six
