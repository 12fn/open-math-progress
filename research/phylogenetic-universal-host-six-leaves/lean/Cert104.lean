import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part2080 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part2080 : Found part2080 :=
  batch [
(f (f (l 6) (l 15)) (f (f (f (f (f (l 0) (f (l 10) (l 5))) (l 12)) (f (l 7) (l 17))) (f (f (f (l 4) (f (l 9) (l 14))) (f (f (f (l 13) (l 1)) (f (l 11) (l 8))) (l 16))) (l 2))) (l 3))),
(f (f (l 7) (l 11)) (f (f (f (f (f (f (l 16) (l 6)) (l 2)) (f (f (l 9) (f (l 14) (l 0))) (l 10))) (l 15)) (f (f (f (l 4) (f (l 13) (f (l 5) (l 12)))) (f (l 1) (l 8))) (l 17))) (l 3))),
(f (f (f (l 16) (l 7)) (f (l 17) (f (f (l 15) (f (l 9) (f (l 10) (l 4)))) (f (l 6) (f (l 13) (l 1)))))) (f (f (f (f (l 8) (f (l 12) (l 0))) (f (l 3) (l 14))) (f (l 11) (l 5))) (l 2))),
(f (f (l 17) (l 7)) (f (f (f (l 15) (f (f (l 6) (l 10)) (l 1))) (f (l 8) (f (f (f (f (f (l 13) (l 5)) (f (l 12) (l 3))) (f (l 16) (l 0))) (f (l 14) (l 2))) (l 9)))) (f (l 11) (l 4))))] (by decide +kernel)
def part2084 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))))]
theorem ok_part2084 : Found part2084 :=
  batch [
(f (l 1) (f (f (l 15) (f (f (f (l 9) (l 16)) (f (f (l 4) (f (f (f (l 11) (f (f (l 6) (f (l 2) (l 17))) (l 3))) (l 10)) (f (l 13) (l 8)))) (l 7))) (f (l 12) (f (l 14) (l 0))))) (l 5))),
(f (f (f (l 16) (l 4)) (f (l 13) (l 6))) (f (f (f (f (f (f (l 1) (l 10)) (f (l 9) (l 17))) (f (f (f (l 15) (l 0)) (l 5)) (l 12))) (l 3)) (l 7)) (f (f (f (l 2) (l 14)) (l 11)) (l 8)))),
(f (f (f (l 6) (f (l 14) (l 0))) (f (f (l 2) (f (l 17) (l 5))) (l 10))) (f (f (l 3) (f (f (f (f (l 11) (f (f (l 1) (l 16)) (l 7))) (f (l 8) (l 13))) (f (l 12) (l 9))) (l 4))) (l 15))),
(f (f (f (f (l 7) (l 10)) (f (l 3) (l 15))) (f (l 9) (f (l 13) (l 0)))) (f (l 2) (f (f (f (l 4) (f (l 8) (l 14))) (f (f (l 17) (l 5)) (f (l 6) (f (f (l 12) (l 1)) (l 11))))) (l 16))))] (by decide +kernel)
def part2088 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part2088 : Found part2088 :=
  batch [
(f (f (f (f (f (l 14) (f (l 3) (f (f (f (f (l 8) (l 11)) (l 10)) (f (l 2) (l 16))) (l 13)))) (f (l 17) (f (l 7) (l 1)))) (f (l 15) (f (l 9) (l 4)))) (l 5)) (f (l 6) (f (l 12) (l 0)))),
(f (f (f (l 2) (f (f (l 12) (f (l 3) (l 15))) (f (f (l 14) (l 0)) (l 8)))) (l 6)) (f (f (l 4) (f (l 17) (f (f (f (l 13) (l 5)) (f (f (l 10) (l 9)) (l 1))) (l 11)))) (f (l 7) (l 16)))),
(f (f (l 2) (f (l 5) (l 12))) (f (f (f (f (l 7) (l 10)) (l 1)) (f (l 16) (l 4))) (f (f (f (l 3) (f (f (f (l 11) (f (l 13) (l 6))) (l 15)) (l 14))) (f (l 17) (f (l 9) (l 0)))) (l 8)))),
(f (f (l 5) (l 12)) (f (f (f (f (f (f (l 6) (l 13)) (f (l 10) (f (l 2) (l 15)))) (f (f (l 3) (l 16)) (l 9))) (f (l 7) (f (l 17) (l 4)))) (f (f (f (l 11) (l 0)) (l 8)) (l 14))) (l 1)))] (by decide +kernel)
def part2092 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part2092 : Found part2092 :=
  batch [
(f (f (f (l 16) (l 3)) (f (f (l 2) (f (f (l 13) (f (l 8) (f (f (l 12) (f (f (l 10) (l 5)) (l 4))) (l 7)))) (l 14))) (f (l 6) (l 17)))) (f (l 0) (f (f (l 1) (l 11)) (f (l 15) (l 9))))),
(f (f (f (f (f (l 6) (f (l 11) (l 3))) (l 15)) (f (f (l 14) (l 2)) (l 9))) (l 17)) (f (f (f (l 13) (f (l 0) (l 8))) (f (l 16) (f (l 1) (f (l 12) (l 5))))) (f (f (l 4) (l 10)) (l 7)))),
(f (f (l 6) (l 14)) (f (f (f (f (l 2) (l 16)) (f (f (l 12) (l 0)) (l 8))) (f (l 5) (l 13))) (f (f (l 1) (f (f (f (l 17) (l 4)) (l 10)) (f (l 11) (l 9)))) (f (l 3) (f (l 15) (l 7)))))),
(f (l 10) (f (f (l 17) (f (f (f (f (l 8) (f (f (l 0) (l 13)) (f (f (f (l 6) (l 12)) (l 1)) (l 16)))) (f (l 15) (l 4))) (f (l 7) (l 2))) (f (f (l 3) (l 14)) (l 9)))) (f (l 5) (l 11))))] (by decide +kernel)
def part2096 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part2096 : Found part2096 :=
  batch [
(f (f (f (f (l 10) (f (l 5) (l 12))) (l 14)) (f (f (l 4) (l 16)) (l 8))) (f (f (l 3) (f (f (f (f (l 9) (f (l 0) (l 15))) (l 11)) (f (l 17) (f (l 1) (f (l 7) (l 13))))) (l 6))) (l 2))),
(f (f (l 3) (f (l 8) (l 12))) (f (f (f (f (l 2) (f (f (f (l 10) (l 6)) (l 4)) (f (l 14) (l 0)))) (l 13)) (l 16)) (f (l 15) (f (f (l 5) (f (f (l 9) (f (l 11) (l 1))) (l 17))) (l 7))))),
(f (f (f (l 2) (l 9)) (l 17)) (f (f (f (f (f (l 4) (f (f (l 8) (l 13)) (l 11))) (l 0)) (f (l 7) (f (l 1) (l 12)))) (l 16)) (f (f (f (l 10) (f (l 3) (l 14))) (l 6)) (f (l 5) (l 15))))),
(f (l 3) (f (l 14) (f (f (l 12) (f (f (f (f (l 4) (l 7)) (f (f (l 13) (f (f (f (l 11) (l 1)) (f (l 16) (l 8))) (l 5))) (l 15))) (f (f (l 17) (l 2)) (l 6))) (f (l 9) (l 0)))) (l 10))))] (by decide +kernel)
def cert104 := ((part2080 ++ part2084) ++ (part2088 ++ (part2092 ++ part2096)))
theorem ok_cert104 : Found cert104 := (Six.append (Six.append ok_part2080 ok_part2084) (Six.append ok_part2088 (Six.append ok_part2092 ok_part2096)))
end Six
