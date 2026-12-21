import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part2060 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part2060 : Found part2060 :=
  batch [
(f (f (f (f (l 2) (f (l 5) (l 10))) (f (f (l 13) (l 0)) (l 9))) (l 16)) (f (f (l 7) (l 15)) (f (f (f (f (l 12) (f (l 1) (l 17))) (l 6)) (f (f (f (l 3) (l 8)) (l 14)) (l 11))) (l 4)))),
(f (f (l 12) (l 1)) (f (f (f (f (f (f (f (f (f (l 5) (l 13)) (l 2)) (f (l 9) (f (l 4) (l 14)))) (l 16)) (f (l 3) (l 17))) (l 7)) (f (l 8) (l 11))) (f (f (l 0) (l 10)) (l 6))) (l 15))),
(f (l 3) (f (f (l 8) (f (f (f (f (f (f (l 16) (f (l 4) (f (l 12) (l 5)))) (f (f (l 0) (f (l 7) (l 11))) (l 15))) (l 9)) (l 2)) (f (f (l 13) (l 1)) (f (l 17) (l 6)))) (l 10))) (l 14))),
(f (l 9) (f (f (l 12) (f (l 1) (f (l 5) (l 17)))) (f (f (f (f (f (f (l 3) (l 13)) (f (f (l 16) (f (l 0) (l 11))) (l 8))) (f (l 10) (l 2))) (f (l 15) (l 4))) (f (l 14) (l 6))) (l 7))))] (by decide +kernel)
def part2064 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part2064 : Found part2064 :=
  batch [
(f (f (l 17) (f (f (f (l 6) (f (l 16) (l 3))) (f (f (l 11) (l 8)) (f (l 10) (f (l 14) (l 2))))) (l 7))) (f (f (f (l 9) (l 13)) (f (f (l 15) (f (f (l 1) (l 12)) (l 5))) (l 0))) (l 4))),
(f (l 11) (f (f (l 6) (f (f (f (f (f (f (l 7) (f (l 0) (l 12))) (f (f (l 2) (f (l 10) (l 5))) (l 15))) (f (l 8) (l 17))) (l 16)) (f (l 3) (f (l 14) (l 9)))) (l 4))) (f (l 1) (l 13)))),
(f (f (l 15) (f (f (l 16) (f (f (f (l 0) (l 10)) (f (l 7) (f (l 13) (l 3)))) (l 8))) (l 2))) (f (f (l 5) (f (f (l 9) (f (l 11) (f (l 12) (l 1)))) (l 17))) (f (f (l 14) (l 4)) (l 6)))),
(f (f (l 0) (l 11)) (f (f (f (f (l 12) (f (l 6) (l 4))) (f (f (f (l 9) (l 3)) (f (f (l 5) (l 16)) (f (f (f (l 10) (l 7)) (f (l 1) (l 14))) (l 13)))) (l 15))) (f (l 17) (l 2))) (l 8)))] (by decide +kernel)
def part2068 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part2068 : Found part2068 :=
  batch [
(f (f (l 1) (f (l 5) (l 11))) (f (l 15) (f (f (l 0) (l 13)) (f (f (l 17) (f (l 14) (f (f (l 9) (f (l 12) (l 3))) (f (f (l 8) (f (l 6) (f (f (l 7) (l 10)) (l 2)))) (l 16))))) (l 4))))),
(f (l 13) (f (f (f (f (l 15) (l 2)) (f (l 11) (l 9))) (f (f (f (l 4) (l 16)) (f (f (f (f (l 5) (l 12)) (l 3)) (f (f (l 14) (l 1)) (f (l 7) (f (l 10) (l 0))))) (l 8))) (l 17))) (l 6))),
(f (f (f (l 8) (f (f (l 3) (f (f (l 15) (f (f (f (f (l 7) (l 13)) (f (l 12) (l 2))) (f (l 5) (l 0))) (l 16))) (l 4))) (f (l 14) (l 9)))) (l 6)) (f (l 17) (f (f (l 11) (l 1)) (l 10)))),
(f (f (f (f (f (l 2) (f (f (l 11) (l 6)) (l 10))) (f (l 15) (l 0))) (l 13)) (l 17)) (f (f (l 4) (f (f (f (f (l 1) (f (l 5) (l 12))) (f (l 9) (l 16))) (f (l 3) (l 7))) (l 8))) (l 14)))] (by decide +kernel)
def part2072 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part2072 : Found part2072 :=
  batch [
(f (f (f (l 15) (l 3)) (f (f (l 2) (f (f (f (l 5) (l 14)) (f (l 4) (l 9))) (f (f (l 0) (l 12)) (l 8)))) (l 16))) (f (f (l 1) (f (l 17) (l 7))) (f (l 11) (f (l 10) (f (l 6) (l 13)))))),
(f (f (f (l 17) (l 3)) (f (f (f (f (f (f (l 8) (l 10)) (l 4)) (f (l 6) (l 11))) (f (l 13) (f (l 7) (l 1)))) (f (l 16) (l 9))) (l 15))) (f (f (l 14) (f (f (l 0) (l 12)) (l 5))) (l 2))),
(f (f (l 14) (f (f (l 13) (l 0)) (l 5))) (f (l 8) (f (f (l 4) (f (l 12) (l 7))) (f (f (l 3) (f (f (l 17) (f (f (f (l 6) (f (f (l 16) (l 1)) (l 10))) (l 11)) (l 15))) (l 9))) (l 2))))),
(f (f (l 3) (l 13)) (f (f (f (f (l 9) (f (f (l 10) (f (l 12) (l 1))) (l 14))) (l 5)) (f (l 16) (f (f (f (l 11) (l 7)) (f (l 2) (f (f (l 4) (l 17)) (f (l 0) (l 8))))) (l 15)))) (l 6)))] (by decide +kernel)
def part2076 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part2076 : Found part2076 :=
  batch [
(f (l 0) (f (f (l 6) (f (f (f (l 4) (f (l 10) (l 5))) (f (f (f (f (l 13) (f (l 11) (f (l 1) (l 14)))) (l 7)) (f (l 9) (f (l 3) (l 17)))) (l 16))) (f (l 15) (f (l 2) (l 8))))) (l 12))),
(f (f (l 3) (l 12)) (f (l 7) (f (f (f (l 2) (l 17)) (f (f (l 4) (f (l 15) (l 8))) (f (f (f (l 13) (f (l 9) (l 10))) (l 16)) (f (l 5) (l 1))))) (f (f (l 0) (f (l 11) (l 6))) (l 14))))),
(f (l 7) (f (f (l 12) (l 1)) (f (f (f (f (f (f (f (f (l 14) (l 0)) (f (l 10) (l 9))) (l 13)) (f (l 6) (l 3))) (f (l 8) (f (l 4) (l 16)))) (f (f (l 15) (l 5)) (l 2))) (l 17)) (l 11)))),
(f (f (f (f (f (f (f (l 4) (l 16)) (f (f (l 2) (l 11)) (l 8))) (f (f (l 6) (l 12)) (l 3))) (l 7)) (f (f (l 15) (l 0)) (l 9))) (l 17)) (f (l 14) (f (l 1) (f (f (l 13) (l 5)) (l 10)))))] (by decide +kernel)
def cert103 := ((part2060 ++ part2064) ++ (part2068 ++ (part2072 ++ part2076)))
theorem ok_cert103 : Found cert103 := (Six.append (Six.append ok_part2060 ok_part2064) (Six.append ok_part2068 (Six.append ok_part2072 ok_part2076)))
end Six
