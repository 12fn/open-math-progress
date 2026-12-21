import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part2200 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part2200 : Found part2200 :=
  batch [
(f (f (f (f (l 9) (l 16)) (f (l 15) (f (l 17) (f (f (l 1) (f (l 8) (l 14))) (l 12))))) (f (l 7) (l 4))) (f (l 2) (f (f (f (l 10) (f (f (l 5) (l 13)) (l 0))) (l 11)) (f (l 3) (l 6))))),
(f (l 1) (f (f (l 16) (f (f (l 6) (l 4)) (f (l 2) (f (f (l 9) (f (f (f (l 3) (f (l 5) (f (f (l 8) (f (l 12) (f (l 13) (l 0)))) (l 14)))) (l 17)) (l 10))) (l 15))))) (f (l 11) (l 7)))),
(f (f (f (l 7) (l 14)) (f (f (l 8) (f (f (f (f (f (l 13) (f (l 4) (f (l 11) (l 6)))) (l 12)) (l 16)) (f (l 15) (f (l 10) (l 2)))) (l 3))) (l 9))) (f (f (l 17) (f (l 1) (l 5))) (l 0))),
(f (f (l 1) (f (l 16) (l 6))) (f (f (f (f (f (l 8) (f (l 5) (l 11))) (l 15)) (f (f (l 9) (l 13)) (l 4))) (f (l 7) (f (l 2) (l 17)))) (f (f (l 3) (l 12)) (f (f (l 0) (l 10)) (l 14)))))] (by decide +kernel)
def part2204 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part2204 : Found part2204 :=
  batch [
(f (f (f (l 15) (f (l 7) (l 0))) (f (f (l 16) (f (l 2) (l 5))) (f (l 9) (l 12)))) (f (f (f (f (f (f (l 14) (l 8)) (f (l 1) (l 11))) (l 6)) (f (l 13) (l 4))) (l 17)) (f (l 3) (l 10)))),
(f (f (l 9) (f (f (l 1) (f (l 17) (l 5))) (l 12))) (f (f (f (f (f (l 4) (f (l 8) (l 15))) (f (f (f (l 6) (f (f (l 11) (l 10)) (l 0))) (l 16)) (l 14))) (l 2)) (f (l 3) (l 13))) (l 7))),
(f (f (l 10) (f (l 0) (l 11))) (f (f (f (f (l 4) (l 8)) (l 16)) (f (f (f (f (l 14) (l 1)) (f (f (l 3) (l 12)) (l 9))) (f (l 5) (l 13))) (f (l 17) (l 7)))) (f (l 2) (f (l 15) (l 6))))),
(f (f (l 1) (f (f (f (l 16) (f (f (l 17) (f (l 8) (l 2))) (f (f (l 6) (f (f (f (l 12) (f (l 3) (l 15))) (l 13)) (l 10))) (l 7)))) (f (f (l 9) (l 14)) (l 4))) (l 0))) (f (l 11) (l 5)))] (by decide +kernel)
def part2208 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part2208 : Found part2208 :=
  batch [
(f (f (f (l 8) (f (l 0) (l 14))) (l 5)) (f (f (f (f (f (l 15) (f (l 6) (l 4))) (f (l 7) (f (l 11) (f (l 1) (l 13))))) (f (f (l 17) (l 10)) (l 2))) (f (f (l 9) (l 16)) (l 3))) (l 12))),
(f (f (f (f (l 1) (l 8)) (l 16)) (f (f (f (l 6) (l 4)) (l 14)) (l 12))) (f (f (f (l 7) (f (f (f (l 3) (f (l 13) (l 5))) (f (f (l 9) (l 15)) (l 0))) (f (l 11) (l 2)))) (l 10)) (l 17))),
(f (l 1) (f (f (f (f (l 2) (f (l 6) (l 13))) (f (f (f (l 17) (l 8)) (f (f (f (l 9) (f (l 16) (f (l 0) (l 7)))) (l 12)) (l 14))) (l 4))) (f (f (l 3) (l 11)) (l 10))) (f (l 5) (l 15)))),
(f (f (f (l 17) (f (l 2) (l 6))) (f (f (f (l 7) (f (f (l 3) (l 11)) (l 13))) (l 9)) (l 12))) (f (f (l 4) (f (l 15) (l 8))) (f (f (f (f (l 10) (l 0)) (l 16)) (l 5)) (f (l 14) (l 1)))))] (by decide +kernel)
def part2212 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part2212 : Found part2212 :=
  batch [
(f (f (l 15) (f (f (f (f (f (l 5) (l 11)) (l 3)) (f (l 17) (l 10))) (f (f (l 12) (l 9)) (l 1))) (l 14))) (f (f (f (f (l 16) (l 0)) (l 8)) (f (f (l 13) (l 7)) (l 2))) (f (l 4) (l 6)))),
(f (l 1) (f (l 13) (f (f (f (f (l 15) (l 9)) (f (l 6) (f (l 4) (l 11)))) (f (f (f (f (f (l 10) (f (l 12) (l 3))) (f (l 17) (l 7))) (f (l 14) (f (l 0) (l 5)))) (l 2)) (l 16))) (l 8)))),
(f (f (f (l 16) (f (l 10) (l 1))) (f (f (f (f (l 4) (l 7)) (f (f (f (l 14) (f (f (l 17) (l 0)) (l 12))) (l 6)) (l 9))) (l 15)) (l 3))) (f (f (l 2) (f (l 13) (l 8))) (f (l 5) (l 11)))),
(f (f (l 17) (f (l 9) (l 3))) (f (f (f (f (l 0) (l 14)) (f (f (l 7) (l 13)) (l 1))) (l 10)) (f (f (f (l 12) (f (f (f (l 5) (l 11)) (l 4)) (f (l 8) (l 16)))) (f (l 2) (l 6))) (l 15))))] (by decide +kernel)
def part2216 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part2216 : Found part2216 :=
  batch [
(f (f (f (l 3) (f (l 2) (f (l 4) (f (l 13) (f (f (l 5) (f (f (f (l 11) (l 1)) (l 8)) (f (l 15) (l 7)))) (l 14)))))) (f (l 9) (l 17))) (f (f (l 0) (f (l 16) (l 10))) (f (l 6) (l 12)))),
(f (l 2) (f (f (l 3) (f (f (l 7) (f (f (f (l 1) (l 14)) (f (l 0) (l 11))) (l 9))) (l 8))) (f (f (f (l 5) (l 15)) (f (f (f (l 4) (l 12)) (f (l 13) (l 6))) (f (l 17) (l 10)))) (l 16)))),
(f (l 14) (f (f (f (f (f (l 17) (l 7)) (f (l 8) (f (l 11) (f (l 0) (l 13))))) (f (f (f (f (l 2) (f (l 16) (l 5))) (f (l 10) (l 12))) (f (f (l 15) (l 1)) (l 6))) (l 3))) (l 9)) (l 4))),
(f (l 16) (f (f (f (f (f (f (l 7) (l 14)) (f (f (f (l 13) (l 9)) (f (f (l 5) (f (l 11) (l 2))) (l 17))) (l 6))) (l 4)) (f (f (l 10) (l 15)) (l 3))) (f (f (l 8) (l 12)) (l 1))) (l 0)))] (by decide +kernel)
def cert110 := ((part2200 ++ part2204) ++ (part2208 ++ (part2212 ++ part2216)))
theorem ok_cert110 : Found cert110 := (Six.append (Six.append ok_part2200 ok_part2204) (Six.append ok_part2208 (Six.append ok_part2212 ok_part2216)))
end Six
