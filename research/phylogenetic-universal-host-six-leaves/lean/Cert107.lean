import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part2140 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part2140 : Found part2140 :=
  batch [
(f (f (f (f (l 3) (f (l 5) (l 13))) (f (l 2) (f (l 16) (f (f (f (f (f (l 4) (l 11)) (f (f (l 17) (l 1)) (f (l 6) (l 10)))) (l 9)) (l 14)) (l 8))))) (l 15)) (f (l 0) (f (l 7) (l 12)))),
(f (l 16) (f (f (f (f (f (f (l 0) (f (l 8) (l 10))) (l 13)) (f (l 6) (f (l 4) (l 12)))) (l 2)) (f (l 3) (l 7))) (f (f (l 14) (f (l 5) (f (f (l 1) (l 15)) (l 11)))) (f (l 9) (l 17))))),
(f (l 1) (f (f (f (l 12) (f (f (f (f (f (l 0) (f (f (l 4) (l 5)) (l 14))) (l 13)) (f (l 16) (l 2))) (f (l 3) (f (l 9) (l 11)))) (f (l 8) (l 15)))) (f (l 17) (l 6))) (f (l 10) (l 7)))),
(f (f (f (f (l 17) (l 8)) (f (f (f (l 15) (f (l 5) (l 10))) (f (l 13) (l 4))) (f (l 0) (l 16)))) (f (l 3) (f (l 11) (l 7)))) (f (f (f (l 1) (l 6)) (l 14)) (f (f (l 12) (l 2)) (l 9))))] (by decide +kernel)
def part2144 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part2144 : Found part2144 :=
  batch [
(f (f (f (f (l 0) (l 15)) (l 11)) (l 9)) (f (f (l 5) (f (l 12) (l 4))) (f (l 17) (f (f (f (f (l 14) (f (f (l 2) (f (l 6) (l 10))) (l 1))) (f (l 8) (l 13))) (l 16)) (f (l 3) (l 7)))))),
(f (l 12) (f (l 0) (f (f (f (l 10) (f (l 4) (l 17))) (f (f (f (f (l 15) (f (f (l 2) (l 9)) (f (f (f (l 6) (f (l 1) (l 11))) (l 16)) (l 13)))) (l 7)) (f (l 8) (l 3))) (l 14))) (l 5)))),
(f (f (f (l 3) (l 15)) (f (f (f (f (l 16) (f (f (l 12) (l 0)) (l 10))) (l 5)) (l 9)) (l 14))) (f (f (f (l 4) (f (f (l 13) (f (l 11) (l 6))) (l 17))) (f (l 1) (l 8))) (f (l 2) (l 7)))),
(f (l 3) (f (l 11) (f (f (l 7) (l 12)) (f (f (f (f (f (f (f (l 1) (l 13)) (l 10)) (f (l 16) (l 9))) (f (l 4) (f (l 5) (l 14)))) (f (l 2) (l 8))) (l 15)) (f (f (l 6) (l 0)) (l 17))))))] (by decide +kernel)
def part2148 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part2148 : Found part2148 :=
  batch [
(f (l 17) (f (f (f (l 10) (l 5)) (f (f (f (l 1) (l 14)) (f (f (f (f (f (l 4) (l 15)) (f (l 6) (l 11))) (f (l 0) (f (l 12) (l 8)))) (f (l 3) (f (l 16) (l 7)))) (l 9))) (l 13))) (l 2))),
(f (f (l 6) (f (l 1) (l 11))) (f (f (l 2) (l 13)) (f (f (f (l 8) (f (f (l 4) (f (l 15) (l 5))) (f (l 17) (f (f (f (l 10) (l 7)) (l 3)) (l 12))))) (f (f (l 14) (l 0)) (l 9))) (l 16)))),
(f (l 6) (f (f (f (f (l 7) (f (f (f (l 16) (l 0)) (f (l 1) (f (f (l 14) (f (l 5) (f (l 3) (l 11)))) (l 13)))) (l 9))) (f (f (l 8) (l 10)) (f (l 2) (l 17)))) (l 15)) (f (l 12) (l 4)))),
(f (l 14) (f (f (f (f (l 13) (l 6)) (l 3)) (f (l 16) (f (f (l 7) (l 10)) (l 0)))) (f (l 2) (f (f (f (f (l 4) (f (l 11) (l 5))) (l 17)) (f (f (f (l 1) (l 15)) (l 12)) (l 8))) (l 9)))))] (by decide +kernel)
def part2152 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9)))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part2152 : Found part2152 :=
  batch [
(f (f (l 7) (f (l 16) (f (f (f (l 11) (f (f (l 5) (l 13)) (l 3))) (f (l 17) (f (l 2) (l 8)))) (l 15)))) (f (f (l 1) (f (l 12) (l 9))) (f (f (f (f (l 6) (l 10)) (l 4)) (l 14)) (l 0)))),
(f (f (l 6) (l 17)) (f (f (f (f (f (f (f (f (l 1) (f (l 7) (l 13))) (l 16)) (f (l 14) (f (l 3) (f (l 5) (l 11))))) (l 4)) (l 9)) (f (f (l 8) (f (l 0) (l 10))) (l 15))) (l 12)) (l 2))),
(f (f (f (f (f (l 2) (f (l 5) (l 15))) (l 13)) (f (l 3) (f (f (f (f (f (l 14) (l 1)) (l 11)) (f (l 4) (f (l 16) (f (l 6) (l 10))))) (l 9)) (l 7)))) (l 12)) (f (f (l 17) (l 0)) (l 8))),
(f (l 14) (f (f (f (f (f (l 9) (l 15)) (l 1)) (f (f (l 16) (l 6)) (f (l 3) (l 10)))) (f (f (f (f (l 0) (l 12)) (l 8)) (f (f (l 4) (l 17)) (f (l 11) (l 5)))) (f (l 2) (l 13)))) (l 7)))] (by decide +kernel)
def part2156 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part2156 : Found part2156 :=
  batch [
(f (l 17) (f (f (f (f (f (l 15) (l 1)) (l 7)) (f (f (l 8) (f (l 16) (l 2))) (f (f (f (f (l 14) (f (l 5) (f (l 6) (l 12)))) (l 10)) (l 13)) (l 3)))) (f (f (l 0) (l 9)) (l 11))) (l 4))),
(f (f (f (l 7) (f (l 11) (l 1))) (f (l 2) (f (l 14) (l 6)))) (f (f (f (l 16) (f (l 9) (l 3))) (f (f (l 8) (f (l 13) (l 4))) (f (f (f (l 0) (f (l 12) (l 5))) (l 10)) (l 15)))) (l 17))),
(f (l 16) (f (f (f (f (l 14) (f (l 8) (l 4))) (f (l 17) (f (f (l 6) (l 12)) (l 5)))) (f (l 3) (f (f (l 9) (f (f (f (l 7) (f (l 1) (l 11))) (f (l 15) (l 0))) (l 13))) (l 10)))) (l 2))),
(f (f (l 16) (f (l 1) (l 7))) (f (f (f (l 3) (f (l 15) (l 9))) (f (f (f (l 17) (f (l 4) (l 5))) (f (f (f (l 6) (l 11)) (l 0)) (l 13))) (l 10))) (f (f (l 2) (f (l 8) (l 14))) (l 12))))] (by decide +kernel)
def cert107 := ((part2140 ++ part2144) ++ (part2148 ++ (part2152 ++ part2156)))
theorem ok_cert107 : Found cert107 := (Six.append (Six.append ok_part2140 ok_part2144) (Six.append ok_part2148 (Six.append ok_part2152 ok_part2156)))
end Six
