import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1560 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part1560 : Found part1560 :=
  batch [
(f (f (f (f (l 15) (f (f (l 8) (l 16)) (f (f (l 11) (l 6)) (f (l 14) (f (l 3) (l 0)))))) (f (f (l 17) (f (l 7) (f (l 10) (l 1)))) (f (l 13) (l 5)))) (l 9)) (f (l 2) (f (l 12) (l 4)))),
(f (l 16) (f (f (f (f (f (l 17) (f (l 11) (l 1))) (f (f (f (f (f (l 7) (l 13)) (f (l 2) (f (l 15) (l 3)))) (l 10)) (l 5)) (l 8))) (f (l 6) (l 14))) (f (l 0) (f (l 12) (l 4)))) (l 9))),
(f (l 1) (f (f (f (f (l 9) (f (f (l 13) (f (l 7) (f (f (l 14) (l 4)) (l 2)))) (l 5))) (l 11)) (f (f (f (f (l 17) (l 3)) (l 10)) (f (l 12) (f (l 6) (f (l 0) (l 15))))) (l 8))) (l 16))),
(f (f (l 6) (l 15)) (f (l 1) (f (f (f (l 17) (f (l 4) (l 12))) (f (f (l 16) (f (f (l 10) (l 8)) (l 2))) (f (f (f (l 3) (f (f (l 0) (f (l 13) (l 5))) (l 14))) (l 9)) (l 7)))) (l 11))))] (by decide +kernel)
def part1564 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part1564 : Found part1564 :=
  batch [
(f (f (l 15) (f (f (f (f (f (f (l 0) (f (l 8) (l 10))) (l 17)) (l 3)) (f (f (l 13) (f (f (l 11) (l 5)) (l 2))) (l 9))) (f (l 16) (l 6))) (f (l 7) (l 14)))) (f (l 1) (f (l 12) (l 4)))),
(f (f (f (l 16) (f (l 7) (f (l 0) (l 3)))) (f (f (f (l 1) (l 12)) (f (l 14) (l 5))) (l 8))) (f (f (f (f (f (l 6) (f (f (l 10) (l 13)) (l 11))) (l 4)) (l 17)) (l 15)) (f (l 9) (l 2)))),
(f (f (l 10) (l 9)) (f (f (l 4) (f (f (f (f (f (f (f (l 5) (f (f (f (l 13) (l 6)) (f (l 2) (l 12))) (l 16))) (f (f (l 3) (l 15)) (l 1))) (l 17)) (l 11)) (l 8)) (l 7)) (l 14))) (l 0))),
(f (l 9) (f (f (f (l 3) (f (l 1) (l 14))) (f (f (l 15) (f (f (f (f (l 2) (f (l 6) (l 10))) (l 5)) (l 8)) (f (f (f (l 4) (f (l 0) (f (l 7) (l 11)))) (l 16)) (l 12)))) (l 17))) (l 13)))] (by decide +kernel)
def part1568 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part1568 : Found part1568 :=
  batch [
(f (f (l 9) (f (f (f (l 4) (f (l 2) (l 12))) (f (l 1) (f (f (l 16) (f (l 8) (f (f (l 7) (f (l 10) (l 3))) (f (l 15) (l 6))))) (l 17)))) (l 14))) (f (l 5) (f (l 11) (f (l 13) (l 0))))),
(f (f (f (f (l 16) (f (f (l 14) (f (l 7) (f (f (l 3) (f (l 6) (l 2))) (l 17)))) (f (l 15) (l 9)))) (l 8)) (f (f (l 4) (l 12)) (l 0))) (f (f (l 5) (f (l 10) (f (l 11) (l 1)))) (l 13))),
(f (f (f (l 6) (l 11)) (l 2)) (f (f (f (f (l 1) (l 5)) (l 7)) (l 13)) (f (f (l 17) (l 4)) (f (f (f (l 16) (f (l 8) (f (l 3) (f (f (l 12) (l 0)) (l 10))))) (l 14)) (f (l 15) (l 9)))))),
(f (f (f (f (f (f (f (l 14) (f (l 2) (l 6))) (f (f (l 11) (l 4)) (l 1))) (f (l 3) (l 10))) (f (l 17) (l 8))) (f (l 7) (l 15))) (f (l 5) (l 16))) (f (l 9) (f (l 12) (f (l 13) (l 0)))))] (by decide +kernel)
def part1572 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part1572 : Found part1572 :=
  batch [
(f (f (f (f (l 7) (f (l 14) (f (l 5) (f (f (l 16) (f (l 0) (l 11))) (l 8))))) (f (f (l 1) (f (l 12) (l 4))) (l 15))) (f (l 9) (f (l 13) (f (l 2) (f (l 3) (l 10)))))) (f (l 17) (l 6))),
(f (f (f (f (l 6) (f (f (l 11) (l 3)) (l 2))) (l 15)) (l 14)) (f (f (f (l 0) (f (l 4) (l 12))) (l 9)) (f (f (f (f (l 17) (f (l 1) (l 10))) (f (l 5) (l 13))) (l 8)) (f (l 7) (l 16))))),
(f (f (l 0) (f (l 5) (l 12))) (f (f (l 11) (f (f (l 1) (f (l 3) (l 14))) (l 7))) (f (l 2) (f (f (f (l 15) (f (f (f (l 4) (l 17)) (f (l 8) (l 10))) (l 13))) (f (l 6) (l 16))) (l 9))))),
(f (f (l 9) (f (f (l 13) (l 0)) (l 11))) (f (f (f (f (l 1) (l 7)) (l 5)) (f (f (f (f (f (l 2) (f (l 3) (l 10))) (f (l 15) (l 8))) (f (l 6) (l 14))) (l 17)) (l 16))) (f (l 4) (l 12))))] (by decide +kernel)
def part1576 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part1576 : Found part1576 :=
  batch [
(f (f (f (f (l 5) (f (l 7) (f (l 10) (f (l 13) (l 1))))) (l 16)) (f (l 8) (f (l 14) (f (f (f (l 2) (f (l 11) (l 6))) (l 4)) (l 17))))) (f (f (l 9) (l 15)) (f (l 0) (f (l 12) (l 3))))),
(f (f (l 12) (l 0)) (f (l 10) (f (f (f (f (f (l 13) (l 5)) (l 2)) (f (f (f (f (f (l 15) (l 3)) (f (l 11) (l 7))) (f (l 6) (l 14))) (f (l 1) (l 8))) (l 17))) (f (l 16) (l 9))) (l 4)))),
(f (f (l 7) (f (f (l 2) (l 12)) (l 10))) (f (f (f (l 8) (l 16)) (f (f (f (f (f (f (l 1) (f (l 11) (l 6))) (l 5)) (f (l 9) (l 17))) (l 13)) (f (f (l 0) (l 3)) (l 15))) (l 14))) (l 4))),
(f (f (f (f (l 5) (l 1)) (l 16)) (f (l 13) (l 8))) (f (f (f (l 17) (f (f (f (l 14) (l 7)) (f (f (f (f (l 10) (l 0)) (l 6)) (l 4)) (l 9))) (l 12))) (f (f (l 11) (l 3)) (l 2))) (l 15)))] (by decide +kernel)
def cert078 := ((part1560 ++ part1564) ++ (part1568 ++ (part1572 ++ part1576)))
theorem ok_cert078 : Found cert078 := (Six.append (Six.append ok_part1560 ok_part1564) (Six.append ok_part1568 (Six.append ok_part1572 ok_part1576)))
end Six
