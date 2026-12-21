import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1580 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1580 : Found part1580 :=
  batch [
(f (f (l 16) (l 4)) (f (f (f (f (l 7) (f (f (l 15) (f (f (l 10) (f (l 12) (l 2))) (l 3))) (l 9))) (f (f (f (l 5) (l 13)) (f (l 0) (f (l 6) (l 11)))) (l 17))) (l 14)) (f (l 1) (l 8)))),
(f (f (f (l 5) (f (l 16) (f (f (l 2) (l 11)) (l 7)))) (l 14)) (f (f (l 15) (f (f (f (l 8) (l 10)) (f (l 1) (f (l 3) (l 13)))) (f (l 17) (l 6)))) (f (f (f (l 12) (l 9)) (l 0)) (l 4)))),
(f (f (f (f (l 11) (f (l 0) (f (l 13) (l 4)))) (l 9)) (l 6)) (f (f (f (f (l 5) (f (l 8) (f (l 2) (l 10)))) (l 15)) (l 17)) (f (f (f (f (l 1) (f (l 12) (l 3))) (l 14)) (l 16)) (l 7)))),
(f (f (f (f (f (l 11) (l 2)) (f (l 8) (l 16))) (f (l 14) (l 5))) (f (f (l 0) (f (l 3) (l 15))) (f (l 7) (l 10)))) (f (f (f (f (l 13) (f (f (l 12) (l 4)) (l 1))) (l 9)) (l 6)) (l 17)))] (by decide +kernel)
def part1584 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))))]
theorem ok_part1584 : Found part1584 :=
  batch [
(f (f (l 1) (f (l 4) (l 17))) (f (f (f (l 0) (f (l 5) (l 16))) (l 11)) (f (f (l 13) (f (f (f (f (l 9) (l 14)) (f (l 3) (f (f (l 2) (f (l 10) (l 6))) (l 15)))) (l 7)) (l 8))) (l 12)))),
(f (f (l 12) (l 7)) (f (f (f (l 8) (f (f (f (f (f (l 11) (l 6)) (f (l 0) (l 17))) (l 4)) (f (f (l 2) (f (l 13) (l 3))) (f (l 9) (l 16)))) (l 1))) (f (l 14) (f (l 10) (l 5)))) (l 15))),
(f (f (f (l 0) (f (l 12) (l 5))) (l 15)) (f (f (f (l 2) (f (l 3) (l 16))) (l 10)) (f (f (f (f (f (l 13) (f (l 1) (f (l 14) (l 4)))) (l 8)) (f (l 6) (l 11))) (l 7)) (f (l 17) (l 9))))),
(f (f (f (f (l 2) (f (l 11) (l 6))) (l 14)) (f (l 12) (l 3))) (f (f (f (f (l 8) (f (l 17) (f (f (l 4) (f (f (l 13) (l 7)) (l 0))) (l 10)))) (l 9)) (l 15)) (f (f (l 16) (l 5)) (l 1))))] (by decide +kernel)
def part1588 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part1588 : Found part1588 :=
  batch [
(f (f (f (l 3) (f (l 1) (f (l 13) (l 9)))) (l 14)) (f (f (f (f (l 15) (f (f (l 4) (f (f (l 11) (f (l 2) (l 12))) (l 6))) (l 16))) (l 8)) (f (f (f (l 7) (l 10)) (l 0)) (l 5))) (l 17))),
(f (f (f (l 8) (f (f (f (l 6) (l 16)) (f (l 11) (l 2))) (l 4))) (f (f (f (l 7) (f (l 10) (f (l 14) (l 1)))) (l 5)) (f (l 9) (l 15)))) (f (l 17) (f (l 13) (f (l 0) (f (l 3) (l 12)))))),
(f (f (l 6) (l 12)) (f (f (l 5) (f (f (l 4) (f (f (l 14) (l 9)) (f (l 2) (l 11)))) (f (l 16) (f (l 15) (f (l 17) (f (f (l 3) (f (l 0) (f (l 7) (l 10)))) (f (l 8) (l 13)))))))) (l 1))),
(f (f (f (f (f (l 12) (f (f (l 14) (l 7)) (f (l 3) (l 1)))) (l 8)) (f (l 6) (f (l 17) (f (f (l 2) (f (l 4) (l 11))) (f (l 15) (l 9)))))) (l 13)) (f (f (l 5) (l 10)) (f (l 0) (l 16))))] (by decide +kernel)
def part1592 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1592 : Found part1592 :=
  batch [
(f (f (f (f (f (f (f (l 1) (l 12)) (l 11)) (l 9)) (l 5)) (f (f (l 6) (f (f (l 4) (l 16)) (l 2))) (l 13))) (l 15)) (f (f (f (f (l 3) (f (l 0) (f (l 8) (l 10)))) (l 14)) (l 7)) (l 17))),
(f (f (f (f (l 15) (l 8)) (f (l 16) (f (l 9) (f (f (l 6) (f (f (l 10) (f (l 0) (l 14))) (l 11))) (l 4))))) (f (l 5) (l 2))) (f (f (l 3) (l 17)) (f (f (l 1) (f (l 7) (l 13))) (l 12)))),
(f (l 6) (f (f (l 2) (f (f (l 11) (f (l 9) (f (l 8) (f (l 14) (f (f (l 0) (f (l 5) (l 15))) (f (f (f (f (l 12) (f (l 13) (l 1))) (l 7)) (l 4)) (l 17))))))) (f (l 3) (l 16)))) (l 10))),
(f (f (f (l 9) (l 1)) (l 13)) (f (f (l 5) (f (l 7) (f (l 10) (f (l 11) (l 0))))) (f (f (l 15) (f (l 16) (f (f (l 4) (f (l 12) (l 8))) (f (l 14) (f (l 6) (f (l 3) (l 2))))))) (l 17))))] (by decide +kernel)
def part1596 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part1596 : Found part1596 :=
  batch [
(f (f (l 4) (f (f (f (f (l 16) (l 9)) (f (l 14) (f (f (f (l 3) (l 15)) (f (f (l 13) (l 8)) (l 0))) (l 6)))) (f (f (l 1) (f (l 17) (l 5))) (l 11))) (l 12))) (f (f (l 2) (l 10)) (l 7))),
(f (f (f (l 13) (l 5)) (f (l 8) (f (l 16) (l 1)))) (f (f (l 2) (f (l 14) (f (l 7) (f (f (l 17) (l 9)) (f (f (l 12) (l 3)) (l 10)))))) (f (l 15) (f (f (l 0) (f (l 11) (l 4))) (l 6))))),
(f (f (f (l 15) (f (f (l 0) (f (l 6) (l 12))) (l 3))) (f (l 14) (l 9))) (f (f (l 16) (f (f (l 11) (l 4)) (f (l 8) (f (l 13) (l 2))))) (f (f (f (l 1) (l 17)) (f (l 7) (l 10))) (l 5)))),
(f (l 8) (f (f (f (f (f (f (l 7) (f (f (f (l 9) (f (f (l 4) (l 10)) (l 1))) (l 14)) (l 13))) (l 17)) (f (l 6) (f (l 0) (f (l 3) (l 11))))) (l 15)) (l 16)) (f (f (l 5) (l 12)) (l 2))))] (by decide +kernel)
def cert079 := ((part1580 ++ part1584) ++ (part1588 ++ (part1592 ++ part1596)))
theorem ok_cert079 : Found cert079 := (Six.append (Six.append ok_part1580 ok_part1584) (Six.append ok_part1588 (Six.append ok_part1592 ok_part1596)))
end Six
