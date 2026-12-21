import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1820 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part1820 : Found part1820 :=
  batch [
(f (l 11) (f (f (l 1) (f (l 14) (f (f (l 8) (f (f (f (f (f (l 4) (f (l 9) (f (f (l 15) (l 3)) (l 10)))) (l 13)) (l 0)) (f (l 17) (l 7))) (f (l 6) (f (l 16) (l 2))))) (l 12)))) (l 5))),
(f (f (f (l 2) (l 8)) (f (f (f (l 11) (l 1)) (f (l 5) (l 15))) (l 13))) (f (l 7) (f (f (f (f (l 6) (l 3)) (l 14)) (f (f (l 12) (f (f (l 0) (f (l 4) (l 10))) (l 16))) (l 9))) (l 17)))),
(f (f (l 15) (l 8)) (f (f (l 10) (f (l 11) (l 1))) (f (f (f (l 14) (f (f (l 3) (f (f (l 13) (f (l 2) (l 4))) (f (f (f (l 0) (f (l 12) (l 5))) (l 9)) (l 16)))) (l 17))) (l 7)) (l 6)))),
(f (f (l 11) (l 6)) (f (l 1) (f (f (f (l 0) (f (l 14) (l 4))) (f (f (l 8) (f (f (f (l 5) (l 15)) (f (l 16) (f (f (l 13) (f (f (l 9) (l 10)) (l 3))) (l 12)))) (l 7))) (l 17))) (l 2))))] (by decide +kernel)
def part1824 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part1824 : Found part1824 :=
  batch [
(f (f (f (l 3) (l 13)) (f (f (f (l 1) (l 11)) (f (l 7) (l 15))) (l 4))) (f (f (l 9) (f (l 17) (l 0))) (f (f (f (f (f (l 2) (f (l 10) (l 5))) (l 8)) (l 16)) (f (l 6) (l 12))) (l 14)))),
(f (f (f (f (l 6) (l 15)) (f (f (l 2) (l 12)) (l 10))) (l 13)) (f (f (f (l 4) (l 16)) (l 0)) (f (l 8) (f (f (f (l 17) (f (f (l 5) (f (l 9) (l 11))) (f (l 14) (l 1)))) (l 3)) (l 7))))),
(f (l 2) (f (l 13) (f (f (f (l 0) (f (f (f (f (l 3) (f (l 4) (l 15))) (f (l 11) (l 14))) (l 8)) (l 16))) (f (f (l 9) (f (f (f (l 10) (f (l 1) (l 17))) (l 6)) (l 5))) (l 12))) (l 7)))),
(f (l 1) (f (f (l 16) (f (f (f (l 3) (l 12)) (f (l 15) (l 5))) (f (f (f (l 9) (l 14)) (f (f (f (l 6) (l 13)) (f (f (l 0) (f (l 8) (l 10))) (l 17))) (l 7))) (l 2)))) (f (l 11) (l 4))))] (by decide +kernel)
def part1828 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1828 : Found part1828 :=
  batch [
(f (f (f (f (f (f (f (l 17) (l 8)) (f (l 11) (l 2))) (l 5)) (f (l 13) (f (l 7) (l 0)))) (f (l 3) (f (l 15) (l 6)))) (l 16)) (f (f (l 14) (f (f (l 10) (l 4)) (l 1))) (f (l 12) (l 9)))),
(f (l 7) (f (f (f (f (f (l 9) (f (l 14) (f (f (f (l 5) (f (f (l 0) (l 10)) (l 6))) (l 17)) (f (l 3) (l 12))))) (f (l 8) (l 16))) (l 1)) (f (f (l 11) (l 4)) (l 15))) (f (l 2) (l 13)))),
(f (f (l 17) (f (f (l 7) (f (f (l 3) (l 16)) (f (l 6) (f (f (l 13) (f (f (l 5) (l 11)) (l 1))) (l 9))))) (l 15))) (f (f (f (l 12) (l 2)) (l 8)) (f (f (l 14) (l 4)) (f (l 10) (l 0))))),
(f (f (f (f (f (f (l 9) (l 12)) (f (f (l 2) (f (l 11) (l 5))) (l 14))) (f (l 1) (f (l 6) (l 16)))) (l 15)) (f (l 17) (f (l 8) (l 3)))) (f (f (l 13) (f (f (l 10) (l 7)) (l 0))) (l 4)))] (by decide +kernel)
def part1832 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part1832 : Found part1832 :=
  batch [
(f (f (l 7) (l 17)) (f (f (f (l 8) (l 0)) (f (f (f (l 14) (f (f (l 5) (l 11)) (l 2))) (f (l 12) (l 6))) (l 16))) (f (f (l 3) (f (f (f (l 4) (l 10)) (f (l 15) (l 1))) (l 13))) (l 9)))),
(f (l 8) (f (f (f (f (f (f (l 2) (f (l 14) (l 4))) (f (l 17) (f (l 9) (f (l 10) (f (l 12) (l 0)))))) (l 7)) (f (l 16) (f (l 6) (l 3)))) (l 13)) (f (f (f (l 5) (l 11)) (l 1)) (l 15)))),
(f (f (l 17) (f (l 3) (l 4))) (f (f (f (f (f (f (f (l 8) (f (l 14) (f (f (l 5) (l 12)) (l 1)))) (f (l 6) (l 13))) (l 16)) (l 2)) (l 7)) (f (f (l 10) (f (l 0) (l 15))) (l 9))) (l 11))),
(f (l 6) (f (f (f (f (f (l 2) (f (l 5) (l 11))) (l 14)) (f (f (f (f (l 1) (l 17)) (f (f (f (l 10) (f (l 3) (l 13))) (l 9)) (f (l 15) (l 4)))) (l 7)) (l 8))) (f (l 12) (l 0))) (l 16)))] (by decide +kernel)
def part1836 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part1836 : Found part1836 :=
  batch [
(f (f (f (f (f (l 3) (l 12)) (f (f (f (l 9) (l 14)) (f (f (l 7) (f (l 1) (f (l 17) (l 4)))) (l 6))) (l 15))) (f (f (l 13) (l 2)) (f (l 5) (l 10)))) (l 8)) (f (f (l 11) (l 0)) (l 16))),
(f (f (l 11) (l 1)) (f (f (f (f (f (f (f (f (l 15) (l 8)) (f (l 4) (l 0))) (f (l 6) (l 12))) (f (l 13) (l 7))) (f (l 9) (l 17))) (l 2)) (f (l 14) (f (l 3) (l 10)))) (f (l 16) (l 5)))),
(f (f (f (l 7) (l 10)) (f (f (f (f (l 2) (l 17)) (l 4)) (l 8)) (l 12))) (f (f (f (f (l 13) (f (l 16) (f (l 3) (l 5)))) (f (f (l 1) (f (l 6) (l 14))) (l 11))) (f (l 15) (l 0))) (l 9))),
(f (f (l 1) (l 15)) (f (f (l 6) (f (f (f (l 10) (f (f (l 4) (l 14)) (l 2))) (l 16)) (l 7))) (f (f (f (l 3) (l 13)) (f (f (l 17) (f (f (l 8) (l 11)) (l 0))) (f (l 5) (l 12)))) (l 9))))] (by decide +kernel)
def cert091 := ((part1820 ++ part1824) ++ (part1828 ++ (part1832 ++ part1836)))
theorem ok_cert091 : Found cert091 := (Six.append (Six.append ok_part1820 ok_part1824) (Six.append ok_part1828 (Six.append ok_part1832 ok_part1836)))
end Six
