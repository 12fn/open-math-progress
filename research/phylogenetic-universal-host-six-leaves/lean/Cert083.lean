import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1660 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part1660 : Found part1660 :=
  batch [
(f (f (f (l 5) (f (l 13) (l 0))) (f (l 16) (f (l 4) (l 10)))) (f (l 3) (f (f (l 1) (f (l 15) (l 8))) (f (f (f (l 6) (f (f (l 11) (f (l 12) (l 2))) (l 7))) (f (l 9) (l 17))) (l 14))))),
(f (l 1) (f (l 11) (f (l 10) (f (f (l 5) (f (f (f (f (l 17) (l 8)) (f (l 16) (f (f (l 15) (f (f (l 4) (l 3)) (f (l 6) (l 0)))) (l 13)))) (l 7)) (f (l 12) (l 2)))) (f (l 14) (l 9)))))),
(f (f (f (f (l 3) (f (l 9) (l 10))) (f (f (f (l 8) (f (l 6) (f (l 13) (f (l 4) (l 0))))) (l 12)) (l 16))) (l 17)) (f (f (f (l 15) (l 7)) (f (l 2) (l 11))) (f (f (l 14) (l 5)) (l 1)))),
(f (f (f (f (f (l 1) (f (l 7) (l 15))) (l 11)) (f (f (l 3) (f (l 9) (l 14))) (f (f (f (l 13) (l 6)) (f (l 8) (f (l 16) (f (l 10) (f (l 4) (l 12)))))) (l 2)))) (l 17)) (f (l 0) (l 5)))] (by decide +kernel)
def part1664 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part1664 : Found part1664 :=
  batch [
(f (f (f (f (f (l 15) (l 0)) (f (f (l 10) (f (l 6) (l 11))) (l 3))) (f (l 9) (l 16))) (f (l 2) (f (l 13) (l 7)))) (f (f (l 17) (l 8)) (f (f (l 5) (f (l 14) (f (l 1) (l 12)))) (l 4)))),
(f (l 6) (f (f (l 8) (f (l 16) (f (l 3) (f (l 10) (l 4))))) (f (l 12) (f (f (f (f (l 1) (l 13)) (f (l 14) (l 7))) (f (l 17) (f (f (l 11) (l 0)) (l 9)))) (f (l 5) (f (l 2) (l 15))))))),
(f (l 12) (f (f (f (f (f (f (f (l 17) (f (l 7) (l 0))) (f (l 1) (l 13))) (f (f (l 5) (l 11)) (l 3))) (f (l 14) (l 9))) (l 15)) (f (f (l 2) (f (l 4) (l 10))) (f (l 16) (l 8)))) (l 6))),
(f (f (f (l 9) (f (f (l 6) (f (f (f (l 7) (l 11)) (l 3)) (l 14))) (f (f (l 12) (l 8)) (l 1)))) (l 17)) (f (l 15) (f (f (l 0) (f (l 5) (l 13))) (f (f (l 2) (f (l 4) (l 10))) (l 16)))))] (by decide +kernel)
def part1668 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part1668 : Found part1668 :=
  batch [
(f (f (l 17) (f (f (f (l 2) (f (l 16) (l 5))) (f (f (l 9) (l 12)) (f (f (l 6) (l 11)) (f (l 15) (l 1))))) (l 3))) (f (f (l 7) (l 13)) (f (f (f (l 0) (f (l 10) (l 4))) (l 14)) (l 8)))),
(f (f (f (l 10) (f (l 12) (l 6))) (l 2)) (f (l 15) (f (f (f (f (f (f (l 1) (f (l 5) (l 13))) (f (l 16) (f (l 11) (l 4)))) (l 8)) (f (f (l 7) (l 17)) (l 3))) (f (l 9) (l 14))) (l 0)))),
(f (l 8) (f (f (f (f (l 1) (l 7)) (l 17)) (f (f (f (f (l 6) (l 14)) (f (f (l 9) (l 15)) (f (f (l 13) (l 0)) (l 10)))) (l 16)) (f (l 3) (l 5)))) (f (f (l 2) (f (l 12) (l 4))) (l 11)))),
(f (f (f (f (l 9) (f (l 11) (l 1))) (l 6)) (l 15)) (f (f (f (l 5) (l 3)) (f (f (l 17) (f (f (l 8) (f (f (l 0) (f (l 4) (l 10))) (l 14))) (l 12))) (f (f (l 2) (l 7)) (l 16)))) (l 13)))] (by decide +kernel)
def part1672 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1672 : Found part1672 :=
  batch [
(f (f (f (f (f (f (f (f (f (l 0) (f (l 10) (l 4))) (l 7)) (f (l 12) (l 6))) (f (l 2) (l 13))) (l 3)) (f (l 9) (l 16))) (f (l 15) (l 5))) (l 17)) (f (l 8) (f (f (l 1) (l 14)) (l 11)))),
(f (f (l 2) (f (l 4) (l 15))) (f (f (f (f (f (f (l 8) (f (l 14) (l 0))) (f (f (l 12) (l 6)) (f (l 16) (l 3)))) (f (l 1) (l 11))) (f (l 17) (l 7))) (l 9)) (f (l 10) (f (l 13) (l 5))))),
(f (l 6) (f (f (f (f (f (l 8) (l 14)) (f (l 17) (f (f (l 12) (l 4)) (l 1)))) (l 5)) (f (f (f (f (f (l 3) (l 11)) (l 9)) (l 15)) (f (l 7) (f (f (l 13) (l 0)) (l 10)))) (l 2))) (l 16))),
(f (l 11) (f (f (f (f (f (f (l 9) (f (f (f (f (l 14) (l 7)) (f (l 0) (l 4))) (f (l 12) (l 6))) (l 17))) (f (l 15) (l 2))) (f (f (l 8) (f (l 10) (l 1))) (l 13))) (l 16)) (l 3)) (l 5)))] (by decide +kernel)
def part1676 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))))]
theorem ok_part1676 : Found part1676 :=
  batch [
(f (l 13) (f (f (l 7) (f (l 17) (f (f (f (l 2) (f (l 11) (l 5))) (l 14)) (f (f (l 12) (f (l 16) (f (l 8) (f (f (f (l 0) (l 9)) (f (l 4) (l 10))) (l 6))))) (f (l 3) (l 15)))))) (l 1))),
(f (f (f (f (l 1) (l 14)) (f (f (f (l 7) (f (l 16) (f (l 2) (f (l 4) (l 10))))) (f (l 5) (l 12))) (l 9))) (f (f (l 0) (f (l 13) (l 6))) (l 17))) (f (f (l 8) (l 11)) (f (l 3) (l 15)))),
(f (f (f (f (l 5) (l 14)) (f (l 7) (f (f (l 4) (l 10)) (l 1)))) (f (l 12) (l 9))) (f (f (f (f (f (l 0) (l 15)) (l 11)) (f (l 17) (f (f (l 13) (l 3)) (l 6)))) (l 2)) (f (l 8) (l 16)))),
(f (l 10) (f (f (l 9) (f (f (f (f (l 14) (l 5)) (f (f (l 15) (f (f (f (f (f (l 2) (f (l 4) (l 11))) (f (l 8) (l 13))) (l 6)) (f (l 7) (l 12))) (l 16))) (l 17))) (l 3)) (l 0))) (l 1)))] (by decide +kernel)
def cert083 := ((part1660 ++ part1664) ++ (part1668 ++ (part1672 ++ part1676)))
theorem ok_cert083 : Found cert083 := (Six.append (Six.append ok_part1660 ok_part1664) (Six.append ok_part1668 (Six.append ok_part1672 ok_part1676)))
end Six
