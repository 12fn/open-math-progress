import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1900 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10)))))) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10)))))) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part1900 : Found part1900 :=
  batch [
(f (f (f (l 10) (f (f (l 3) (f (l 9) (l 13))) (f (f (l 8) (f (l 11) (l 1))) (f (l 14) (l 5))))) (f (f (f (l 16) (l 7)) (f (l 0) (f (l 4) (l 12)))) (l 15))) (f (l 2) (f (l 17) (l 6)))),
(f (f (l 5) (l 13)) (f (f (f (f (l 1) (f (f (l 7) (f (l 12) (l 3))) (f (f (l 14) (f (l 16) (f (f (l 6) (l 11)) (l 0)))) (l 10)))) (f (l 8) (f (l 17) (l 2)))) (f (l 15) (l 9))) (l 4))),
(f (f (l 6) (f (f (f (f (f (l 17) (f (l 5) (l 1))) (f (f (f (l 15) (l 2)) (f (l 12) (l 7))) (l 14))) (l 9)) (f (l 16) (l 10))) (f (l 11) (l 0)))) (f (f (l 3) (l 4)) (f (l 13) (l 8)))),
(f (l 5) (f (f (l 14) (f (f (f (f (f (l 7) (l 1)) (f (f (f (f (l 3) (l 12)) (f (l 15) (l 8))) (l 4)) (f (l 9) (l 13)))) (f (l 10) (f (l 16) (l 2)))) (l 17)) (l 11))) (f (l 0) (l 6))))] (by decide +kernel)
def part1904 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10)))))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10)))))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10)))))) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1904 : Found part1904 :=
  batch [
(f (l 2) (f (f (f (f (f (f (l 1) (l 15)) (f (l 10) (l 12))) (l 5)) (l 13)) (f (l 7) (l 16))) (f (f (f (l 6) (f (l 17) (f (f (l 14) (f (l 4) (f (l 9) (l 0)))) (l 11)))) (l 3)) (l 8)))),
(f (f (l 9) (f (f (f (f (f (l 11) (f (l 2) (f (l 14) (l 6)))) (f (l 7) (l 0))) (l 17)) (f (l 15) (l 10))) (l 1))) (f (f (f (l 4) (f (l 5) (l 13))) (l 16)) (f (l 12) (f (l 3) (l 8))))),
(f (l 8) (f (f (f (f (l 10) (f (l 13) (f (l 17) (f (f (l 5) (l 3)) (l 4))))) (l 14)) (l 16)) (f (f (l 2) (f (l 7) (f (f (f (l 9) (f (l 11) (l 0))) (l 15)) (f (l 6) (l 12))))) (l 1)))),
(f (l 17) (f (f (f (f (f (f (l 14) (f (l 6) (l 3))) (f (f (l 16) (l 5)) (f (l 8) (l 11)))) (l 9)) (f (l 10) (f (l 1) (l 15)))) (f (f (f (l 7) (l 12)) (l 0)) (l 13))) (f (l 4) (l 2))))] (by decide +kernel)
def part1908 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10)))))) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10)))))) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10)))))) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1908 : Found part1908 :=
  batch [
(f (f (l 6) (l 12)) (f (f (f (l 14) (f (l 5) (l 11))) (f (l 17) (f (f (f (f (f (f (l 16) (f (l 2) (l 4))) (l 9)) (f (f (l 0) (l 13)) (l 7))) (l 8)) (f (l 3) (l 10))) (l 15)))) (l 1))),
(f (l 14) (f (f (f (l 10) (f (f (f (l 2) (l 17)) (f (f (f (f (l 6) (l 1)) (l 15)) (f (l 4) (l 13))) (l 16))) (f (l 3) (f (l 12) (l 9))))) (f (f (f (l 11) (l 5)) (l 0)) (l 8))) (l 7))),
(f (l 15) (f (l 1) (f (f (f (l 16) (f (f (l 9) (f (l 7) (f (l 0) (l 11)))) (l 12))) (f (l 13) (l 3))) (f (f (f (l 17) (f (f (f (l 5) (l 2)) (l 4)) (f (l 6) (l 14)))) (l 10)) (l 8))))),
(f (f (f (f (l 2) (l 4)) (l 6)) (l 9)) (f (f (f (l 1) (f (l 8) (l 11))) (f (l 17) (f (f (f (l 16) (f (f (l 3) (f (l 12) (l 5))) (l 13))) (f (l 15) (f (l 0) (l 7)))) (l 10)))) (l 14)))] (by decide +kernel)
def part1912 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part1912 : Found part1912 :=
  batch [
(f (l 7) (f (f (f (l 16) (f (f (f (f (l 17) (f (f (f (f (l 3) (f (l 6) (l 12))) (l 15)) (l 5)) (l 13))) (l 9)) (f (l 8) (l 1))) (f (l 10) (l 2)))) (f (l 11) (l 4))) (f (l 14) (l 0)))),
(f (f (f (f (f (l 7) (l 12)) (l 2)) (f (l 4) (l 16))) (f (f (f (f (f (f (l 8) (l 1)) (f (l 5) (l 13))) (f (l 11) (l 6))) (f (l 17) (l 3))) (l 15)) (l 10))) (f (f (l 14) (l 0)) (l 9))),
(f (f (f (f (f (l 2) (f (l 7) (l 12))) (f (l 10) (l 16))) (f (l 8) (l 14))) (f (l 17) (l 1))) (f (f (l 9) (f (f (f (f (l 0) (f (l 4) (l 15))) (l 6)) (f (l 11) (l 5))) (l 13))) (l 3))),
(f (l 11) (f (f (l 3) (f (f (f (l 13) (f (l 17) (f (l 7) (l 0)))) (f (f (f (l 6) (f (f (l 15) (f (l 4) (l 2))) (l 10))) (f (l 12) (l 8))) (f (l 1) (f (l 16) (l 9))))) (l 14))) (l 5)))] (by decide +kernel)
def part1916 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1916 : Found part1916 :=
  batch [
(f (l 17) (f (f (f (f (f (l 3) (l 8)) (f (f (f (l 10) (l 16)) (l 2)) (f (f (f (l 14) (l 4)) (f (f (l 11) (l 0)) (l 5))) (l 13)))) (l 9)) (f (l 6) (l 15))) (f (l 1) (f (l 12) (l 7))))),
(f (l 14) (f (f (l 0) (f (f (f (l 7) (l 12)) (f (l 16) (f (l 3) (l 4)))) (f (f (f (f (l 8) (f (l 17) (l 1))) (f (f (l 6) (f (f (l 2) (l 13)) (l 11))) (l 10))) (l 15)) (l 9)))) (l 5))),
(f (f (f (l 10) (l 13)) (f (f (l 9) (f (f (l 16) (f (f (l 6) (l 12)) (f (f (l 11) (l 7)) (l 0)))) (f (l 17) (l 3)))) (l 8))) (f (f (l 15) (f (l 2) (l 4))) (f (l 1) (f (l 14) (l 5))))),
(f (l 5) (f (f (l 2) (f (f (f (f (l 16) (l 9)) (f (l 8) (f (f (f (f (l 3) (f (l 12) (l 6))) (f (f (l 4) (l 13)) (l 0))) (l 11)) (l 10)))) (l 15)) (f (f (l 7) (l 1)) (l 14)))) (l 17)))] (by decide +kernel)
def cert095 := ((part1900 ++ part1904) ++ (part1908 ++ (part1912 ++ part1916)))
theorem ok_cert095 : Found cert095 := (Six.append (Six.append ok_part1900 ok_part1904) (Six.append ok_part1908 (Six.append ok_part1912 ok_part1916)))
end Six
