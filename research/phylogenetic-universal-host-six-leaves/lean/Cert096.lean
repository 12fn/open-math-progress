import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1920 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part1920 : Found part1920 :=
  batch [
(f (l 9) (f (f (f (f (l 1) (l 16)) (f (f (f (l 0) (f (l 7) (l 17))) (f (l 10) (f (l 2) (f (l 11) (l 6))))) (f (l 15) (l 8)))) (f (f (l 3) (f (l 12) (l 5))) (f (l 14) (l 4)))) (l 13))),
(f (f (f (f (l 10) (f (f (f (l 6) (f (l 13) (l 0))) (l 11)) (l 4))) (f (l 8) (l 16))) (l 9)) (f (l 2) (f (f (f (f (l 3) (f (l 7) (l 14))) (f (l 12) (f (l 15) (l 5)))) (l 17)) (l 1)))),
(f (f (l 4) (l 13)) (f (l 2) (f (f (f (f (l 17) (l 9)) (f (l 8) (f (f (l 10) (f (l 1) (l 12))) (f (l 14) (f (f (l 3) (f (l 11) (l 7))) (l 5)))))) (f (l 0) (f (l 6) (l 16)))) (l 15)))),
(f (l 7) (f (f (l 14) (f (f (f (l 9) (l 13)) (f (l 17) (f (f (l 6) (l 3)) (l 4)))) (f (f (f (f (l 12) (l 5)) (f (l 15) (l 1))) (f (f (l 10) (f (l 16) (l 0))) (l 11))) (l 8)))) (l 2)))] (by decide +kernel)
def part1924 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part1924 : Found part1924 :=
  batch [
(f (f (l 9) (l 13)) (f (f (f (l 15) (f (l 10) (l 2))) (f (f (f (f (l 1) (f (l 11) (l 5))) (f (l 7) (l 14))) (f (l 12) (l 0))) (l 16))) (f (f (f (l 3) (l 8)) (f (l 17) (l 4))) (l 6)))),
(f (f (f (f (f (f (l 15) (f (f (l 5) (l 11)) (l 4))) (l 13)) (l 7)) (f (f (l 16) (l 9)) (l 3))) (l 8)) (f (l 1) (f (f (l 6) (f (f (f (l 12) (l 0)) (l 10)) (l 17))) (f (l 14) (l 2))))),
(f (f (f (l 14) (f (f (f (l 16) (f (l 8) (l 3))) (f (l 13) (f (l 9) (f (l 15) (f (f (l 5) (l 12)) (l 1)))))) (f (l 2) (l 7)))) (f (l 17) (l 6))) (f (f (l 0) (f (l 4) (l 11))) (l 10))),
(f (f (f (f (l 6) (f (f (l 13) (l 8)) (f (l 16) (f (l 0) (f (l 4) (l 11)))))) (f (f (l 5) (l 14)) (l 2))) (f (l 9) (l 3))) (f (f (f (l 12) (f (l 1) (l 15))) (l 10)) (f (l 17) (l 7))))] (by decide +kernel)
def part1928 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10))))) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1928 : Found part1928 :=
  batch [
(f (f (l 13) (l 10)) (f (f (l 4) (l 2)) (f (f (f (f (f (l 9) (f (f (l 16) (f (l 0) (f (l 12) (l 5)))) (f (l 14) (f (l 3) (l 8))))) (f (l 1) (l 7))) (l 15)) (f (l 17) (l 6))) (l 11)))),
(f (f (f (f (f (l 8) (l 15)) (f (f (l 17) (f (f (l 4) (f (l 1) (l 6))) (l 13))) (l 10))) (f (l 2) (f (l 11) (l 9)))) (f (f (l 14) (f (l 3) (l 5))) (l 12))) (f (f (l 0) (l 16)) (l 7))),
(f (l 5) (f (f (l 0) (f (f (f (l 9) (f (f (l 1) (f (f (l 10) (f (l 14) (l 2))) (f (l 16) (f (l 4) (f (l 11) (l 6)))))) (l 7))) (f (f (f (l 3) (l 15)) (l 8)) (l 13))) (l 17))) (l 12))),
(f (l 15) (f (l 10) (f (f (f (f (f (f (l 3) (f (l 7) (l 16))) (f (f (f (f (f (f (l 4) (l 11)) (l 0)) (l 9)) (l 13)) (l 17)) (l 6))) (l 2)) (f (l 14) (l 8))) (f (l 12) (l 5))) (l 1))))] (by decide +kernel)
def part1932 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1932 : Found part1932 :=
  batch [
(f (f (l 10) (l 13)) (f (f (f (f (l 2) (l 11)) (l 6)) (f (f (l 1) (f (f (f (f (f (l 12) (f (f (l 4) (l 14)) (l 3))) (l 8)) (l 17)) (l 7)) (f (l 15) (l 9)))) (f (l 16) (l 5)))) (l 0))),
(f (l 11) (f (f (l 1) (f (f (f (f (f (l 10) (l 2)) (f (f (f (f (l 13) (f (f (l 12) (l 3)) (l 17))) (l 9)) (l 6)) (f (l 15) (l 8)))) (l 16)) (f (l 0) (l 5))) (f (l 7) (l 14)))) (l 4))),
(f (f (l 7) (f (l 13) (f (f (l 17) (f (f (f (f (l 12) (l 3)) (l 8)) (f (l 0) (l 15))) (f (f (l 10) (l 14)) (l 1)))) (l 2)))) (f (f (f (f (l 11) (l 9)) (l 4)) (f (l 5) (l 16))) (l 6))),
(f (f (f (l 8) (l 11)) (f (l 2) (f (l 14) (l 6)))) (f (f (f (f (f (f (f (l 13) (f (f (l 5) (l 0)) (l 4))) (l 16)) (l 9)) (l 15)) (f (l 7) (l 17))) (l 3)) (f (f (l 10) (l 12)) (l 1))))] (by decide +kernel)
def part1936 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1936 : Found part1936 :=
  batch [
(f (l 5) (f (f (f (f (l 10) (f (f (l 15) (l 8)) (f (f (f (l 7) (f (l 0) (l 13))) (f (f (l 1) (f (l 9) (l 16))) (f (l 12) (l 6)))) (l 2)))) (l 14)) (f (f (l 4) (l 17)) (l 3))) (l 11))),
(f (f (f (f (f (l 4) (f (l 14) (l 8))) (f (l 6) (l 11))) (l 17)) (f (l 15) (l 3))) (f (f (f (f (l 13) (l 2)) (l 9)) (f (f (l 7) (f (l 12) (f (l 0) (l 16)))) (l 5))) (f (l 1) (l 10)))),
(f (f (f (l 9) (l 12)) (l 3)) (f (f (l 5) (f (f (l 14) (l 0)) (l 6))) (f (f (f (f (f (f (f (l 11) (l 7)) (f (l 1) (l 17))) (l 4)) (l 13)) (f (l 10) (l 2))) (f (l 8) (l 15))) (l 16)))),
(f (f (f (f (f (f (f (l 10) (f (l 13) (f (f (l 2) (f (l 5) (l 12))) (f (l 15) (l 6))))) (l 17)) (l 1)) (l 8)) (l 16)) (f (l 3) (f (l 7) (l 11)))) (f (f (l 9) (l 0)) (f (l 4) (l 14))))] (by decide +kernel)
def cert096 := ((part1920 ++ part1924) ++ (part1928 ++ (part1932 ++ part1936)))
theorem ok_cert096 : Found cert096 := (Six.append (Six.append ok_part1920 ok_part1924) (Six.append ok_part1928 (Six.append ok_part1932 ok_part1936)))
end Six
