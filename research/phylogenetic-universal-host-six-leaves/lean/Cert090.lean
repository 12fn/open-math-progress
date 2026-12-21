import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1800 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1800 : Found part1800 :=
  batch [
(f (f (l 17) (l 6)) (f (f (f (f (l 3) (f (l 11) (l 5))) (f (f (f (l 15) (l 8)) (l 2)) (f (f (l 16) (l 9)) (f (f (l 1) (l 14)) (l 12))))) (l 13)) (f (f (f (l 4) (l 10)) (l 0)) (l 7)))),
(f (l 11) (f (l 2) (f (f (l 8) (f (f (l 5) (f (l 15) (f (f (l 6) (l 0)) (f (f (f (l 1) (l 9)) (f (l 13) (f (f (f (l 3) (f (l 4) (l 12))) (l 14)) (l 7)))) (l 16))))) (l 17))) (l 10)))),
(f (f (f (f (l 15) (f (l 2) (f (l 11) (l 4)))) (l 9)) (f (l 1) (f (l 6) (l 16)))) (f (f (f (l 13) (l 0)) (f (f (f (l 14) (f (f (l 10) (f (l 12) (l 3))) (l 8))) (l 5)) (l 17))) (l 7))),
(f (l 12) (f (f (l 6) (f (l 10) (l 3))) (f (f (l 17) (f (f (f (l 2) (l 8)) (l 11)) (f (f (f (f (f (l 0) (f (l 14) (l 4))) (l 13)) (f (l 16) (l 5))) (f (l 15) (l 9))) (l 7)))) (l 1))))] (by decide +kernel)
def part1804 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1804 : Found part1804 :=
  batch [
(f (f (l 11) (f (l 2) (f (l 4) (l 16)))) (f (f (l 13) (f (l 14) (f (l 3) (l 5)))) (f (l 8) (f (f (f (f (f (l 6) (l 15)) (f (l 0) (l 10))) (l 12)) (f (l 1) (f (l 9) (l 17)))) (l 7))))),
(f (f (f (l 1) (f (l 15) (f (l 9) (f (f (f (l 4) (l 16)) (f (l 6) (f (l 3) (l 10)))) (l 12))))) (f (f (f (l 14) (l 2)) (f (l 11) (l 5))) (f (l 13) (l 8)))) (f (l 7) (f (l 17) (l 0)))),
(f (l 2) (f (f (l 10) (f (l 5) (f (f (f (l 1) (f (l 9) (l 15))) (f (f (l 17) (f (l 14) (f (f (f (f (l 11) (f (l 0) (l 16))) (f (l 6) (l 12))) (l 8)) (l 3)))) (l 7))) (l 4)))) (l 13))),
(f (l 16) (f (f (f (l 1) (l 7)) (f (f (f (f (f (l 5) (f (l 15) (f (f (l 4) (l 11)) (l 3)))) (l 8)) (l 14)) (f (l 6) (l 0))) (l 17))) (f (f (l 10) (f (l 13) (l 2))) (f (l 9) (l 12)))))] (by decide +kernel)
def part1808 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1808 : Found part1808 :=
  batch [
(f (f (l 8) (f (l 9) (f (l 16) (f (f (f (l 4) (f (f (l 6) (l 11)) (f (l 15) (l 2)))) (l 12)) (l 17))))) (f (l 0) (f (l 1) (f (f (l 5) (f (f (l 3) (f (l 7) (l 10))) (l 14))) (l 13))))),
(f (f (l 5) (l 14)) (f (f (f (f (f (l 0) (f (l 8) (l 16))) (f (f (l 6) (f (f (f (l 7) (f (f (l 10) (l 4)) (l 2))) (l 15)) (l 12))) (l 9))) (l 17)) (f (f (l 13) (l 3)) (l 11))) (l 1))),
(f (f (l 6) (f (l 5) (f (f (l 14) (f (f (l 9) (f (l 2) (l 10))) (l 15))) (l 13)))) (f (l 0) (f (f (f (l 3) (l 16)) (l 8)) (f (f (l 17) (l 7)) (f (f (l 1) (f (l 11) (l 4))) (l 12)))))),
(f (l 7) (f (l 17) (f (f (f (f (f (l 12) (f (l 13) (l 8))) (f (l 14) (f (f (l 11) (l 5)) (l 1)))) (l 3)) (l 2)) (f (f (l 16) (l 9)) (f (f (l 6) (f (l 10) (f (l 0) (l 15)))) (l 4))))))] (by decide +kernel)
def part1812 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part1812 : Found part1812 :=
  batch [
(f (l 10) (f (f (l 1) (f (f (l 8) (f (l 3) (f (f (f (l 6) (f (f (l 11) (f (l 13) (l 0))) (f (l 9) (l 15)))) (f (l 16) (l 7))) (l 14)))) (f (f (l 5) (l 17)) (f (l 2) (l 12))))) (l 4))),
(f (l 17) (f (f (f (f (l 12) (f (f (l 13) (l 5)) (l 1))) (f (l 3) (l 10))) (f (l 9) (f (f (f (f (f (f (l 7) (l 14)) (f (l 2) (l 4))) (l 11)) (l 6)) (f (l 8) (l 16))) (l 15)))) (l 0))),
(f (l 6) (f (f (l 1) (f (f (f (f (l 3) (f (l 4) (l 14))) (l 12)) (f (f (f (f (l 17) (f (f (l 10) (l 5)) (l 0))) (f (f (l 7) (l 15)) (f (l 13) (l 2)))) (l 9)) (l 8))) (l 16))) (l 11))),
(f (f (l 11) (f (f (l 14) (l 4)) (l 2))) (f (f (f (l 17) (l 0)) (f (l 5) (l 12))) (f (f (f (f (f (l 10) (f (l 16) (l 3))) (f (f (l 6) (f (l 15) (l 1))) (l 13))) (l 9)) (l 7)) (l 8))))] (by decide +kernel)
def part1816 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part1816 : Found part1816 :=
  batch [
(f (f (l 11) (f (f (l 1) (l 17)) (l 6))) (f (f (f (l 9) (l 15)) (l 12)) (f (f (f (f (l 2) (l 14)) (f (f (f (l 5) (f (f (l 13) (l 3)) (l 16))) (f (l 4) (l 0))) (l 10))) (l 8)) (l 7)))),
(f (f (l 7) (f (l 11) (f (f (l 5) (l 14)) (l 1)))) (f (f (l 8) (f (l 17) (l 3))) (f (f (f (f (f (f (l 10) (f (l 13) (l 0))) (l 12)) (l 6)) (l 16)) (f (l 15) (f (l 4) (l 2)))) (l 9)))),
(f (f (l 0) (f (l 17) (l 8))) (f (f (f (l 2) (f (l 13) (l 7))) (f (f (l 15) (l 4)) (l 10))) (f (f (l 6) (f (f (l 16) (f (l 9) (f (f (l 11) (l 5)) (l 3)))) (l 12))) (f (l 1) (l 14))))),
(f (f (f (l 7) (l 3)) (f (f (l 14) (l 4)) (l 11))) (f (f (l 0) (f (f (f (f (l 15) (l 1)) (l 8)) (f (f (f (f (l 12) (l 2)) (l 10)) (f (l 6) (l 13))) (f (l 5) (l 16)))) (l 17))) (l 9)))] (by decide +kernel)
def cert090 := ((part1800 ++ part1804) ++ (part1808 ++ (part1812 ++ part1816)))
theorem ok_cert090 : Found cert090 := (Six.append (Six.append ok_part1800 ok_part1804) (Six.append ok_part1808 (Six.append ok_part1812 ok_part1816)))
end Six
