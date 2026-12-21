import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1760 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part1760 : Found part1760 :=
  batch [
(f (f (f (f (l 8) (l 0)) (f (f (f (l 4) (l 15)) (f (l 7) (f (f (f (l 3) (l 17)) (l 11)) (l 12)))) (l 9))) (l 14)) (f (f (f (l 1) (f (l 10) (l 6))) (l 16)) (f (l 2) (f (l 5) (l 13))))),
(f (l 10) (f (f (l 0) (l 14)) (f (f (f (f (f (f (l 7) (l 15)) (f (f (l 4) (f (l 5) (f (l 17) (f (f (l 13) (l 1)) (l 11))))) (l 8))) (f (l 2) (l 16))) (l 9)) (f (l 3) (l 12))) (l 6)))),
(f (f (f (l 3) (f (l 8) (l 10))) (l 17)) (f (f (f (f (l 12) (l 0)) (f (f (l 16) (f (f (f (l 14) (f (l 1) (f (l 11) (l 5)))) (f (l 13) (l 9))) (f (l 2) (l 6)))) (l 15))) (l 7)) (l 4))),
(f (l 2) (f (l 10) (f (f (l 15) (l 4)) (f (f (f (f (f (l 1) (f (l 14) (l 7))) (f (f (f (l 6) (f (l 11) (f (l 0) (l 13)))) (f (f (l 16) (l 5)) (l 3))) (l 9))) (l 17)) (l 12)) (l 8)))))] (by decide +kernel)
def part1764 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1764 : Found part1764 :=
  batch [
(f (f (f (f (f (f (f (l 15) (f (l 10) (l 3))) (l 13)) (l 5)) (f (f (l 1) (l 8)) (l 16))) (l 7)) (f (f (f (f (l 2) (l 11)) (l 6)) (f (l 14) (l 4))) (l 17))) (f (l 9) (f (l 12) (l 0)))),
(f (f (f (f (l 2) (f (l 4) (l 14))) (l 12)) (f (f (l 1) (l 7)) (l 17))) (f (f (f (f (f (l 6) (f (l 11) (l 3))) (f (l 5) (l 13))) (f (l 8) (f (l 10) (l 0)))) (f (l 9) (l 16))) (l 15))),
(f (l 11) (f (f (l 6) (f (f (f (f (l 8) (l 14)) (f (f (f (l 3) (f (f (l 13) (l 4)) (l 12))) (f (l 17) (f (l 1) (f (l 10) (l 9))))) (l 7))) (l 16)) (f (l 15) (f (l 5) (l 0))))) (l 2))),
(f (f (l 10) (l 0)) (f (f (l 4) (f (f (f (f (f (f (l 9) (f (l 12) (f (l 3) (l 14)))) (f (f (l 15) (l 1)) (l 6))) (f (l 7) (f (l 11) (l 2)))) (l 17)) (l 13)) (l 8))) (f (l 5) (l 16))))] (by decide +kernel)
def part1768 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))))]
theorem ok_part1768 : Found part1768 :=
  batch [
(f (f (l 8) (l 13)) (f (f (f (f (f (l 15) (l 1)) (l 7)) (f (f (l 5) (l 12)) (l 3))) (l 11)) (f (f (f (l 9) (l 17)) (f (f (f (l 16) (l 6)) (f (f (l 10) (l 0)) (l 14))) (l 4))) (l 2)))),
(f (f (l 15) (l 2)) (f (f (f (l 11) (f (l 16) (l 4))) (f (f (l 9) (f (f (f (l 13) (f (f (l 14) (l 6)) (l 3))) (f (f (f (l 1) (l 17)) (l 10)) (l 7))) (l 0))) (l 8))) (f (l 12) (l 5)))),
(f (f (f (f (f (f (l 14) (f (l 2) (f (l 10) (l 6)))) (f (f (f (l 13) (l 5)) (l 3)) (l 17))) (l 9)) (l 7)) (l 8)) (f (f (f (l 0) (l 15)) (f (l 11) (l 4))) (f (l 16) (f (l 12) (l 1))))),
(f (f (l 15) (f (f (f (l 17) (f (f (f (f (l 1) (l 12)) (l 6)) (f (f (f (l 3) (f (l 10) (f (l 9) (l 11)))) (l 13)) (l 7))) (l 16))) (f (f (l 14) (l 5)) (l 2))) (l 8))) (f (l 0) (l 4)))] (by decide +kernel)
def part1772 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part1772 : Found part1772 :=
  batch [
(f (l 1) (f (f (f (f (l 7) (l 16)) (f (l 2) (f (l 5) (l 12)))) (f (f (l 17) (f (f (l 3) (f (f (f (l 15) (l 4)) (f (f (l 10) (f (l 11) (l 0))) (l 9))) (l 13))) (l 6))) (l 14))) (l 8))),
(f (f (f (f (l 10) (l 4)) (f (l 6) (f (l 14) (l 2)))) (f (l 1) (f (l 9) (l 16)))) (f (f (f (f (f (f (l 7) (l 13)) (f (l 3) (l 11))) (l 12)) (f (l 5) (l 0))) (f (l 17) (l 8))) (l 15))),
(f (f (l 8) (l 13)) (f (f (f (l 2) (f (l 11) (l 6))) (f (l 9) (f (f (l 15) (f (f (l 17) (l 4)) (f (f (f (f (l 10) (l 7)) (l 3)) (l 14)) (l 12)))) (f (l 16) (l 1))))) (f (l 0) (l 5)))),
(f (l 1) (f (f (f (f (l 8) (l 17)) (f (f (l 16) (f (l 6) (f (f (l 9) (l 0)) (f (f (l 15) (f (f (l 5) (l 3)) (l 4))) (l 13))))) (l 2))) (f (f (l 10) (f (l 11) (l 7))) (l 14))) (l 12)))] (by decide +kernel)
def part1776 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1776 : Found part1776 :=
  batch [
(f (l 12) (f (f (f (f (l 6) (f (l 11) (l 2))) (f (l 1) (l 13))) (f (f (l 0) (l 17)) (f (f (l 14) (f (l 8) (f (l 16) (f (l 9) (f (f (l 3) (f (l 10) (l 5))) (l 7)))))) (l 15)))) (l 4))),
(f (f (l 1) (f (l 8) (l 16))) (f (f (f (f (f (l 2) (l 7)) (f (f (l 10) (f (l 5) (l 12))) (l 14))) (f (l 9) (l 17))) (l 15)) (f (f (f (l 3) (f (l 6) (l 11))) (f (l 13) (l 4))) (l 0)))),
(f (f (f (l 10) (l 9)) (f (l 14) (l 4))) (f (f (f (f (l 2) (l 6)) (f (l 15) (f (f (l 17) (f (f (l 3) (f (l 5) (l 12))) (l 8))) (f (l 0) (l 13))))) (f (l 16) (l 7))) (f (l 1) (l 11)))),
(f (l 4) (f (l 11) (f (f (f (f (l 15) (f (f (f (l 16) (f (l 10) (f (l 12) (l 5)))) (f (f (l 2) (l 13)) (l 6))) (l 8))) (f (l 1) (f (l 17) (l 9)))) (l 0)) (f (l 7) (f (l 14) (l 3))))))] (by decide +kernel)
def cert088 := ((part1760 ++ part1764) ++ (part1768 ++ (part1772 ++ part1776)))
theorem ok_cert088 : Found cert088 := (Six.append (Six.append ok_part1760 ok_part1764) (Six.append ok_part1768 (Six.append ok_part1772 ok_part1776)))
end Six
