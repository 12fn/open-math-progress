import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1680 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part1680 : Found part1680 :=
  batch [
(f (l 5) (f (f (f (f (f (l 16) (f (l 0) (l 6))) (f (l 7) (f (l 3) (l 15)))) (f (f (l 17) (f (f (l 14) (f (f (f (l 11) (f (l 2) (l 12))) (l 8)) (l 4))) (l 13))) (l 9))) (l 1)) (l 10))),
(f (l 6) (f (f (f (l 8) (f (f (l 12) (l 2)) (l 10))) (l 14)) (f (f (l 17) (l 9)) (f (f (l 1) (f (f (f (l 11) (l 5)) (f (l 7) (f (l 3) (l 13)))) (f (l 16) (f (l 4) (l 0))))) (l 15))))),
(f (l 14) (f (l 2) (f (f (f (f (f (f (f (l 3) (l 12)) (l 6)) (l 11)) (l 16)) (f (l 15) (f (l 4) (l 1)))) (f (l 7) (f (l 5) (f (f (l 9) (f (f (l 13) (l 0)) (l 10))) (l 17))))) (l 8)))),
(f (f (f (f (l 15) (f (f (l 16) (f (f (l 9) (f (f (l 0) (f (l 11) (l 4))) (l 14))) (l 13))) (l 6))) (l 8)) (f (f (l 5) (l 10)) (l 3))) (f (f (l 7) (f (l 12) (l 1))) (f (l 2) (l 17))))] (by decide +kernel)
def part1684 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1684 : Found part1684 :=
  batch [
(f (f (l 15) (l 8)) (f (f (f (f (f (l 1) (l 16)) (f (f (l 6) (f (l 14) (f (f (f (l 10) (l 5)) (l 3)) (l 7)))) (l 17))) (f (f (l 9) (l 13)) (l 2))) (l 4)) (f (l 11) (f (l 0) (l 12))))),
(f (f (f (l 17) (l 9)) (l 3)) (f (f (f (l 10) (f (l 0) (l 11))) (f (l 14) (f (l 1) (l 5)))) (f (f (f (f (l 15) (f (f (l 13) (l 4)) (l 12))) (f (l 8) (l 16))) (l 6)) (f (l 7) (l 2))))),
(f (f (l 16) (l 5)) (f (f (f (f (f (f (l 4) (l 14)) (f (f (f (l 12) (l 1)) (l 10)) (l 7))) (f (l 13) (l 9))) (l 17)) (f (f (l 8) (f (l 11) (l 3))) (f (l 0) (f (l 15) (l 6))))) (l 2))),
(f (f (f (f (l 14) (f (l 10) (l 6))) (l 5)) (f (l 12) (l 8))) (f (f (f (f (l 15) (l 1)) (l 9)) (f (f (f (l 16) (l 3)) (f (l 7) (l 11))) (f (f (l 4) (l 0)) (l 13)))) (f (l 2) (l 17))))] (by decide +kernel)
def part1688 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part1688 : Found part1688 :=
  batch [
(f (l 4) (f (f (f (l 16) (f (f (f (f (f (f (l 14) (l 7)) (f (l 2) (l 10))) (f (l 12) (l 5))) (f (l 8) (l 17))) (f (l 9) (f (l 13) (l 3)))) (f (l 6) (f (l 15) (l 1))))) (l 11)) (l 0))),
(f (l 1) (f (f (l 11) (f (f (f (f (l 2) (l 12)) (l 6)) (l 17)) (f (f (f (f (l 13) (l 5)) (f (f (l 16) (f (l 10) (l 0))) (l 8))) (f (f (l 7) (l 14)) (l 3))) (l 9)))) (f (l 15) (l 4)))),
(f (l 4) (f (f (l 2) (f (f (f (f (f (l 9) (f (l 0) (l 15))) (f (f (l 16) (f (l 10) (f (l 5) (l 12)))) (f (l 1) (l 13)))) (l 7)) (l 8)) (f (f (l 6) (l 14)) (f (l 11) (l 3))))) (l 17))),
(f (f (f (l 2) (l 7)) (l 14)) (f (f (f (f (l 15) (f (f (l 4) (f (l 1) (f (l 11) (l 6)))) (l 9))) (f (l 3) (l 12))) (l 17)) (f (l 13) (f (f (f (l 16) (f (l 0) (l 10))) (l 5)) (l 8)))))] (by decide +kernel)
def part1692 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1692 : Found part1692 :=
  batch [
(f (f (f (l 3) (f (f (f (l 17) (l 7)) (f (f (f (l 6) (l 13)) (f (l 5) (l 10))) (f (f (l 12) (l 9)) (l 2)))) (l 16))) (f (f (l 8) (l 0)) (l 15))) (f (l 1) (f (f (l 4) (l 14)) (l 11)))),
(f (f (l 5) (f (l 6) (f (f (l 1) (l 12)) (l 11)))) (f (f (f (f (f (f (f (l 4) (l 0)) (f (l 13) (f (f (l 2) (f (l 10) (l 9))) (l 15)))) (l 7)) (l 8)) (l 16)) (f (l 3) (l 14))) (l 17))),
(f (l 3) (f (f (f (f (f (f (l 6) (l 15)) (f (l 0) (l 11))) (l 12)) (l 5)) (f (f (f (f (l 7) (f (l 13) (f (f (l 10) (l 2)) (l 14)))) (f (l 17) (l 9))) (l 16)) (f (l 8) (l 1)))) (l 4))),
(f (f (f (l 13) (f (f (l 6) (l 11)) (l 2))) (l 17)) (f (f (l 8) (f (f (f (f (l 4) (l 12)) (f (l 3) (f (l 10) (l 7)))) (l 16)) (f (l 14) (f (l 9) (l 1))))) (f (l 0) (f (l 15) (l 5)))))] (by decide +kernel)
def part1696 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1696 : Found part1696 :=
  batch [
(f (f (l 3) (f (l 7) (l 12))) (f (f (l 5) (f (l 13) (f (f (l 1) (l 10)) (l 9)))) (f (f (f (l 8) (l 17)) (f (f (l 15) (f (l 0) (l 4))) (f (l 11) (f (l 14) (l 6))))) (f (l 16) (l 2))))),
(f (f (f (l 15) (f (l 9) (l 0))) (f (l 5) (l 11))) (f (f (l 3) (f (f (f (f (f (f (f (l 10) (f (l 17) (l 2))) (l 13)) (f (l 8) (l 14))) (l 16)) (l 6)) (l 7)) (l 1))) (f (l 12) (l 4)))),
(f (f (l 11) (f (f (l 9) (f (f (f (f (l 3) (f (l 10) (l 5))) (f (l 16) (l 8))) (f (l 13) (l 6))) (f (l 15) (l 7)))) (l 12))) (f (f (l 14) (f (f (l 4) (l 0)) (l 2))) (f (l 1) (l 17)))),
(f (f (f (l 16) (l 1)) (f (l 10) (l 6))) (f (f (f (l 2) (f (l 5) (l 17))) (l 13)) (f (f (l 7) (f (l 9) (f (f (l 11) (f (l 15) (l 0))) (f (f (f (l 14) (l 4)) (l 12)) (l 3))))) (l 8))))] (by decide +kernel)
def cert084 := ((part1680 ++ part1684) ++ (part1688 ++ (part1692 ++ part1696)))
theorem ok_cert084 : Found cert084 := (Six.append (Six.append ok_part1680 ok_part1684) (Six.append ok_part1688 (Six.append ok_part1692 ok_part1696)))
end Six
