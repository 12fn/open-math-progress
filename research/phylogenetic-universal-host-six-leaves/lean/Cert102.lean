import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part2040 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part2040 : Found part2040 :=
  batch [
(f (l 16) (f (f (l 6) (f (f (f (l 7) (f (f (f (f (l 5) (f (l 1) (l 17))) (f (l 9) (l 12))) (l 10)) (f (l 4) (l 13)))) (f (l 3) (l 14))) (f (f (l 8) (l 15)) (f (l 11) (l 2))))) (l 0))),
(f (f (f (f (l 7) (f (l 2) (l 14))) (f (f (l 9) (l 13)) (f (l 16) (l 4)))) (f (l 3) (f (l 10) (l 8)))) (f (f (f (l 15) (f (f (l 11) (l 0)) (l 6))) (f (l 1) (f (l 12) (l 5)))) (l 17))),
(f (f (f (f (l 2) (l 8)) (f (f (f (f (l 16) (f (l 10) (f (l 11) (l 5)))) (f (l 13) (l 6))) (l 14)) (l 3))) (l 15)) (f (f (f (l 1) (f (l 17) (l 7))) (l 0)) (f (f (l 4) (l 12)) (l 9)))),
(f (f (f (l 15) (f (l 9) (f (l 11) (f (l 1) (l 14))))) (f (f (f (l 17) (f (l 2) (f (f (l 0) (f (l 4) (f (f (l 12) (l 6)) (l 10)))) (l 13)))) (l 8)) (l 7))) (f (f (l 5) (l 3)) (l 16)))] (by decide +kernel)
def part2044 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part2044 : Found part2044 :=
  batch [
(f (l 9) (f (l 12) (f (f (f (f (l 14) (l 0)) (f (f (l 10) (l 2)) (l 7))) (f (f (f (l 15) (l 6)) (f (f (f (f (l 8) (l 13)) (f (l 11) (l 4))) (f (l 5) (l 1))) (l 17))) (l 16))) (l 3)))),
(f (f (l 15) (l 0)) (f (f (f (l 17) (l 4)) (f (l 11) (l 8))) (f (f (l 3) (f (f (f (l 7) (f (l 13) (l 1))) (f (f (l 14) (f (f (l 10) (l 5)) (l 2))) (l 12))) (l 9))) (f (l 16) (l 6))))),
(f (l 1) (f (f (l 16) (f (f (l 17) (f (f (f (l 9) (l 11)) (l 10)) (f (l 14) (l 3)))) (f (f (f (f (l 15) (f (l 5) (l 0))) (f (l 4) (l 7))) (l 13)) (f (l 8) (f (l 12) (l 2)))))) (l 6))),
(f (f (l 6) (f (f (f (l 0) (l 12)) (l 10)) (f (l 3) (f (l 8) (l 13))))) (f (f (f (f (l 16) (l 4)) (f (f (l 5) (f (f (l 9) (l 2)) (l 14))) (f (l 1) (l 11)))) (l 15)) (f (l 7) (l 17))))] (by decide +kernel)
def part2048 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part2048 : Found part2048 :=
  batch [
(f (f (f (f (l 9) (f (f (l 16) (f (f (f (l 3) (f (l 11) (l 7))) (l 14)) (f (l 13) (l 5)))) (l 2))) (f (l 4) (l 15))) (f (l 1) (f (f (l 12) (l 8)) (l 10)))) (f (l 17) (f (l 0) (l 6)))),
(f (l 0) (f (f (l 16) (f (f (l 3) (f (f (f (l 15) (l 4)) (f (f (l 7) (l 13)) (f (f (l 9) (f (l 10) (f (l 12) (l 6)))) (l 17)))) (l 2))) (f (f (l 1) (l 11)) (f (l 8) (l 14))))) (l 5))),
(f (f (l 8) (l 0)) (f (f (f (l 12) (l 3)) (f (f (f (f (f (f (l 13) (f (f (l 14) (f (l 10) (l 1))) (l 9))) (f (l 16) (l 5))) (l 17)) (l 4)) (l 6)) (f (l 7) (f (l 11) (l 2))))) (l 15))),
(f (l 10) (f (f (l 8) (l 16)) (f (f (l 11) (f (f (f (f (f (f (f (l 7) (l 14)) (f (f (l 6) (f (l 0) (f (l 13) (l 5)))) (l 9))) (l 12)) (l 4)) (l 2)) (f (l 17) (l 1))) (l 15))) (l 3))))] (by decide +kernel)
def part2052 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part2052 : Found part2052 :=
  batch [
(f (f (l 7) (f (l 2) (l 12))) (f (f (f (f (f (f (l 1) (f (f (l 13) (l 8)) (l 10))) (f (l 16) (l 0))) (f (l 6) (f (l 14) (l 4)))) (f (l 9) (l 17))) (l 3)) (f (f (l 15) (l 5)) (l 11)))),
(f (f (l 15) (f (f (f (f (l 9) (l 12)) (l 0)) (f (f (l 6) (l 11)) (f (l 14) (l 4)))) (f (l 2) (f (l 17) (l 8))))) (f (f (f (l 7) (l 13)) (l 1)) (f (l 16) (f (l 3) (f (l 5) (l 10)))))),
(f (f (f (l 12) (l 4)) (f (l 6) (l 15))) (f (l 14) (f (f (l 2) (f (f (f (f (l 17) (f (f (l 11) (l 5)) (l 1))) (f (f (l 3) (l 10)) (f (l 13) (l 7)))) (l 9)) (f (l 8) (l 16)))) (l 0)))),
(f (f (l 9) (f (f (f (l 7) (f (l 2) (l 16))) (f (l 12) (f (l 14) (f (l 10) (l 0))))) (l 4))) (f (f (l 3) (l 6)) (f (f (f (l 13) (f (l 11) (l 5))) (l 17)) (f (l 8) (f (l 15) (l 1))))))] (by decide +kernel)
def part2056 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part2056 : Found part2056 :=
  batch [
(f (f (f (l 4) (f (f (f (f (l 16) (l 1)) (l 11)) (f (f (l 12) (l 0)) (l 9))) (l 14))) (f (f (f (l 2) (f (l 10) (l 5))) (f (l 6) (l 15))) (f (l 13) (l 8)))) (f (l 17) (f (l 7) (l 3)))),
(f (f (f (f (f (f (f (l 0) (l 10)) (l 9)) (l 15)) (f (l 1) (l 14))) (f (f (l 16) (l 7)) (l 3))) (l 2)) (f (f (l 4) (f (f (f (f (l 11) (l 12)) (l 8)) (f (l 17) (l 5))) (l 13))) (l 6))),
(f (l 9) (f (f (l 17) (f (f (l 11) (f (l 6) (f (l 13) (l 1)))) (f (f (f (f (l 10) (l 4)) (l 7)) (f (f (f (l 2) (l 5)) (f (f (f (l 14) (l 3)) (l 8)) (l 12))) (l 16))) (l 15)))) (l 0))),
(f (f (l 2) (f (l 6) (l 10))) (f (f (f (l 8) (f (l 1) (l 17))) (f (f (f (l 7) (l 11)) (l 3)) (f (f (f (f (l 15) (l 9)) (f (l 4) (l 12))) (f (l 0) (f (l 13) (l 5)))) (l 16)))) (l 14)))] (by decide +kernel)
def cert102 := ((part2040 ++ part2044) ++ (part2048 ++ (part2052 ++ part2056)))
theorem ok_cert102 : Found cert102 := (Six.append (Six.append ok_part2040 ok_part2044) (Six.append ok_part2048 (Six.append ok_part2052 ok_part2056)))
end Six
