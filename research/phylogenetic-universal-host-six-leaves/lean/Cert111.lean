import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part2220 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10)))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part2220 : Found part2220 :=
  batch [
(f (f (l 16) (f (f (f (f (l 7) (l 13)) (f (l 1) (f (l 8) (l 14)))) (l 6)) (l 17))) (f (f (l 2) (f (l 4) (f (f (l 10) (l 12)) (f (f (l 15) (l 9)) (f (f (l 11) (l 5)) (l 0)))))) (l 3))),
(f (f (l 1) (f (l 5) (l 13))) (f (f (f (l 8) (f (l 3) (l 11))) (f (l 16) (l 7))) (f (f (f (f (f (f (l 6) (f (l 12) (l 0))) (f (l 17) (l 9))) (f (l 10) (l 15))) (l 14)) (l 4)) (l 2)))),
(f (f (f (f (l 3) (f (l 12) (l 5))) (f (l 8) (l 11))) (f (l 2) (f (l 16) (l 7)))) (f (f (l 4) (f (l 15) (l 10))) (f (f (f (l 6) (f (f (l 14) (l 0)) (l 9))) (f (l 13) (l 1))) (l 17)))),
(f (f (f (l 6) (l 15)) (f (l 11) (l 2))) (f (f (f (f (f (l 8) (l 3)) (l 17)) (f (f (f (l 1) (f (l 12) (l 9))) (f (l 14) (l 7))) (l 13))) (f (l 16) (f (l 4) (l 10)))) (f (l 5) (l 0))))] (by decide +kernel)
def part2224 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part2224 : Found part2224 :=
  batch [
(f (f (f (l 8) (f (f (f (l 3) (l 11)) (l 14)) (l 12))) (f (l 6) (l 17))) (f (f (f (f (f (l 10) (f (l 15) (l 0))) (f (f (f (l 5) (l 13)) (l 4)) (l 7))) (l 16)) (l 2)) (f (l 1) (l 9)))),
(f (l 1) (f (f (l 14) (l 10)) (f (f (f (f (f (f (f (f (l 4) (l 11)) (l 7)) (l 17)) (f (l 2) (f (l 13) (l 6)))) (f (l 9) (l 3))) (f (l 15) (l 8))) (f (l 16) (f (l 5) (l 0)))) (l 12)))),
(f (l 10) (f (f (l 17) (f (f (f (l 8) (l 16)) (f (f (f (l 3) (l 14)) (f (l 11) (f (l 12) (l 0)))) (l 9))) (f (f (l 6) (f (f (l 7) (l 15)) (f (l 4) (f (l 13) (l 5))))) (l 1)))) (l 2))),
(f (l 13) (f (f (l 8) (f (f (f (l 9) (f (l 12) (l 4))) (f (f (f (f (l 14) (l 6)) (f (f (l 11) (l 5)) (l 1))) (f (l 10) (l 16))) (f (l 15) (l 3)))) (f (l 17) (f (l 7) (l 0))))) (l 2)))] (by decide +kernel)
def part2228 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part2228 : Found part2228 :=
  batch [
(f (f (f (l 2) (l 9)) (l 16)) (f (f (f (f (l 7) (f (l 14) (l 0))) (f (f (l 3) (f (l 11) (l 5))) (f (l 10) (l 15)))) (l 1)) (f (f (f (f (l 8) (l 17)) (f (l 12) (l 4))) (l 6)) (l 13)))),
(f (f (f (l 3) (f (l 6) (l 16))) (f (f (f (l 4) (l 15)) (f (f (l 7) (f (f (l 10) (l 17)) (f (f (l 11) (l 5)) (l 2)))) (l 13))) (f (l 8) (l 1)))) (f (f (f (l 14) (l 0)) (l 9)) (l 12))),
(f (f (f (l 1) (f (l 14) (l 5))) (f (f (f (l 3) (l 11)) (l 7)) (l 16))) (f (f (f (l 2) (f (l 10) (l 17))) (f (f (l 13) (f (l 0) (l 8))) (f (l 4) (f (l 6) (l 12))))) (f (l 15) (l 9)))),
(f (f (f (f (l 10) (f (f (f (l 16) (f (l 3) (f (l 7) (l 12)))) (f (l 1) (f (l 5) (l 14)))) (l 15))) (l 8)) (f (f (f (l 2) (l 11)) (l 9)) (f (l 17) (l 0)))) (f (l 4) (f (l 6) (l 13))))] (by decide +kernel)
def part2232 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part2232 : Found part2232 :=
  batch [
(f (f (f (l 10) (l 16)) (f (f (f (f (l 7) (l 11)) (l 3)) (l 6)) (l 15))) (f (f (f (f (l 9) (l 0)) (f (f (l 17) (f (l 13) (l 5))) (l 4))) (f (f (l 8) (l 12)) (l 1))) (f (l 2) (l 14)))),
(f (l 7) (f (f (f (l 11) (l 5)) (f (f (f (f (f (f (l 6) (l 13)) (l 1)) (f (f (f (l 8) (l 14)) (l 3)) (l 0))) (f (l 9) (f (l 4) (l 16)))) (l 15)) (f (f (l 2) (l 10)) (l 12)))) (l 17))),
(f (f (f (l 14) (f (l 3) (l 6))) (l 0)) (f (f (f (f (f (l 7) (l 4)) (f (f (f (l 15) (f (l 1) (l 9))) (f (l 11) (f (l 13) (l 5)))) (l 17))) (l 16)) (l 8)) (f (l 10) (f (l 12) (l 2))))),
(f (l 1) (f (f (f (l 10) (l 0)) (f (f (l 4) (f (l 5) (l 11))) (f (f (f (f (f (f (l 3) (l 12)) (f (l 9) (l 15))) (f (l 14) (l 6))) (f (l 8) (f (l 16) (l 2)))) (l 7)) (l 17)))) (l 13)))] (by decide +kernel)
def part2236 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (l 3) (l 4)))) (f (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part2236 : Found part2236 :=
  batch [
(f (f (f (f (l 1) (f (f (l 6) (f (f (l 8) (l 14)) (l 5))) (f (l 3) (l 12)))) (l 4)) (f (l 9) (l 16))) (f (f (f (l 0) (l 17)) (l 7)) (f (l 2) (f (f (l 11) (f (l 10) (l 15))) (l 13))))),
(f (f (l 1) (l 16)) (f (f (l 8) (f (f (f (f (f (l 14) (f (l 15) (f (f (f (l 0) (l 10)) (f (f (l 17) (f (l 4) (l 5))) (l 12))) (l 2)))) (f (l 7) (l 3))) (l 13)) (l 9)) (l 6))) (l 11))),
(f (f (l 6) (l 12)) (f (f (f (f (l 17) (l 0)) (l 7)) (f (f (l 16) (l 4)) (f (f (f (f (f (l 15) (f (f (l 11) (l 5)) (l 3))) (f (l 13) (l 8))) (f (l 9) (l 14))) (l 1)) (l 10)))) (l 2))),
(f (f (f (f (l 5) (l 15)) (l 11)) (f (l 8) (f (l 13) (l 4)))) (f (f (l 2) (l 9)) (f (f (f (l 12) (f (l 14) (f (l 6) (l 0)))) (f (l 3) (f (l 16) (l 7)))) (f (f (l 10) (l 1)) (l 17)))))] (by decide +kernel)
def cert111 := ((part2220 ++ part2224) ++ (part2228 ++ (part2232 ++ part2236)))
theorem ok_cert111 : Found cert111 := (Six.append (Six.append ok_part2220 ok_part2224) (Six.append ok_part2228 (Six.append ok_part2232 ok_part2236)))
end Six
