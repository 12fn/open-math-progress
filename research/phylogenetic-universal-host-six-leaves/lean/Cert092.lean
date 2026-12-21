import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1840 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part1840 : Found part1840 :=
  batch [
(f (f (f (l 17) (l 9)) (f (f (l 0) (f (f (l 10) (f (l 4) (l 11))) (f (l 3) (f (l 6) (l 13))))) (l 16))) (f (f (f (l 14) (l 7)) (l 1)) (f (f (f (l 15) (f (l 2) (l 12))) (l 8)) (l 5)))),
(f (f (f (f (f (f (f (f (f (l 8) (l 15)) (f (l 10) (f (l 11) (l 1)))) (l 12)) (l 17)) (f (l 14) (l 6))) (f (l 4) (l 2))) (f (l 7) (f (l 3) (l 13)))) (l 9)) (f (l 0) (f (l 16) (l 5)))),
(f (l 16) (f (f (f (f (l 5) (f (l 15) (f (f (l 3) (l 11)) (l 6)))) (f (f (l 14) (l 9)) (l 1))) (f (f (f (f (l 13) (f (f (l 10) (l 4)) (l 2))) (l 7)) (f (l 12) (l 0))) (l 17))) (l 8))),
(f (l 10) (f (f (l 0) (f (f (f (l 6) (l 2)) (l 13)) (f (l 8) (f (f (f (f (f (f (l 7) (l 12)) (l 3)) (f (l 4) (f (f (f (l 14) (l 1)) (l 11)) (l 9)))) (l 16)) (l 15)) (l 17))))) (l 5)))] (by decide +kernel)
def part1844 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part1844 : Found part1844 :=
  batch [
(f (f (f (l 2) (f (l 9) (l 14))) (f (f (f (l 1) (l 6)) (f (f (l 11) (f (l 12) (l 4))) (f (f (l 8) (l 17)) (l 3)))) (l 15))) (f (f (l 7) (f (f (l 13) (l 0)) (l 10))) (f (l 16) (l 5)))),
(f (l 14) (f (f (f (l 6) (f (l 10) (f (l 11) (l 0)))) (f (l 8) (f (f (f (l 1) (f (f (f (l 12) (l 9)) (f (l 2) (f (l 16) (l 5)))) (l 15))) (f (f (l 3) (l 7)) (l 13))) (l 17)))) (l 4))),
(f (l 2) (f (f (f (l 17) (f (f (l 0) (l 12)) (l 9))) (f (l 5) (l 11))) (f (l 7) (f (f (l 15) (l 3)) (f (f (f (l 8) (f (l 13) (f (l 10) (f (l 14) (l 1))))) (f (l 4) (l 16))) (l 6)))))),
(f (l 1) (f (f (f (l 6) (f (l 16) (f (l 3) (f (f (l 4) (f (f (l 14) (l 9)) (l 0))) (l 12))))) (l 8)) (f (l 15) (f (f (l 17) (f (l 10) (f (l 5) (l 11)))) (f (l 7) (f (l 13) (l 2)))))))] (by decide +kernel)
def part1848 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part1848 : Found part1848 :=
  batch [
(f (f (l 4) (l 11)) (f (f (f (l 7) (f (l 1) (f (f (l 15) (f (l 2) (l 5))) (f (l 16) (f (f (l 13) (l 8)) (f (f (l 12) (l 0)) (l 10))))))) (f (f (l 3) (l 9)) (l 14))) (f (l 17) (l 6)))),
(f (l 11) (f (f (f (l 2) (f (l 9) (l 10))) (f (f (f (f (f (f (f (l 14) (l 7)) (l 3)) (l 13)) (f (l 17) (f (l 1) (f (l 12) (l 5))))) (f (l 8) (f (l 0) (l 15)))) (l 6)) (l 16))) (l 4))),
(f (l 10) (f (f (l 8) (f (f (f (f (f (l 14) (f (f (f (l 9) (f (l 3) (l 13))) (f (l 17) (f (l 6) (f (l 0) (f (l 4) (l 12)))))) (l 2))) (l 16)) (l 11)) (l 7)) (l 5))) (f (l 15) (l 1)))),
(f (f (f (f (f (f (l 2) (f (l 11) (l 4))) (l 6)) (l 14)) (f (l 9) (f (l 12) (l 1)))) (l 17)) (f (f (f (l 16) (f (f (f (l 0) (f (l 10) (l 5))) (l 15)) (f (l 7) (l 13)))) (l 3)) (l 8)))] (by decide +kernel)
def part1852 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part1852 : Found part1852 :=
  batch [
(f (f (f (f (l 3) (l 10)) (l 8)) (f (l 16) (f (f (f (l 14) (f (l 4) (l 1))) (f (f (f (l 6) (l 17)) (l 11)) (l 13))) (l 9)))) (f (f (l 2) (f (l 5) (l 12))) (f (f (l 7) (l 15)) (l 0)))),
(f (l 12) (f (l 9) (f (f (f (l 14) (f (l 3) (l 5))) (f (l 16) (f (f (f (l 7) (f (f (f (l 1) (l 13)) (f (f (l 8) (f (l 2) (l 11))) (f (l 15) (l 4)))) (l 6))) (l 0)) (l 17)))) (l 10)))),
(f (f (l 8) (f (l 1) (l 13))) (f (f (f (l 14) (f (f (l 2) (l 11)) (l 6))) (l 5)) (f (f (f (l 15) (l 9)) (f (f (f (f (l 10) (l 4)) (l 0)) (f (f (l 12) (l 7)) (l 3))) (l 17))) (l 16)))),
(f (f (l 0) (l 7)) (f (f (f (l 3) (f (f (f (l 17) (l 6)) (f (f (l 1) (l 12)) (l 11))) (l 4))) (f (l 15) (l 8))) (f (f (f (f (l 10) (l 9)) (l 16)) (f (f (l 5) (l 13)) (l 2))) (l 14))))] (by decide +kernel)
def part1856 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1856 : Found part1856 :=
  batch [
(f (l 13) (f (f (f (f (l 9) (f (f (f (f (f (l 11) (l 4)) (l 1)) (l 16)) (f (l 7) (l 14))) (f (f (l 15) (l 8)) (l 3)))) (f (f (f (l 10) (l 6)) (f (l 12) (l 2))) (l 17))) (l 0)) (l 5))),
(f (f (l 17) (f (l 15) (f (f (f (f (l 12) (f (l 4) (l 2))) (l 7)) (f (f (l 11) (l 6)) (f (l 3) (l 5)))) (l 16)))) (f (f (l 8) (f (l 1) (l 13))) (f (f (l 9) (l 14)) (f (l 0) (l 10))))),
(f (f (l 16) (f (f (f (f (l 10) (f (f (l 3) (l 17)) (l 8))) (f (f (f (l 5) (l 2)) (l 14)) (l 12))) (l 6)) (l 9))) (f (f (l 0) (f (l 7) (l 13))) (f (f (l 1) (f (l 4) (l 11))) (l 15)))),
(f (l 14) (f (f (f (l 16) (f (f (f (l 7) (l 15)) (f (f (f (f (l 9) (f (l 10) (l 2))) (l 17)) (f (f (l 1) (f (l 11) (l 4))) (l 13))) (l 3))) (l 8))) (f (f (l 12) (l 5)) (l 0))) (l 6)))] (by decide +kernel)
def cert092 := ((part1840 ++ part1844) ++ (part1848 ++ (part1852 ++ part1856)))
theorem ok_cert092 : Found cert092 := (Six.append (Six.append ok_part1840 ok_part1844) (Six.append ok_part1848 (Six.append ok_part1852 ok_part1856)))
end Six
