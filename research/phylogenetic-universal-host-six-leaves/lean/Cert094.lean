import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1880 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1880 : Found part1880 :=
  batch [
(f (l 9) (f (f (f (l 7) (f (f (f (l 8) (l 14)) (f (f (l 12) (l 2)) (l 4))) (l 13))) (f (f (f (f (f (l 15) (l 3)) (l 6)) (l 10)) (f (f (l 1) (l 17)) (f (l 5) (l 11)))) (l 0))) (l 16))),
(f (l 7) (f (f (l 16) (f (f (l 3) (l 13)) (l 10))) (f (l 5) (f (f (l 14) (f (f (f (f (f (l 12) (l 4)) (l 2)) (f (f (l 8) (f (l 1) (f (l 11) (l 6)))) (l 15))) (l 0)) (l 17))) (l 9))))),
(f (f (f (f (l 8) (l 12)) (l 1)) (f (f (l 10) (f (l 7) (f (l 2) (l 13)))) (l 6))) (f (l 3) (f (f (f (l 17) (f (f (l 14) (f (l 9) (l 0))) (f (l 5) (l 11)))) (f (l 4) (l 15))) (l 16)))),
(f (l 2) (f (f (f (l 14) (f (f (f (l 0) (f (f (f (l 13) (l 5)) (f (f (l 16) (f (l 3) (f (l 4) (l 11)))) (f (l 7) (l 12)))) (l 1))) (f (l 9) (l 15))) (l 6))) (l 17)) (f (l 10) (l 8))))] (by decide +kernel)
def part1884 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10))))))) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10))))))) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part1884 : Found part1884 :=
  batch [
(f (l 2) (f (f (f (l 12) (f (f (f (l 13) (f (l 6) (f (f (l 1) (f (f (l 8) (f (f (f (l 15) (l 3)) (f (l 4) (l 17))) (l 16))) (l 7))) (l 0)))) (f (l 9) (l 11))) (l 5))) (l 14)) (l 10))),
(f (l 17) (f (f (f (l 3) (f (l 12) (f (f (f (f (f (l 4) (f (l 10) (l 0))) (l 15)) (l 9)) (l 7)) (l 13)))) (l 2)) (f (l 14) (f (f (f (l 6) (l 11)) (f (l 1) (f (l 8) (l 16)))) (l 5))))),
(f (f (l 6) (f (f (f (f (f (f (f (l 2) (l 10)) (f (f (l 17) (f (f (f (l 13) (l 1)) (l 7)) (l 5))) (l 14))) (l 3)) (l 16)) (l 8)) (f (l 12) (l 9))) (l 15))) (f (l 0) (f (l 4) (l 11)))),
(f (f (l 5) (f (f (f (f (l 10) (l 3)) (l 17)) (f (f (f (l 15) (f (f (l 7) (f (f (l 12) (l 4)) (l 0))) (l 9))) (l 13)) (l 8))) (l 16))) (f (f (l 1) (l 11)) (f (l 2) (f (l 14) (l 6)))))] (by decide +kernel)
def part1888 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10))))))) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10))))))) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10))))))) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10))))))) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1888 : Found part1888 :=
  batch [
(f (f (f (l 13) (l 7)) (l 0)) (f (f (l 12) (f (f (f (f (l 8) (l 3)) (l 15)) (f (l 10) (f (l 1) (f (f (l 16) (f (f (l 6) (f (l 11) (l 4))) (l 5))) (f (l 2) (l 14)))))) (l 17))) (l 9))),
(f (f (f (l 8) (f (f (f (l 3) (f (l 6) (l 15))) (f (l 1) (f (l 7) (l 12)))) (l 9))) (l 16)) (f (f (f (f (f (f (l 0) (f (l 11) (l 4))) (l 14)) (l 13)) (l 10)) (l 17)) (f (l 2) (l 5)))),
(f (f (l 9) (f (f (l 8) (f (l 10) (f (f (l 13) (l 1)) (f (f (l 6) (f (l 0) (l 12))) (l 15))))) (l 2))) (f (f (l 17) (f (f (f (l 7) (l 14)) (f (l 3) (f (l 4) (l 11)))) (l 5))) (l 16))),
(f (l 13) (f (f (f (l 16) (f (f (l 9) (f (l 15) (l 1))) (f (f (l 3) (l 17)) (f (f (l 10) (f (f (l 12) (f (l 6) (l 0))) (f (f (l 5) (l 11)) (f (l 14) (l 7))))) (l 8))))) (l 2)) (l 4)))] (by decide +kernel)
def part1892 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10))))))) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10))))))) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10))))))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10))))))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1892 : Found part1892 :=
  batch [
(f (f (f (f (f (f (l 17) (f (f (l 11) (f (l 3) (l 14))) (l 7))) (l 6)) (f (l 1) (f (l 10) (l 15)))) (f (f (l 9) (l 13)) (l 2))) (l 16)) (f (f (l 8) (f (f (l 12) (l 4)) (l 0))) (l 5))),
(f (f (l 7) (l 16)) (f (f (f (l 10) (f (f (f (f (l 1) (l 12)) (f (f (l 0) (f (l 9) (l 13))) (f (f (l 3) (l 17)) (l 6)))) (f (l 14) (l 8))) (l 15))) (f (l 11) (l 5))) (f (l 2) (l 4)))),
(f (f (f (f (f (l 7) (l 11)) (f (f (l 8) (l 3)) (l 13))) (f (l 0) (f (l 16) (l 10)))) (l 15)) (f (f (f (l 12) (f (l 5) (f (f (l 6) (l 14)) (f (l 2) (l 4))))) (f (l 1) (l 9))) (l 17))),
(f (l 9) (f (f (f (l 3) (f (l 10) (f (f (l 12) (f (f (f (l 1) (l 4)) (f (l 16) (l 8))) (l 7))) (l 11)))) (f (f (l 17) (f (f (l 6) (l 13)) (l 0))) (f (l 14) (f (l 2) (l 5))))) (l 15)))] (by decide +kernel)
def part1896 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10))))))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10)))))) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10)))))) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (l 4) (f (l 5) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10)))))) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1896 : Found part1896 :=
  batch [
(f (l 16) (f (f (f (f (f (l 8) (l 17)) (f (l 4) (f (l 3) (l 5)))) (f (l 6) (l 15))) (f (l 9) (f (f (l 10) (l 13)) (f (f (f (l 12) (f (l 14) (f (l 7) (l 1)))) (l 0)) (l 11))))) (l 2))),
(f (l 4) (f (f (f (f (l 7) (f (f (f (l 9) (f (l 14) (l 2))) (f (f (f (l 15) (f (l 1) (l 5))) (f (f (l 16) (f (l 3) (l 13))) (l 10))) (l 8))) (f (l 12) (l 6)))) (l 17)) (l 0)) (l 11))),
(f (f (f (l 8) (f (l 1) (l 12))) (l 5)) (f (f (f (l 7) (f (f (f (l 14) (l 6)) (f (f (f (l 0) (f (l 11) (l 4))) (l 15)) (l 10))) (f (l 3) (l 17)))) (l 16)) (f (f (l 2) (l 9)) (l 13)))),
(f (l 9) (f (f (f (f (f (l 2) (l 5)) (f (l 7) (l 16))) (f (l 0) (f (l 12) (l 6)))) (l 10)) (f (f (l 3) (f (f (l 1) (f (l 17) (l 8))) (f (f (l 14) (f (l 4) (l 11))) (l 13)))) (l 15))))] (by decide +kernel)
def cert094 := ((part1880 ++ part1884) ++ (part1888 ++ (part1892 ++ part1896)))
theorem ok_cert094 : Found cert094 := (Six.append (Six.append ok_part1880 ok_part1884) (Six.append ok_part1888 (Six.append ok_part1892 ok_part1896)))
end Six
