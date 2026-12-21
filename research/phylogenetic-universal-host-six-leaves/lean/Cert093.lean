import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1860 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9)))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))))]
theorem ok_part1860 : Found part1860 :=
  batch [
(f (f (f (f (f (f (l 9) (l 12)) (f (f (f (l 10) (f (f (l 2) (l 16)) (l 11))) (l 6)) (l 4))) (l 7)) (f (l 1) (l 17))) (f (l 8) (f (l 3) (l 14)))) (f (l 15) (f (f (l 13) (l 5)) (l 0)))),
(f (f (f (f (f (f (l 3) (l 13)) (l 17)) (l 6)) (f (l 0) (f (l 5) (l 10)))) (l 12)) (f (l 2) (f (f (f (f (l 16) (f (f (l 1) (l 11)) (l 9))) (l 4)) (f (l 7) (l 14))) (f (l 8) (l 15))))),
(f (f (f (f (l 8) (f (l 11) (l 2))) (l 14)) (f (f (l 1) (f (l 4) (l 13))) (l 16))) (f (f (f (f (l 17) (f (f (l 12) (l 0)) (l 7))) (f (f (l 3) (f (l 10) (l 5))) (l 15))) (l 9)) (l 6))),
(f (f (f (f (f (l 14) (l 6)) (f (l 2) (f (l 10) (l 7)))) (f (l 0) (f (l 13) (l 9)))) (l 17)) (f (f (f (f (f (l 3) (l 16)) (f (l 11) (l 5))) (f (l 8) (l 12))) (f (l 4) (l 1))) (l 15)))] (by decide +kernel)
def part1864 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part1864 : Found part1864 :=
  batch [
(f (f (l 10) (f (l 11) (l 2))) (f (f (f (f (f (f (f (l 9) (l 16)) (f (l 12) (f (l 3) (l 13)))) (l 5)) (f (l 4) (f (l 14) (l 1)))) (f (f (l 7) (l 15)) (l 0))) (f (l 17) (l 6))) (l 8))),
(f (f (f (f (l 13) (f (l 2) (f (l 10) (l 4)))) (l 9)) (f (l 11) (l 6))) (f (f (f (l 1) (f (f (f (f (l 3) (l 8)) (l 15)) (f (f (l 12) (f (l 0) (l 14))) (l 7))) (l 17))) (l 16)) (l 5))),
(f (f (f (l 13) (f (l 14) (f (l 3) (f (l 5) (l 11))))) (l 7)) (f (f (f (l 15) (f (l 8) (l 2))) (f (f (f (f (l 10) (l 1)) (l 6)) (f (l 9) (l 12))) (l 16))) (f (l 17) (f (l 0) (l 4))))),
(f (l 4) (f (f (l 16) (f (f (l 9) (f (f (f (f (l 3) (l 10)) (l 15)) (l 6)) (l 12))) (f (f (f (f (f (f (l 11) (l 1)) (l 5)) (f (l 8) (l 14))) (l 13)) (l 17)) (f (l 2) (l 7))))) (l 0)))] (by decide +kernel)
def part1868 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1868 : Found part1868 :=
  batch [
(f (f (f (f (l 7) (f (f (l 6) (l 11)) (l 2))) (l 17)) (l 14)) (f (f (l 15) (f (l 0) (l 9))) (f (l 1) (f (f (f (f (l 8) (f (l 10) (l 3))) (f (l 5) (l 12))) (f (l 4) (l 16))) (l 13))))),
(f (f (l 3) (l 7)) (f (f (l 14) (f (l 12) (f (f (f (l 8) (l 16)) (l 0)) (f (f (f (f (l 2) (l 5)) (f (l 9) (f (l 6) (f (f (l 10) (f (l 1) (l 13))) (l 11))))) (l 17)) (l 15))))) (l 4))),
(f (f (l 15) (f (f (f (l 1) (f (l 14) (l 6))) (f (f (l 9) (f (f (f (l 2) (l 12)) (l 5)) (l 17))) (l 13))) (f (l 0) (l 8)))) (f (f (f (f (l 3) (f (l 10) (l 7))) (l 4)) (l 16)) (l 11))),
(f (f (l 17) (f (l 14) (f (l 15) (f (l 8) (f (f (f (f (l 12) (f (f (l 13) (l 6)) (l 2))) (f (l 7) (l 16))) (f (l 9) (l 0))) (f (l 3) (l 5))))))) (f (l 4) (f (l 10) (f (l 11) (l 1)))))] (by decide +kernel)
def part1872 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part1872 : Found part1872 :=
  batch [
(f (f (f (l 9) (f (f (l 8) (f (l 17) (f (f (f (l 4) (f (l 10) (l 0))) (l 15)) (l 12)))) (l 7))) (l 3)) (f (f (l 14) (f (f (l 13) (l 2)) (l 6))) (f (f (f (l 11) (l 1)) (l 16)) (l 5)))),
(f (f (f (l 5) (f (l 13) (l 0))) (l 15)) (f (f (f (f (f (f (l 4) (f (l 17) (f (f (l 7) (l 10)) (l 1)))) (f (l 12) (l 8))) (l 14)) (l 9)) (l 3)) (f (f (l 2) (f (l 16) (l 6))) (l 11)))),
(f (f (l 8) (f (f (l 2) (l 12)) (l 11))) (f (l 17) (f (f (f (f (f (f (l 13) (f (l 5) (l 0))) (f (l 3) (f (l 10) (l 9)))) (f (l 16) (l 7))) (l 15)) (f (f (l 4) (l 1)) (l 14))) (l 6)))),
(f (f (f (l 4) (f (f (f (f (l 3) (f (l 16) (l 7))) (f (f (l 1) (f (l 6) (l 14))) (f (f (f (l 17) (l 5)) (f (f (l 2) (l 13)) (l 10))) (l 9)))) (l 15)) (l 8))) (l 11)) (f (l 0) (l 12)))] (by decide +kernel)
def part1876 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (l 9)))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1876 : Found part1876 :=
  batch [
(f (f (l 7) (f (l 0) (l 14))) (f (f (f (l 2) (f (l 5) (l 10))) (f (l 16) (l 9))) (f (f (f (f (f (l 6) (l 15)) (f (f (l 12) (l 3)) (l 11))) (l 8)) (f (f (l 13) (l 4)) (l 1))) (l 17)))),
(f (f (f (f (l 9) (l 10)) (l 14)) (f (l 1) (f (l 12) (l 8)))) (f (l 2) (f (l 17) (f (f (f (l 6) (l 15)) (f (f (f (l 11) (l 4)) (f (f (f (l 13) (l 5)) (l 3)) (l 7))) (l 16))) (l 0))))),
(f (f (l 12) (f (f (l 6) (l 11)) (f (l 1) (l 14)))) (f (f (f (f (f (l 5) (l 15)) (f (l 7) (f (f (l 13) (l 2)) (l 10)))) (f (f (l 0) (l 4)) (l 17))) (f (l 3) (f (l 9) (l 16)))) (l 8))),
(f (l 7) (f (f (f (l 0) (l 11)) (f (l 5) (f (f (f (f (l 17) (f (f (f (l 1) (l 13)) (f (l 10) (l 6))) (l 8))) (f (l 12) (f (l 9) (l 2)))) (f (f (l 4) (l 15)) (l 3))) (l 14)))) (l 16)))] (by decide +kernel)
def cert093 := ((part1860 ++ part1864) ++ (part1868 ++ (part1872 ++ part1876)))
theorem ok_cert093 : Found cert093 := (Six.append (Six.append ok_part1860 ok_part1864) (Six.append ok_part1868 (Six.append ok_part1872 ok_part1876)))
end Six
