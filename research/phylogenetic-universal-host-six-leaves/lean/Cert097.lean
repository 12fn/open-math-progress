import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1940 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1940 : Found part1940 :=
  batch [
(f (f (f (f (f (l 2) (l 13)) (f (f (l 12) (f (f (l 1) (l 4)) (l 15))) (f (l 3) (l 7)))) (l 9)) (l 8)) (f (f (f (l 17) (f (l 11) (f (l 5) (f (l 0) (f (l 6) (l 14)))))) (l 10)) (l 16))),
(f (f (f (l 11) (l 7)) (l 2)) (f (f (f (l 10) (l 15)) (f (f (l 1) (f (l 8) (f (f (f (f (l 6) (l 12)) (l 14)) (f (l 0) (l 4))) (f (f (l 9) (l 13)) (l 3))))) (l 17))) (f (l 5) (l 16)))),
(f (l 10) (f (f (l 0) (f (l 5) (l 15))) (f (f (f (f (l 8) (l 16)) (f (f (f (f (f (l 13) (f (l 14) (f (l 12) (l 4)))) (l 9)) (l 3)) (l 1)) (l 7))) (l 17)) (f (f (l 6) (l 11)) (l 2))))),
(f (f (f (l 8) (f (f (l 17) (f (f (f (f (l 16) (l 5)) (f (l 9) (f (l 12) (l 3)))) (f (l 13) (l 1))) (l 15))) (l 7))) (f (l 14) (l 0))) (f (f (f (l 2) (f (l 11) (l 4))) (l 10)) (l 6)))] (by decide +kernel)
def part1944 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1944 : Found part1944 :=
  batch [
(f (l 11) (f (f (f (f (l 12) (f (l 0) (l 5))) (l 17)) (f (f (f (l 16) (f (l 8) (l 3))) (f (f (l 9) (f (l 1) (f (l 4) (l 14)))) (f (l 6) (l 13)))) (l 10))) (f (f (l 7) (l 15)) (l 2)))),
(f (f (f (l 6) (f (f (l 12) (f (f (l 14) (l 5)) (l 1))) (l 9))) (f (l 3) (f (l 16) (l 7)))) (f (f (f (l 13) (f (l 0) (f (l 4) (l 17)))) (f (f (l 8) (f (l 2) (l 15))) (l 11))) (l 10))),
(f (f (f (l 13) (l 5)) (l 1)) (f (f (f (l 2) (f (f (f (l 14) (f (l 7) (f (f (f (l 4) (l 16)) (l 12)) (l 8)))) (f (l 6) (l 3))) (l 15))) (f (f (l 10) (l 0)) (l 17))) (f (l 9) (l 11)))),
(f (l 15) (f (f (f (l 17) (l 9)) (f (f (f (f (l 7) (l 12)) (f (l 4) (l 0))) (f (l 11) (f (l 6) (l 3)))) (l 1))) (f (f (f (f (l 14) (f (l 2) (l 5))) (l 13)) (f (l 16) (l 8))) (l 10))))] (by decide +kernel)
def part1948 := [
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (l 3)))) (f (f (f (l 4) (f (l 5) (l 6))) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part1948 : Found part1948 :=
  batch [
(f (f (l 5) (l 13)) (f (f (f (f (f (f (f (l 16) (f (l 12) (f (f (l 3) (l 4)) (f (l 6) (l 14))))) (l 9)) (f (l 17) (l 1))) (l 10)) (f (f (l 7) (l 11)) (l 0))) (f (l 8) (l 15))) (l 2))),
(f (f (l 8) (f (f (f (f (f (l 4) (f (l 1) (l 14))) (l 13)) (f (f (l 16) (l 6)) (f (l 3) (l 11)))) (l 2)) (l 9))) (f (f (l 10) (f (f (l 0) (f (l 15) (l 7))) (f (l 12) (l 5)))) (l 17))),
(f (f (f (f (l 5) (l 13)) (l 0)) (f (l 15) (l 7))) (f (f (f (l 4) (l 11)) (l 2)) (f (f (f (f (f (l 10) (l 16)) (f (f (l 3) (l 14)) (f (l 12) (l 6)))) (l 8)) (f (l 9) (l 17))) (l 1)))),
(f (l 2) (f (f (f (l 12) (f (f (l 8) (f (l 0) (l 6))) (l 15))) (f (f (f (f (l 7) (l 17)) (f (f (f (f (f (l 4) (l 11)) (l 3)) (l 10)) (l 16)) (l 14))) (l 9)) (l 1))) (f (l 5) (l 13))))] (by decide +kernel)
def part1952 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10))))))) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10))))))) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10))))))) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10))))))) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1952 : Found part1952 :=
  batch [
(f (f (l 13) (l 7)) (f (f (l 0) (f (l 4) (l 11))) (f (f (f (f (f (f (l 5) (f (l 3) (l 14))) (f (f (l 2) (l 15)) (f (f (l 12) (l 1)) (l 10)))) (l 16)) (l 8)) (f (l 9) (l 17))) (l 6)))),
(f (l 12) (f (f (f (l 1) (f (f (l 10) (l 14)) (f (f (f (f (l 4) (l 15)) (f (l 7) (l 2))) (l 13)) (l 16)))) (f (f (f (f (l 17) (l 9)) (f (f (l 11) (l 5)) (l 3))) (l 6)) (l 8))) (l 0))),
(f (l 11) (f (f (l 2) (f (l 17) (f (f (f (l 1) (l 10)) (f (f (f (l 16) (l 0)) (f (f (f (l 13) (f (l 5) (f (f (l 6) (l 12)) (l 3)))) (l 9)) (l 8))) (l 15))) (f (l 14) (l 7))))) (l 4))),
(f (l 0) (f (f (l 5) (l 11)) (f (f (l 14) (f (f (f (f (f (f (f (f (l 17) (f (l 8) (l 2))) (f (l 13) (f (l 1) (l 4)))) (l 10)) (l 15)) (f (l 16) (l 9))) (l 3)) (l 6)) (l 12))) (l 7))))] (by decide +kernel)
def part1956 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10))))))) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10))))))) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10))))))) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10))))))) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part1956 : Found part1956 :=
  batch [
(f (f (l 9) (l 2)) (f (f (l 7) (f (f (l 0) (f (l 4) (l 13))) (f (l 8) (l 14)))) (f (l 17) (f (f (f (f (l 16) (f (f (l 6) (f (l 1) (l 11))) (l 5))) (l 10)) (l 12)) (f (l 15) (l 3)))))),
(f (f (f (f (f (l 15) (f (f (l 13) (l 3)) (l 7))) (l 5)) (l 10)) (f (l 8) (f (l 16) (l 1)))) (f (f (l 12) (f (l 0) (l 6))) (f (f (f (l 2) (f (l 11) (l 4))) (f (l 9) (l 17))) (l 14)))),
(f (f (f (l 3) (l 9)) (f (l 8) (f (l 15) (f (f (f (l 16) (l 10)) (f (f (f (l 5) (l 13)) (l 1)) (l 11))) (l 7))))) (f (f (f (l 17) (l 4)) (l 2)) (f (f (l 0) (l 12)) (f (l 6) (l 14))))),
(f (f (f (f (f (l 8) (l 3)) (l 17)) (f (f (f (f (l 0) (f (l 7) (l 11))) (l 5)) (f (l 9) (l 14))) (l 13))) (f (f (f (l 15) (l 10)) (f (f (l 12) (l 4)) (l 2))) (l 6))) (f (l 1) (l 16)))] (by decide +kernel)
def cert097 := ((part1940 ++ part1944) ++ (part1948 ++ (part1952 ++ part1956)))
theorem ok_cert097 : Found cert097 := (Six.append (Six.append ok_part1940 ok_part1944) (Six.append ok_part1948 (Six.append ok_part1952 ok_part1956)))
end Six
