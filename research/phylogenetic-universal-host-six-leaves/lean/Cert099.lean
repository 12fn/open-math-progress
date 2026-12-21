import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1980 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part1980 : Found part1980 :=
  batch [
(f (l 2) (f (f (f (f (l 8) (l 15)) (f (f (f (l 1) (f (l 10) (l 14))) (l 12)) (f (l 16) (f (l 7) (l 3))))) (f (l 17) (f (f (f (l 4) (f (l 5) (l 0))) (l 9)) (l 13)))) (f (l 6) (l 11)))),
(f (l 1) (f (l 13) (f (f (l 17) (f (f (f (l 10) (l 16)) (f (l 11) (l 2))) (f (l 8) (f (f (f (l 7) (f (f (l 12) (l 4)) (l 3))) (f (l 5) (l 15))) (f (l 0) (f (l 9) (l 14))))))) (l 6)))),
(f (l 9) (f (f (f (l 15) (l 6)) (f (f (f (f (l 8) (l 0)) (f (f (l 4) (f (l 16) (f (f (l 14) (f (l 3) (f (l 5) (l 11)))) (l 13)))) (l 10))) (f (f (l 7) (l 17)) (l 1))) (l 12))) (l 2))),
(f (f (l 1) (l 14)) (f (f (f (f (f (f (l 4) (f (l 13) (l 5))) (l 8)) (f (l 16) (l 3))) (l 0)) (l 10)) (f (f (f (f (f (l 2) (f (l 11) (l 6))) (f (l 17) (l 9))) (l 12)) (l 7)) (l 15))))] (by decide +kernel)
def part1984 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1984 : Found part1984 :=
  batch [
(f (l 1) (f (f (f (f (f (l 14) (f (l 4) (f (l 0) (l 6)))) (f (l 16) (l 8))) (l 7)) (f (l 9) (f (l 15) (l 2)))) (f (f (f (f (f (l 10) (l 11)) (l 3)) (l 13)) (l 17)) (f (l 12) (l 5))))),
(f (l 6) (f (f (f (f (f (f (f (l 3) (l 16)) (f (l 7) (f (f (f (l 11) (l 5)) (l 0)) (f (l 14) (l 8))))) (l 2)) (l 15)) (l 13)) (f (l 17) (l 10))) (f (l 9) (f (f (l 4) (l 12)) (l 1))))),
(f (f (l 12) (f (f (f (l 3) (l 7)) (l 4)) (l 14))) (f (f (l 0) (f (l 6) (l 16))) (f (f (l 1) (f (f (f (l 17) (f (f (f (f (l 2) (l 11)) (l 8)) (l 5)) (l 10))) (l 13)) (l 15))) (l 9)))),
(f (l 11) (f (f (l 3) (f (f (l 15) (f (f (f (f (f (f (l 5) (f (f (f (l 2) (l 12)) (l 8)) (l 16))) (f (f (l 10) (l 1)) (l 17))) (l 9)) (l 0)) (f (l 13) (l 6))) (l 14))) (l 7))) (l 4)))] (by decide +kernel)
def part1988 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1988 : Found part1988 :=
  batch [
(f (f (l 0) (f (l 12) (l 6))) (f (f (f (f (f (f (f (l 4) (f (l 1) (f (l 5) (l 11)))) (f (l 15) (l 10))) (l 8)) (f (l 13) (l 3))) (f (l 16) (l 2))) (f (l 17) (l 7))) (f (l 14) (l 9)))),
(f (f (f (f (l 15) (f (f (l 10) (f (f (f (l 13) (l 2)) (l 6)) (l 17))) (l 8))) (f (l 1) (l 16))) (f (l 5) (f (l 11) (f (f (l 3) (f (l 4) (l 14))) (l 7))))) (f (l 9) (f (l 0) (l 12)))),
(f (l 11) (f (f (l 1) (f (f (f (l 15) (f (f (f (l 16) (l 2)) (f (l 10) (f (f (f (f (l 3) (l 12)) (l 9)) (f (f (f (l 0) (l 8)) (l 5)) (l 17))) (l 14)))) (l 13))) (l 6)) (l 7))) (l 4))),
(f (f (l 14) (l 1)) (f (f (f (l 17) (l 10)) (f (f (l 2) (f (l 5) (l 11))) (f (l 7) (l 13)))) (f (f (l 3) (f (l 15) (f (f (f (l 12) (l 9)) (f (l 0) (l 4))) (f (l 16) (l 6))))) (l 8))))] (by decide +kernel)
def part1992 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1992 : Found part1992 :=
  batch [
(f (f (f (f (l 13) (f (f (f (l 6) (l 12)) (l 2)) (f (l 16) (l 7)))) (l 10)) (l 15)) (f (f (l 0) (l 17)) (f (f (f (f (l 14) (f (l 1) (f (l 4) (l 11)))) (l 8)) (f (l 5) (l 3))) (l 9)))),
(f (f (f (f (l 16) (l 4)) (l 0)) (l 9)) (f (f (l 15) (f (f (f (f (l 10) (l 2)) (f (f (l 8) (f (f (l 13) (l 1)) (l 12))) (f (l 3) (f (l 5) (l 17))))) (l 7)) (l 14))) (f (l 11) (l 6)))),
(f (f (f (f (l 8) (l 11)) (f (l 0) (f (l 5) (l 13)))) (f (l 17) (f (l 3) (l 10)))) (f (f (l 15) (f (l 7) (l 1))) (f (f (f (l 16) (f (f (l 12) (l 4)) (l 2))) (f (l 9) (l 14))) (l 6)))),
(f (f (l 5) (f (f (f (f (f (f (l 16) (f (l 1) (l 11))) (l 8)) (f (l 17) (f (f (l 13) (l 6)) (l 2)))) (l 10)) (l 9)) (f (l 14) (l 3)))) (f (l 7) (f (l 15) (f (l 0) (f (l 12) (l 4))))))] (by decide +kernel)
def part1996 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10))))) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part1996 : Found part1996 :=
  batch [
(f (f (f (l 9) (f (f (l 14) (f (f (f (l 4) (l 12)) (l 2)) (l 8))) (f (l 1) (f (l 6) (l 13))))) (l 7)) (f (f (f (f (f (l 11) (l 5)) (l 0)) (l 15)) (f (l 16) (l 10))) (f (l 3) (l 17)))),
(f (l 7) (f (f (f (l 2) (f (l 8) (l 11))) (l 15)) (f (f (f (f (l 3) (f (l 6) (l 14))) (f (l 10) (f (f (l 16) (l 5)) (f (l 12) (f (l 4) (l 1)))))) (f (f (l 17) (l 0)) (l 9))) (l 13)))),
(f (f (l 15) (l 7)) (f (f (f (f (l 0) (l 13)) (l 12)) (l 8)) (f (f (f (l 16) (f (f (f (f (l 5) (l 2)) (f (f (l 4) (l 11)) (l 1))) (l 9)) (l 6))) (f (f (l 10) (l 3)) (l 17))) (l 14)))),
(f (l 9) (f (f (f (f (f (l 8) (f (l 2) (l 12))) (l 6)) (f (f (f (f (f (l 5) (f (l 0) (f (l 11) (l 4)))) (l 16)) (f (l 3) (f (l 13) (l 10)))) (l 14)) (l 15))) (f (l 17) (l 7))) (l 1)))] (by decide +kernel)
def cert099 := ((part1980 ++ part1984) ++ (part1988 ++ (part1992 ++ part1996)))
theorem ok_cert099 : Found cert099 := (Six.append (Six.append ok_part1980 ok_part1984) (Six.append ok_part1988 (Six.append ok_part1992 ok_part1996)))
end Six
