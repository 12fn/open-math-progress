import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1440 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1440 : Found part1440 :=
  batch [
(f (l 2) (f (f (f (f (f (l 8) (f (f (l 11) (l 3)) (l 1))) (l 14)) (f (f (f (l 16) (f (f (f (f (l 17) (l 4)) (l 10)) (l 12)) (f (f (l 6) (l 15)) (l 0)))) (l 9)) (l 7))) (l 5)) (l 13))),
(f (l 3) (f (f (f (f (l 1) (f (l 4) (l 14))) (f (l 8) (f (l 16) (f (f (f (l 15) (l 9)) (l 0)) (f (f (l 17) (f (l 7) (f (l 10) (f (l 12) (l 5))))) (f (l 6) (l 2))))))) (l 11)) (l 13))),
(f (f (f (l 7) (l 17)) (f (l 11) (l 2))) (f (f (l 14) (l 4)) (f (l 8) (f (f (f (f (l 12) (f (f (l 16) (l 1)) (l 10))) (l 15)) (l 9)) (f (f (f (l 0) (l 6)) (f (l 3) (l 13))) (l 5)))))),
(f (l 14) (f (f (f (l 6) (l 12)) (f (f (l 9) (f (l 7) (f (f (l 0) (l 17)) (f (f (l 15) (f (f (l 4) (f (l 2) (l 10))) (l 3))) (f (l 8) (l 16)))))) (f (f (l 5) (l 13)) (l 11)))) (l 1)))] (by decide +kernel)
def part1444 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part1444 : Found part1444 :=
  batch [
(f (f (f (l 5) (l 12)) (l 1)) (f (f (l 13) (f (l 8) (f (l 6) (f (f (f (l 10) (l 0)) (l 17)) (f (f (f (f (f (l 11) (l 4)) (f (l 2) (l 15))) (f (l 3) (l 16))) (l 9)) (l 7)))))) (l 14))),
(f (l 5) (f (f (f (f (f (l 10) (l 9)) (f (l 1) (l 13))) (f (f (f (l 15) (l 8)) (f (l 4) (f (l 2) (f (l 3) (l 11))))) (f (l 7) (l 16)))) (f (f (l 14) (l 0)) (f (l 6) (l 12)))) (l 17))),
(f (f (f (f (f (f (l 0) (f (l 10) (l 5))) (l 16)) (f (f (l 13) (l 7)) (l 15))) (f (f (f (l 4) (f (l 6) (f (f (l 3) (l 14)) (l 1)))) (l 11)) (l 9))) (l 8)) (f (l 17) (f (l 2) (l 12)))),
(f (l 16) (f (f (f (l 6) (f (f (f (l 11) (l 8)) (f (l 9) (f (l 14) (f (f (f (l 17) (l 2)) (l 12)) (f (f (l 13) (f (l 1) (f (l 15) (l 4)))) (f (l 10) (l 7))))))) (l 5))) (l 0)) (l 3)))] (by decide +kernel)
def part1448 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part1448 : Found part1448 :=
  batch [
(f (l 3) (f (f (l 2) (f (l 9) (f (f (l 13) (f (f (f (l 10) (f (l 17) (l 1))) (f (f (f (l 12) (l 8)) (f (f (f (l 5) (l 14)) (l 0)) (l 11))) (l 6))) (f (l 7) (l 15)))) (l 4)))) (l 16))),
(f (l 3) (f (f (l 1) (l 6)) (f (f (f (l 8) (l 15)) (f (l 14) (f (l 17) (f (f (f (f (l 13) (f (f (l 10) (l 4)) (l 2))) (l 12)) (f (l 0) (f (l 9) (l 11)))) (f (l 7) (l 16)))))) (l 5)))),
(f (f (l 8) (f (l 16) (f (f (f (l 9) (f (f (l 6) (f (l 14) (f (l 12) (l 1)))) (l 5))) (l 13)) (f (l 0) (l 17))))) (f (l 2) (f (f (l 7) (f (l 11) (f (f (l 3) (l 10)) (l 15)))) (l 4)))),
(f (f (f (l 6) (f (l 10) (l 11))) (l 16)) (f (f (l 14) (f (l 2) (l 5))) (f (f (f (f (l 17) (f (f (l 8) (l 12)) (l 0))) (l 13)) (f (l 4) (f (l 7) (f (l 1) (f (l 15) (l 3)))))) (l 9))))] (by decide +kernel)
def part1452 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part1452 : Found part1452 :=
  batch [
(f (l 11) (f (f (f (l 4) (f (f (f (f (l 14) (f (f (f (l 10) (f (l 13) (l 5))) (f (l 16) (l 9))) (l 6))) (l 2)) (f (l 15) (f (l 1) (l 8)))) (l 17))) (f (l 12) (f (l 3) (l 0)))) (l 7))),
(f (l 11) (f (f (f (f (l 15) (f (f (l 17) (f (f (f (f (l 1) (f (l 10) (l 3))) (l 16)) (f (l 7) (l 13))) (f (l 9) (l 14)))) (f (f (l 2) (f (l 8) (l 12))) (l 4)))) (l 5)) (l 0)) (l 6))),
(f (f (f (l 13) (l 6)) (f (l 7) (f (f (l 11) (f (l 0) (l 12))) (f (f (l 16) (f (f (l 1) (f (l 10) (l 3))) (f (l 14) (l 8)))) (f (l 4) (l 15)))))) (f (f (l 17) (l 5)) (f (l 2) (l 9)))),
(f (f (f (f (f (f (l 3) (l 14)) (f (l 2) (l 7))) (l 11)) (l 4)) (l 8)) (f (f (f (l 5) (f (f (l 1) (l 10)) (f (l 15) (l 9)))) (f (f (l 12) (f (f (l 13) (l 6)) (l 0))) (l 17))) (l 16)))] (by decide +kernel)
def part1456 := [
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (l 2))) (f (f (l 3) (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part1456 : Found part1456 :=
  batch [
(f (f (f (f (l 9) (f (l 14) (f (f (f (f (l 4) (f (l 6) (f (f (l 17) (l 3)) (l 2)))) (f (l 11) (f (l 13) (l 0)))) (l 15)) (l 8)))) (l 16)) (l 5)) (f (l 7) (f (l 10) (f (l 1) (l 12))))),
(f (f (f (f (l 16) (f (l 2) (l 6))) (f (f (l 10) (f (l 11) (l 5))) (l 14))) (l 8)) (f (f (l 15) (l 0)) (f (f (f (f (l 17) (f (l 1) (f (l 3) (l 12)))) (f (l 7) (l 13))) (l 4)) (l 9)))),
(f (f (f (f (l 16) (l 6)) (f (f (l 13) (l 3)) (l 1))) (f (l 14) (l 4))) (f (f (l 9) (f (f (f (l 5) (l 12)) (f (l 2) (f (l 10) (l 7)))) (l 17))) (f (f (l 8) (l 11)) (f (l 15) (l 0))))),
(f (f (f (l 16) (f (l 1) (f (l 12) (l 5)))) (f (l 9) (l 0))) (f (f (f (l 2) (l 13)) (f (f (f (f (f (l 10) (f (l 15) (l 3))) (f (l 11) (l 8))) (l 4)) (l 7)) (f (l 6) (l 17)))) (l 14)))] (by decide +kernel)
def cert072 := ((part1440 ++ part1444) ++ (part1448 ++ (part1452 ++ part1456)))
theorem ok_cert072 : Found cert072 := (Six.append (Six.append ok_part1440 ok_part1444) (Six.append ok_part1448 (Six.append ok_part1452 ok_part1456)))
end Six
