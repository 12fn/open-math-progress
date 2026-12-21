import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part2000 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (f (l 6) (l 7))) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part2000 : Found part2000 :=
  batch [
(f (f (f (f (l 5) (f (f (l 0) (f (l 4) (l 12))) (l 15))) (l 10)) (f (l 2) (f (l 17) (l 7)))) (f (f (f (l 14) (l 9)) (l 1)) (f (f (f (l 11) (f (l 16) (l 3))) (l 8)) (f (l 6) (l 13))))),
(f (f (l 8) (f (l 1) (l 11))) (f (f (f (f (f (l 3) (f (l 16) (l 4))) (l 9)) (l 6)) (l 13)) (f (f (f (f (l 5) (f (f (l 2) (l 12)) (l 17))) (f (l 10) (l 14))) (f (l 15) (l 7))) (l 0)))),
(f (f (l 14) (l 9)) (f (f (f (f (l 2) (l 17)) (l 5)) (f (f (l 16) (l 7)) (f (l 3) (f (f (f (f (l 11) (f (f (l 1) (f (l 4) (l 15))) (l 6))) (l 13)) (l 10)) (f (l 8) (l 12)))))) (l 0))),
(f (f (f (f (f (f (l 3) (l 11)) (l 10)) (f (l 16) (f (f (l 1) (l 4)) (l 7)))) (l 15)) (f (l 2) (l 17))) (f (f (l 8) (f (f (l 5) (f (l 14) (f (l 0) (f (l 6) (l 12))))) (l 9))) (l 13)))] (by decide +kernel)
def part2004 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (f (l 8) (f (l 9) (l 10)))))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part2004 : Found part2004 :=
  batch [
(f (l 16) (f (f (l 12) (f (f (l 13) (l 7)) (f (l 15) (f (l 14) (f (l 6) (f (l 10) (f (f (l 9) (f (f (l 3) (l 17)) (f (f (f (l 4) (l 11)) (l 0)) (l 8)))) (f (l 5) (l 1))))))))) (l 2))),
(f (l 8) (f (f (l 10) (f (l 17) (f (f (f (l 1) (f (l 4) (l 11))) (f (l 6) (f (l 14) (l 0)))) (l 16)))) (f (f (f (f (l 3) (f (l 5) (l 12))) (l 15)) (f (l 7) (f (l 2) (l 13)))) (l 9)))),
(f (l 9) (f (f (f (f (f (f (l 0) (f (l 5) (l 12))) (l 16)) (l 8)) (f (l 14) (l 6))) (f (f (l 3) (f (l 4) (l 13))) (f (f (l 2) (f (l 7) (l 15))) (f (f (l 11) (l 10)) (l 1))))) (l 17))),
(f (l 6) (f (f (l 1) (f (l 15) (f (l 4) (f (l 9) (f (f (f (f (l 14) (f (l 0) (l 5))) (f (f (l 3) (f (l 16) (l 7))) (l 13))) (f (l 17) (l 10))) (f (l 2) (f (l 12) (l 8)))))))) (l 11)))] (by decide +kernel)
def part2008 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (l 6) (f (f (l 7) (l 8)) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part2008 : Found part2008 :=
  batch [
(f (l 13) (f (f (l 9) (f (f (l 14) (f (l 1) (f (l 5) (l 12)))) (f (f (f (l 15) (f (f (f (f (l 16) (l 7)) (f (l 4) (l 2))) (f (f (l 11) (l 6)) (l 3))) (l 10))) (l 8)) (l 17)))) (l 0))),
(f (f (f (f (l 3) (f (l 12) (l 4))) (l 14)) (l 9)) (f (f (f (l 0) (l 6)) (l 17)) (f (f (f (f (f (l 13) (f (l 10) (f (l 2) (l 11)))) (f (l 16) (f (l 5) (l 1)))) (l 15)) (l 8)) (l 7)))),
(f (f (f (l 11) (f (l 3) (l 10))) (f (f (l 15) (f (f (l 16) (f (l 7) (f (l 2) (f (l 4) (l 12))))) (f (l 8) (l 14)))) (l 1))) (f (f (l 13) (f (l 5) (f (l 0) (l 6)))) (f (l 9) (l 17)))),
(f (f (f (f (f (f (l 9) (f (f (f (l 12) (l 4)) (l 3)) (l 14))) (f (l 6) (l 15))) (l 1)) (l 7)) (l 10)) (f (f (l 17) (f (l 2) (f (l 5) (l 11)))) (f (f (l 8) (l 16)) (f (l 13) (l 0)))))] (by decide +kernel)
def part2012 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (l 5)) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part2012 : Found part2012 :=
  batch [
(f (l 1) (f (f (f (f (f (l 2) (f (l 13) (l 9))) (f (f (f (l 7) (f (l 0) (l 11))) (l 15)) (l 5))) (l 16)) (f (f (l 17) (l 6)) (f (l 10) (f (f (l 12) (l 4)) (l 3))))) (f (l 14) (l 8)))),
(f (l 14) (f (f (l 1) (f (l 12) (f (f (f (l 2) (f (f (l 17) (f (l 8) (f (l 10) (f (f (l 7) (l 13)) (f (l 0) (l 4)))))) (f (l 11) (l 9)))) (l 15)) (f (l 16) (f (l 5) (l 3)))))) (l 6))),
(f (l 3) (f (f (f (f (f (l 12) (f (f (l 16) (f (l 0) (l 4))) (l 7))) (l 14)) (f (l 15) (l 2))) (f (f (f (f (l 17) (f (f (l 1) (l 5)) (l 6))) (l 9)) (l 13)) (l 8))) (f (l 10) (l 11)))),
(f (f (f (l 3) (f (f (f (l 11) (f (l 13) (f (f (l 0) (f (l 5) (l 16))) (l 9)))) (l 7)) (f (l 8) (l 12)))) (f (l 6) (l 17))) (f (f (l 1) (f (l 14) (l 4))) (f (f (l 15) (l 10)) (l 2))))] (by decide +kernel)
def part2016 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (f (l 5) (l 6))) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (f (l 4) (f (l 5) (l 6))) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))))]
theorem ok_part2016 : Found part2016 :=
  batch [
(f (l 14) (f (f (l 10) (f (l 9) (f (f (l 1) (f (l 0) (f (f (l 13) (l 5)) (f (l 6) (f (l 15) (f (l 3) (f (l 12) (l 7)))))))) (l 17)))) (f (f (l 4) (f (l 2) (f (l 8) (l 11)))) (l 16)))),
(f (f (f (f (f (l 17) (f (l 0) (l 8))) (f (l 12) (l 5))) (f (l 2) (f (l 6) (l 13)))) (l 1)) (f (f (l 10) (l 15)) (f (f (f (f (l 3) (f (l 11) (l 4))) (f (l 7) (l 14))) (l 16)) (l 9)))),
(f (l 16) (f (l 1) (f (f (f (f (l 15) (l 4)) (f (f (f (f (l 7) (l 3)) (l 17)) (f (f (f (l 11) (f (l 12) (l 8))) (l 14)) (l 0))) (l 9))) (f (l 13) (l 5))) (f (l 2) (f (l 6) (l 10)))))),
(f (f (f (f (l 17) (f (f (f (l 10) (l 7)) (f (l 14) (l 1))) (f (l 6) (l 12)))) (l 4)) (f (l 9) (l 15))) (f (f (f (f (f (l 13) (l 5)) (l 11)) (l 0)) (l 3)) (f (f (l 16) (l 2)) (l 8))))] (by decide +kernel)
def cert100 := ((part2000 ++ part2004) ++ (part2008 ++ (part2012 ++ part2016)))
theorem ok_cert100 : Found cert100 := (Six.append (Six.append ok_part2000 ok_part2004) (Six.append ok_part2008 (Six.append ok_part2012 ok_part2016)))
end Six
