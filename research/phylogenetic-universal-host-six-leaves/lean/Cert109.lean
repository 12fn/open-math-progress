import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part2180 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10))))) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10))))) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10))))) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10))))) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part2180 : Found part2180 :=
  batch [
(f (f (f (f (f (l 2) (l 12)) (f (l 8) (f (l 14) (l 1)))) (f (l 7) (l 16))) (f (l 15) (l 3))) (f (f (f (f (l 6) (l 11)) (f (f (l 0) (f (l 13) (l 5))) (l 4))) (l 10)) (f (l 17) (l 9)))),
(f (f (l 13) (f (l 8) (f (l 14) (l 0)))) (f (f (f (l 3) (f (l 17) (l 7))) (f (f (l 4) (f (f (f (f (l 1) (f (l 11) (l 5))) (l 15)) (f (l 12) (l 9))) (l 10))) (l 2))) (f (l 6) (l 16)))),
(f (l 2) (f (f (f (f (f (l 0) (l 15)) (f (f (f (l 8) (f (l 14) (l 4))) (f (f (l 17) (f (l 7) (f (l 9) (f (l 1) (f (l 5) (l 11)))))) (l 12))) (l 3))) (f (l 13) (l 6))) (l 16)) (l 10))),
(f (f (f (l 10) (l 4)) (f (f (f (f (l 9) (l 13)) (f (l 1) (l 17))) (f (l 12) (f (l 6) (f (l 3) (l 15))))) (l 8))) (f (f (l 14) (f (l 7) (f (l 2) (l 11)))) (f (f (l 5) (l 0)) (l 16))))] (by decide +kernel)
def part2184 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part2184 : Found part2184 :=
  batch [
(f (f (f (l 14) (f (l 9) (f (l 1) (l 12)))) (f (l 3) (f (l 7) (l 13)))) (f (f (f (f (f (f (l 0) (l 10)) (f (l 16) (l 5))) (l 11)) (f (f (l 6) (l 15)) (l 4))) (f (l 8) (l 17))) (l 2))),
(f (l 11) (f (f (f (f (f (l 8) (f (f (f (l 4) (f (l 10) (l 17))) (f (f (f (l 1) (l 5)) (l 14)) (f (l 12) (f (l 13) (l 7))))) (l 16))) (f (l 9) (f (l 15) (l 2)))) (l 3)) (l 6)) (l 0))),
(f (l 15) (f (f (f (f (f (l 2) (f (l 5) (l 13))) (f (l 6) (l 12))) (f (l 1) (l 10))) (l 17)) (f (f (l 9) (f (f (l 14) (l 7)) (f (f (l 8) (f (l 4) (l 11))) (f (l 0) (l 16))))) (l 3)))),
(f (f (f (f (f (f (l 6) (f (f (l 9) (l 3)) (l 5))) (f (l 8) (l 11))) (l 17)) (f (f (l 4) (l 12)) (l 10))) (f (l 1) (l 16))) (f (f (l 15) (f (l 7) (f (l 0) (l 13)))) (f (l 14) (l 2))))] (by decide +kernel)
def part2188 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part2188 : Found part2188 :=
  batch [
(f (f (f (l 3) (f (l 6) (l 11))) (f (f (l 2) (f (l 17) (l 8))) (f (l 1) (l 13)))) (f (f (f (f (l 16) (l 10)) (f (f (l 15) (l 5)) (f (l 7) (f (l 12) (l 0))))) (f (l 14) (l 9))) (l 4))),
(f (l 11) (f (f (f (f (f (l 1) (l 14)) (l 8)) (f (f (f (l 9) (l 17)) (f (f (f (f (l 15) (l 7)) (f (l 3) (f (l 5) (l 12)))) (f (f (l 10) (l 13)) (l 0))) (l 4))) (l 16))) (l 2)) (l 6))),
(f (f (l 16) (f (l 5) (f (l 12) (l 1)))) (f (f (f (f (f (f (l 10) (l 11)) (f (l 17) (f (l 6) (l 4)))) (f (l 0) (f (l 7) (l 14)))) (f (l 8) (l 15))) (l 3)) (f (f (l 2) (l 13)) (l 9)))),
(f (f (f (l 1) (f (l 5) (l 12))) (f (l 10) (f (l 3) (l 14)))) (f (f (f (f (f (l 8) (f (l 0) (f (l 11) (l 6)))) (f (l 7) (l 13))) (f (l 16) (l 4))) (f (l 2) (l 15))) (f (l 9) (l 17))))] (by decide +kernel)
def part2192 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part2192 : Found part2192 :=
  batch [
(f (f (l 9) (l 12)) (f (f (l 6) (f (f (f (f (l 8) (l 3)) (l 16)) (f (f (l 17) (f (f (f (l 14) (f (l 13) (l 7))) (f (l 4) (l 5))) (l 10))) (f (l 15) (l 2)))) (f (l 11) (l 0)))) (l 1))),
(f (f (f (l 14) (f (l 5) (l 11))) (f (l 9) (l 12))) (f (f (l 2) (f (f (l 16) (l 8)) (f (f (f (l 13) (l 0)) (f (l 6) (f (l 15) (l 1)))) (f (l 3) (l 10))))) (f (f (l 7) (l 4)) (l 17)))),
(f (f (l 2) (f (f (f (f (l 11) (l 1)) (l 10)) (l 13)) (f (f (l 5) (l 12)) (l 4)))) (f (f (f (l 16) (l 3)) (f (f (l 7) (l 15)) (f (f (f (f (l 17) (l 6)) (l 0)) (l 14)) (l 9)))) (l 8))),
(f (f (f (l 4) (f (l 6) (l 12))) (f (l 17) (l 8))) (f (f (f (f (f (f (l 10) (l 11)) (l 1)) (f (f (l 7) (f (l 13) (l 0))) (l 5))) (l 16)) (f (l 15) (l 3))) (f (l 9) (f (l 14) (l 2)))))] (by decide +kernel)
def part2196 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (l 3) (l 4))))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part2196 : Found part2196 :=
  batch [
(f (f (f (f (l 10) (l 2)) (l 16)) (f (f (f (l 13) (l 3)) (l 9)) (f (f (l 14) (f (l 1) (l 11))) (l 5)))) (f (f (f (f (l 4) (f (l 6) (l 12))) (f (l 8) (l 15))) (f (l 7) (l 0))) (l 17))),
(f (l 17) (f (f (f (l 14) (f (f (l 8) (f (l 15) (f (f (f (f (f (l 11) (l 7)) (f (f (l 13) (f (l 3) (l 6))) (l 2))) (l 16)) (l 9)) (l 4)))) (l 10))) (f (l 1) (f (l 5) (l 12)))) (l 0))),
(f (l 3) (f (f (l 9) (f (l 14) (f (l 13) (f (f (f (l 7) (l 11)) (l 2)) (f (f (f (f (f (l 15) (f (l 5) (l 0))) (l 12)) (f (l 8) (f (l 1) (l 17)))) (f (l 16) (l 4))) (l 10)))))) (l 6))),
(f (l 0) (f (l 11) (f (l 9) (f (l 16) (f (f (l 8) (f (f (l 4) (f (f (f (f (l 6) (f (l 3) (l 17))) (l 13)) (f (f (l 15) (f (l 5) (l 1))) (l 12))) (l 2))) (f (l 10) (l 14)))) (l 7))))))] (by decide +kernel)
def cert109 := ((part2180 ++ part2184) ++ (part2188 ++ (part2192 ++ part2196)))
theorem ok_cert109 : Found cert109 := (Six.append (Six.append ok_part2180 ok_part2184) (Six.append ok_part2188 (Six.append ok_part2192 ok_part2196)))
end Six
