import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1260 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1260 : Found part1260 :=
  batch [
(f (f (f (f (l 17) (l 3)) (f (f (l 0) (l 6)) (l 2))) (f (f (l 9) (l 15)) (l 12))) (f (f (f (l 11) (f (l 14) (l 7))) (l 5)) (f (l 16) (f (f (f (f (l 13) (l 1)) (l 10)) (l 8)) (l 4))))),
(f (f (f (f (f (l 0) (f (l 16) (l 3))) (f (l 9) (l 10))) (f (l 11) (f (f (l 1) (l 15)) (l 5)))) (l 14)) (f (f (l 8) (f (f (f (l 17) (l 4)) (f (f (l 2) (l 12)) (l 6))) (l 13))) (l 7))),
(f (f (f (f (f (l 16) (l 2)) (f (l 7) (l 12))) (l 5)) (l 8)) (f (f (f (l 15) (l 9)) (f (l 1) (f (l 10) (l 3)))) (f (f (f (l 13) (f (f (f (l 11) (l 6)) (l 0)) (l 4))) (l 17)) (l 14)))),
(f (l 8) (f (f (f (l 7) (f (f (f (f (l 4) (l 13)) (f (f (f (l 2) (f (l 3) (l 1))) (l 15)) (f (l 14) (l 9)))) (l 12)) (l 16))) (f (f (l 6) (f (f (l 0) (l 17)) (l 11))) (l 5))) (l 10)))] (by decide +kernel)
def part1264 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (f (l 8) (l 9)))))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part1264 : Found part1264 :=
  batch [
(f (f (l 1) (f (l 12) (l 3))) (f (l 7) (f (f (l 6) (f (f (f (f (f (f (l 5) (l 10)) (f (f (l 14) (l 2)) (l 0))) (l 9)) (f (f (l 13) (l 16)) (l 4))) (l 11)) (f (l 17) (l 8)))) (l 15)))),
(f (f (l 14) (l 6)) (f (f (l 3) (f (f (f (f (l 13) (f (l 17) (l 4))) (l 8)) (f (f (f (f (l 16) (l 7)) (f (l 11) (l 2))) (l 5)) (f (l 10) (f (l 0) (f (l 15) (l 9)))))) (l 12))) (l 1))),
(f (f (l 4) (f (l 8) (l 16))) (f (f (l 6) (l 11)) (f (l 15) (f (f (l 12) (f (f (l 1) (f (l 10) (l 3))) (l 14))) (f (f (l 13) (f (f (l 17) (l 5)) (f (f (l 2) (l 0)) (l 7)))) (l 9)))))),
(f (l 7) (f (l 1) (f (l 2) (f (f (f (f (l 8) (l 16)) (f (f (f (l 6) (l 13)) (f (l 4) (f (l 5) (f (f (f (l 11) (f (l 0) (l 12))) (l 9)) (l 14))))) (l 17))) (f (l 3) (l 10))) (l 15)))))] (by decide +kernel)
def part1268 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part1268 : Found part1268 :=
  batch [
(f (l 2) (f (f (f (f (f (l 14) (f (l 5) (f (f (f (f (f (l 9) (l 10)) (l 0)) (f (l 17) (l 3))) (l 12)) (l 15)))) (f (l 4) (f (l 11) (l 7)))) (f (l 13) (l 8))) (f (l 1) (l 6))) (l 16))),
(f (f (f (f (l 17) (l 4)) (f (f (f (l 5) (f (l 8) (l 0))) (l 13)) (f (l 3) (l 11)))) (l 15)) (f (f (f (f (f (f (l 14) (l 7)) (f (l 10) (l 1))) (f (l 9) (l 12))) (l 6)) (l 16)) (l 2))),
(f (f (f (l 10) (f (l 0) (f (l 13) (l 2)))) (f (l 6) (l 17))) (f (f (f (f (f (f (l 7) (f (f (l 5) (l 12)) (l 11))) (l 14)) (l 8)) (f (l 9) (l 16))) (f (l 1) (f (l 3) (l 15)))) (l 4))),
(f (l 3) (f (f (f (l 13) (f (f (l 8) (f (l 11) (l 17))) (l 4))) (f (f (l 6) (f (f (f (l 9) (f (f (l 0) (l 12)) (l 10))) (l 15)) (l 5))) (l 16))) (f (l 14) (f (l 2) (f (l 1) (l 7))))))] (by decide +kernel)
def part1272 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1272 : Found part1272 :=
  batch [
(f (f (l 16) (l 3)) (f (f (l 12) (f (f (f (f (f (f (l 17) (l 2)) (f (l 9) (l 0))) (l 5)) (f (l 13) (f (l 11) (l 7)))) (f (f (l 15) (l 4)) (f (f (l 6) (l 14)) (l 1)))) (l 8))) (l 10))),
(f (l 14) (f (f (f (l 6) (f (l 17) (f (l 15) (f (f (f (l 1) (f (l 11) (l 5))) (f (f (f (f (l 2) (f (l 12) (l 3))) (l 13)) (l 16)) (l 8))) (l 7))))) (f (f (l 0) (l 10)) (l 9))) (l 4))),
(f (l 9) (f (f (f (l 5) (f (f (f (f (l 16) (l 8)) (f (f (f (f (l 1) (f (l 10) (l 2))) (l 15)) (l 7)) (l 4))) (f (l 14) (l 6))) (f (l 12) (l 3)))) (f (l 11) (f (l 0) (l 13)))) (l 17))),
(f (f (l 8) (l 16)) (f (f (f (l 10) (l 2)) (l 0)) (f (f (f (f (f (l 7) (f (l 11) (l 4))) (f (f (l 14) (l 9)) (f (f (f (l 12) (l 3)) (l 1)) (l 15)))) (f (l 17) (l 6))) (l 13)) (l 5))))] (by decide +kernel)
def part1276 := [
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (l 1)) (f (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (l 1)) (f (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (f (l 8) (l 9))))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part1276 : Found part1276 :=
  batch [
(f (l 0) (f (f (f (l 17) (f (f (f (l 15) (f (l 6) (l 10))) (f (l 5) (f (f (f (l 1) (f (l 16) (l 2))) (l 9)) (l 11)))) (f (f (l 14) (f (l 13) (l 7))) (l 4)))) (l 3)) (f (l 8) (l 12)))),
(f (f (f (l 6) (f (f (f (f (l 16) (l 8)) (f (f (l 14) (f (l 7) (f (l 1) (f (l 10) (l 2))))) (l 4))) (f (l 17) (l 5))) (f (l 12) (l 9)))) (l 11)) (f (l 13) (f (l 15) (f (l 0) (l 3))))),
(f (f (l 5) (f (l 11) (f (f (l 8) (f (f (l 2) (l 13)) (l 0))) (l 15)))) (f (f (f (l 4) (l 10)) (l 17)) (f (f (f (f (l 12) (f (l 1) (f (l 6) (l 14)))) (l 3)) (l 9)) (f (l 16) (l 7))))),
(f (f (l 7) (l 14)) (f (f (f (l 17) (l 6)) (f (l 8) (f (l 0) (f (l 12) (l 2))))) (f (f (f (f (f (f (l 13) (f (l 4) (l 11))) (f (l 3) (f (l 1) (l 5)))) (l 16)) (l 10)) (l 15)) (l 9))))] (by decide +kernel)
def cert063 := ((part1260 ++ part1264) ++ (part1268 ++ (part1272 ++ part1276)))
theorem ok_cert063 : Found cert063 := (Six.append (Six.append ok_part1260 ok_part1264) (Six.append ok_part1268 (Six.append ok_part1272 ok_part1276)))
end Six
