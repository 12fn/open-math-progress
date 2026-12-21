import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part620 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (l 9) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (l 9) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (l 9) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))]
theorem ok_part620 : Found part620 :=
  batch [
(f (l 6) (f (f (l 1) (f (l 13) (f (f (f (f (l 2) (l 10)) (l 7)) (l 15)) (f (f (l 4) (f (l 8) (f (f (f (l 3) (l 11)) (f (l 9) (f (l 0) (l 14)))) (l 17)))) (f (l 12) (l 5)))))) (l 16))),
(f (f (f (f (l 16) (l 8)) (f (f (l 3) (f (l 9) (f (l 12) (l 2)))) (l 14))) (l 6)) (f (f (f (l 17) (l 11)) (l 4)) (f (f (l 13) (f (f (f (l 0) (f (l 1) (l 15))) (l 10)) (l 5))) (l 7)))),
(f (l 3) (f (f (l 4) (f (l 7) (f (f (l 16) (f (f (l 0) (l 13)) (l 9))) (l 11)))) (f (f (f (f (l 6) (f (l 10) (l 1))) (l 15)) (f (f (l 17) (f (l 12) (l 2))) (l 8))) (f (l 5) (l 14))))),
(f (l 8) (f (f (f (f (f (l 15) (f (l 2) (l 10))) (f (l 12) (l 3))) (f (f (f (f (f (l 13) (l 4)) (f (f (f (l 1) (l 9)) (l 0)) (f (l 6) (l 14)))) (l 17)) (l 7)) (l 16))) (l 5)) (l 11)))] (by decide +kernel)
def part624 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part624 : Found part624 :=
  batch [
(f (f (f (f (f (f (f (f (f (l 10) (f (l 2) (l 12))) (l 7)) (l 17)) (l 5)) (l 13)) (f (l 14) (l 3))) (f (l 4) (l 16))) (f (f (l 1) (l 6)) (l 15))) (f (l 8) (f (f (l 0) (l 11)) (l 9)))),
(f (f (l 2) (f (f (f (f (f (f (l 13) (f (l 11) (f (l 15) (l 0)))) (l 4)) (f (f (f (f (l 16) (f (f (l 12) (l 1)) (l 10))) (l 5)) (l 14)) (l 7))) (l 17)) (l 6)) (l 8))) (f (l 9) (l 3))),
(f (f (f (l 14) (f (l 15) (f (l 8) (f (l 9) (f (l 13) (l 2)))))) (l 5)) (f (f (l 16) (f (l 1) (l 6))) (f (f (f (f (l 10) (f (l 0) (l 11))) (f (l 17) (l 3))) (f (l 12) (l 7))) (l 4)))),
(f (l 13) (f (f (l 2) (f (f (l 17) (f (f (l 10) (l 6)) (l 0))) (f (f (f (f (l 5) (f (f (l 7) (f (l 9) (l 11))) (l 15))) (l 12)) (f (f (l 16) (l 8)) (f (l 4) (l 1)))) (l 14)))) (l 3)))] (by decide +kernel)
def part628 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part628 : Found part628 :=
  batch [
(f (f (f (l 16) (l 10)) (l 11)) (f (f (f (f (l 5) (f (l 15) (l 1))) (f (l 9) (f (f (l 7) (f (f (f (l 13) (f (f (l 0) (l 6)) (f (l 2) (l 17)))) (l 4)) (l 14))) (l 8)))) (l 12)) (l 3))),
(f (f (l 11) (l 1)) (f (l 10) (f (l 3) (f (f (f (l 14) (f (f (l 2) (f (l 4) (l 12))) (f (l 8) (l 17)))) (f (f (l 13) (f (l 5) (f (f (l 6) (f (l 0) (l 9))) (l 15)))) (l 7))) (l 16))))),
(f (f (l 1) (l 13)) (f (l 11) (f (f (f (l 16) (l 7)) (f (f (l 8) (f (f (l 12) (l 4)) (f (l 9) (l 14)))) (f (f (f (l 6) (f (f (l 0) (f (l 2) (l 10))) (l 17))) (l 5)) (l 15)))) (l 3)))),
(f (l 4) (f (f (l 17) (f (f (l 13) (f (l 5) (f (l 15) (f (l 7) (f (f (l 2) (l 12)) (l 9)))))) (f (l 6) (f (f (f (l 3) (f (f (l 14) (l 1)) (l 0))) (f (l 11) (l 8))) (l 16))))) (l 10)))] (by decide +kernel)
def part632 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part632 : Found part632 :=
  batch [
(f (l 5) (f (f (f (f (l 6) (f (l 13) (f (l 15) (f (l 9) (l 4))))) (f (f (f (l 2) (l 11)) (l 10)) (f (l 8) (l 17)))) (f (f (l 14) (f (f (l 0) (l 3)) (l 1))) (f (l 7) (l 12)))) (l 16))),
(f (l 13) (f (f (l 5) (l 10)) (f (f (f (f (l 6) (f (l 12) (f (l 15) (f (f (l 2) (l 9)) (l 0))))) (l 17)) (f (f (f (l 1) (f (l 7) (l 14))) (f (l 11) (l 4))) (f (l 3) (l 16)))) (l 8)))),
(f (f (l 5) (f (f (f (f (f (l 3) (l 15)) (f (l 1) (f (l 8) (l 9)))) (l 6)) (f (l 13) (f (f (l 4) (f (l 11) (f (l 12) (l 0)))) (l 17)))) (l 16))) (f (l 7) (f (l 14) (f (l 10) (l 2))))),
(f (f (l 8) (f (l 13) (f (l 17) (f (f (l 3) (f (f (l 6) (f (l 16) (f (l 11) (l 1)))) (f (l 5) (l 12)))) (f (f (l 14) (l 9)) (l 7)))))) (f (f (l 4) (l 15)) (f (l 0) (f (l 10) (l 2)))))] (by decide +kernel)
def part636 := [
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (l 2)) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))]
theorem ok_part636 : Found part636 :=
  batch [
(f (l 10) (f (l 5) (f (f (l 7) (f (l 15) (f (f (l 16) (f (f (f (l 17) (l 8)) (f (l 2) (l 9))) (f (f (f (l 1) (f (l 3) (l 11))) (f (l 6) (l 14))) (f (l 4) (l 12))))) (l 13)))) (l 0)))),
(f (f (l 17) (f (f (l 11) (l 2)) (l 0))) (f (f (f (l 5) (f (f (f (l 3) (f (l 14) (f (f (l 12) (l 8)) (l 9)))) (f (f (l 4) (l 16)) (f (l 10) (f (l 13) (l 1))))) (l 6))) (l 15)) (l 7))),
(f (f (l 6) (f (f (l 0) (l 3)) (l 1))) (f (l 15) (f (f (f (l 5) (l 12)) (l 11)) (f (f (f (f (l 14) (f (f (f (l 17) (l 2)) (f (l 7) (l 9))) (l 13))) (f (l 4) (l 16))) (l 8)) (l 10))))),
(f (f (f (f (l 10) (l 14)) (f (l 8) (l 16))) (f (l 7) (f (f (l 5) (f (f (l 12) (l 1)) (l 9))) (l 17)))) (f (f (l 13) (l 3)) (f (l 4) (f (f (l 6) (f (f (l 2) (l 11)) (l 0))) (l 15)))))] (by decide +kernel)
def cert031 := ((part620 ++ part624) ++ (part628 ++ (part632 ++ part636)))
theorem ok_cert031 : Found cert031 := (Six.append (Six.append ok_part620 ok_part624) (Six.append ok_part628 (Six.append ok_part632 ok_part636)))
end Six
