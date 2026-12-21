import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part260 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part260 : Found part260 :=
  batch [
(f (f (l 0) (f (l 10) (l 1))) (f (f (l 15) (f (f (l 4) (l 14)) (f (f (f (l 16) (f (l 8) (l 12))) (f (f (l 7) (f (f (l 17) (l 2)) (l 9))) (l 5))) (f (f (l 13) (l 3)) (l 11))))) (l 6))),
(f (l 10) (f (f (l 13) (f (f (l 7) (l 11)) (f (f (l 2) (f (f (f (l 8) (f (l 16) (f (l 0) (l 9)))) (f (f (f (l 15) (l 5)) (l 3)) (f (f (l 14) (l 4)) (l 12)))) (l 6))) (l 17)))) (l 1))),
(f (l 7) (f (f (f (l 14) (f (f (l 2) (f (l 5) (l 9))) (l 4))) (f (f (l 8) (f (f (l 10) (f (l 0) (l 11))) (l 16))) (l 15))) (f (f (l 12) (f (l 6) (l 13))) (f (f (l 3) (l 1)) (l 17))))),
(f (f (f (l 17) (l 8)) (f (f (l 12) (l 9)) (l 2))) (f (f (f (f (f (l 5) (l 0)) (f (l 16) (l 3))) (l 11)) (f (f (l 7) (l 13)) (f (l 15) (f (f (l 10) (l 4)) (l 1))))) (f (l 14) (l 6))))] (by decide +kernel)
def part264 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part264 : Found part264 :=
  batch [
(f (f (l 8) (f (f (f (f (f (l 11) (f (l 10) (f (l 1) (l 14)))) (l 6)) (l 5)) (l 17)) (f (l 16) (f (f (l 7) (f (l 15) (f (f (l 13) (l 2)) (l 0)))) (l 4))))) (f (l 9) (f (l 12) (l 3)))),
(f (f (f (l 16) (l 5)) (f (l 12) (f (f (l 15) (f (f (l 10) (l 2)) (l 0))) (l 6)))) (f (f (l 4) (f (f (l 7) (f (f (l 13) (l 3)) (l 1))) (l 17))) (f (f (l 8) (f (l 9) (l 11))) (l 14)))),
(f (l 11) (f (f (l 15) (f (f (l 8) (l 14)) (f (f (l 5) (f (l 0) (f (l 9) (l 3)))) (l 17)))) (f (f (f (l 2) (f (l 1) (l 4))) (f (l 7) (f (f (l 16) (f (l 12) (l 10))) (l 13)))) (l 6)))),
(f (l 1) (f (f (l 5) (f (f (l 12) (f (f (f (f (f (l 11) (l 16)) (f (l 4) (f (l 3) (f (l 8) (l 13))))) (f (l 14) (f (l 0) (f (l 6) (l 10))))) (f (l 17) (l 7))) (l 2))) (l 15))) (l 9)))] (by decide +kernel)
def part268 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part268 : Found part268 :=
  batch [
(f (f (l 4) (f (f (l 6) (l 14)) (f (f (f (l 15) (f (f (f (l 2) (f (f (l 0) (f (l 1) (l 11))) (l 5))) (f (l 7) (l 16))) (l 13))) (f (l 10) (l 12))) (l 17)))) (f (f (l 3) (l 9)) (l 8))),
(f (l 15) (f (f (l 10) (f (f (l 2) (f (f (f (f (f (f (l 8) (f (f (l 14) (f (l 6) (f (l 0) (f (l 1) (l 13))))) (l 5))) (l 7)) (l 11)) (l 16)) (f (l 17) (l 3))) (l 12))) (l 4))) (l 9))),
(f (l 14) (f (f (f (f (f (f (f (l 3) (l 1)) (f (l 15) (l 6))) (f (l 5) (l 13))) (f (f (f (f (l 0) (l 17)) (f (l 10) (l 4))) (f (l 12) (l 2))) (l 8))) (l 16)) (f (l 11) (l 7))) (l 9))),
(f (l 6) (f (f (f (f (f (l 17) (l 10)) (l 13)) (f (f (f (l 16) (l 5)) (f (l 9) (f (l 1) (l 12)))) (l 2))) (l 7)) (f (f (l 11) (f (f (f (l 15) (f (l 0) (l 4))) (l 3)) (l 14))) (l 8))))] (by decide +kernel)
def part272 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part272 : Found part272 :=
  batch [
(f (l 3) (f (f (l 11) (f (f (f (l 8) (l 14)) (f (l 2) (f (f (l 4) (f (f (l 0) (l 13)) (l 10))) (l 15)))) (f (l 16) (f (f (f (f (l 9) (l 5)) (f (l 12) (l 1))) (l 7)) (l 6))))) (l 17))),
(f (f (f (l 0) (l 5)) (f (l 1) (l 15))) (f (l 11) (f (f (f (f (l 7) (f (f (f (f (l 12) (l 3)) (f (l 14) (f (f (f (l 2) (l 13)) (l 9)) (l 6)))) (l 17)) (l 16))) (l 8)) (l 4)) (l 10)))),
(f (f (l 5) (f (f (f (f (l 7) (f (f (l 4) (l 11)) (f (l 17) (l 2)))) (f (f (l 15) (f (l 9) (f (l 12) (l 3)))) (l 13))) (l 16)) (f (l 14) (l 8)))) (f (l 6) (f (l 0) (f (l 10) (l 1))))),
(f (f (f (l 11) (l 0)) (l 9)) (f (f (l 5) (l 15)) (f (f (f (f (f (f (l 10) (f (l 17) (l 1))) (l 2)) (f (f (l 8) (l 12)) (l 14))) (l 6)) (l 7)) (f (l 16) (f (l 3) (f (l 4) (l 13)))))))] (by decide +kernel)
def part276 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (l 9) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part276 : Found part276 :=
  batch [
(f (l 15) (f (f (f (l 7) (f (f (f (l 14) (l 3)) (f (l 5) (f (f (l 1) (l 13)) (l 9)))) (l 12))) (l 16)) (f (f (l 10) (l 6)) (f (f (f (l 11) (l 2)) (f (f (l 4) (l 17)) (l 0))) (l 8))))),
(f (f (f (f (l 4) (f (f (l 15) (f (l 0) (l 13))) (l 5))) (l 8)) (f (l 11) (l 6))) (f (f (f (l 7) (l 14)) (f (l 10) (f (l 3) (f (l 9) (f (l 16) (l 1)))))) (f (f (l 12) (l 2)) (l 17)))),
(f (f (f (f (l 14) (f (f (f (f (l 12) (f (l 11) (l 13))) (f (l 15) (l 5))) (l 4)) (l 7))) (f (l 16) (l 6))) (l 17)) (f (f (l 10) (l 3)) (f (f (f (l 0) (l 1)) (f (l 9) (l 2))) (l 8)))),
(f (f (f (f (l 7) (f (l 16) (f (f (f (l 8) (f (f (f (l 17) (f (l 0) (l 12))) (l 4)) (l 2))) (f (l 14) (l 6))) (f (f (l 10) (l 11)) (f (l 13) (l 5)))))) (l 15)) (l 1)) (f (l 9) (l 3)))] (by decide +kernel)
def cert013 := ((part260 ++ part264) ++ (part268 ++ (part272 ++ part276)))
theorem ok_cert013 : Found cert013 := (Six.append (Six.append ok_part260 ok_part264) (Six.append ok_part268 (Six.append ok_part272 ok_part276)))
end Six
