import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part180 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part180 : Found part180 :=
  batch [
(f (f (l 11) (l 2)) (f (f (l 8) (f (l 5) (f (f (f (l 15) (f (f (f (f (l 1) (f (l 10) (l 4))) (l 13)) (l 12)) (f (l 7) (f (f (l 3) (l 9)) (l 16))))) (l 17)) (f (l 14) (l 6))))) (l 0))),
(f (l 11) (f (l 9) (f (f (f (f (f (l 4) (l 14)) (f (f (f (f (l 13) (l 0)) (l 3)) (f (f (l 17) (f (l 6) (f (l 1) (f (l 2) (l 12))))) (l 8))) (l 5))) (l 15)) (f (l 7) (l 16))) (l 10)))),
(f (f (f (f (l 16) (f (l 1) (l 9))) (l 6)) (l 4)) (f (f (f (f (f (l 17) (l 3)) (f (l 13) (f (f (l 10) (f (l 12) (l 0))) (l 8)))) (f (f (l 5) (f (l 2) (l 14))) (l 15))) (l 7)) (l 11))),
(f (l 11) (f (f (f (l 9) (l 6)) (f (f (f (f (f (f (l 7) (f (l 13) (f (f (l 10) (l 0)) (l 14)))) (f (l 16) (l 4))) (f (f (l 12) (l 5)) (f (l 15) (l 2)))) (l 17)) (l 8)) (l 3))) (l 1)))] (by decide +kernel)
def part184 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part184 : Found part184 :=
  batch [
(f (l 2) (f (l 11) (f (f (f (f (l 3) (f (f (f (f (l 13) (f (f (l 9) (l 4)) (l 14))) (f (l 12) (f (f (f (l 6) (l 17)) (f (l 10) (l 1))) (l 7)))) (l 16)) (l 8))) (l 15)) (l 5)) (l 0)))),
(f (f (l 16) (f (f (f (f (f (l 17) (f (l 0) (f (l 1) (l 12)))) (l 7)) (f (l 13) (l 3))) (l 5)) (f (l 8) (f (l 15) (l 11))))) (f (f (l 10) (f (f (l 9) (l 6)) (f (l 14) (l 2)))) (l 4))),
(f (f (f (l 15) (l 5)) (f (l 10) (l 9))) (f (f (l 4) (l 12)) (f (f (f (f (f (l 7) (l 11)) (f (l 14) (l 1))) (l 3)) (f (f (f (f (l 2) (l 0)) (f (l 6) (l 16))) (l 13)) (l 8))) (l 17)))),
(f (l 10) (f (f (f (f (f (f (l 12) (l 7)) (f (l 17) (l 11))) (l 4)) (f (f (l 15) (l 8)) (f (f (f (l 6) (f (f (l 9) (l 1)) (l 0))) (f (l 3) (l 14))) (l 16)))) (f (l 13) (l 2))) (l 5)))] (by decide +kernel)
def part188 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part188 : Found part188 :=
  batch [
(f (f (l 7) (l 2)) (f (f (l 13) (f (l 10) (l 3))) (f (f (l 16) (f (f (l 8) (l 15)) (f (f (f (l 9) (l 4)) (l 17)) (f (l 12) (f (f (l 14) (l 6)) (f (f (l 1) (l 11)) (l 0))))))) (l 5)))),
(f (f (f (l 10) (l 14)) (l 8)) (f (f (l 17) (f (f (l 9) (l 16)) (f (f (l 7) (f (l 2) (l 4))) (f (l 5) (f (l 15) (f (l 11) (l 13))))))) (f (f (l 6) (f (l 0) (f (l 12) (l 1)))) (l 3)))),
(f (f (l 14) (f (l 1) (f (l 2) (l 10)))) (f (l 7) (f (f (l 17) (f (l 16) (f (f (l 9) (f (l 13) (l 3))) (f (f (l 8) (f (l 5) (f (f (l 11) (f (l 0) (l 12))) (l 15)))) (l 6))))) (l 4)))),
(f (f (l 14) (l 6)) (f (f (f (f (f (f (f (f (l 12) (l 8)) (f (f (l 17) (l 1)) (l 0))) (f (l 4) (l 15))) (l 5)) (l 7)) (f (l 11) (f (l 9) (l 16)))) (f (l 13) (l 3))) (f (l 10) (l 2))))] (by decide +kernel)
def part192 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part192 : Found part192 :=
  batch [
(f (f (f (l 14) (l 7)) (f (l 6) (f (f (f (l 8) (f (f (l 1) (l 13)) (l 0))) (f (f (l 12) (l 3)) (l 16))) (l 15)))) (f (f (l 5) (f (f (l 17) (f (f (l 11) (l 4)) (l 2))) (l 10))) (l 9))),
(f (l 9) (f (f (l 12) (f (l 6) (f (f (l 15) (f (f (f (f (f (f (f (l 1) (f (l 11) (l 4))) (f (l 16) (l 5))) (l 13)) (l 17)) (l 7)) (l 8)) (f (f (l 2) (l 10)) (l 0)))) (l 3)))) (l 14))),
(f (f (l 16) (f (l 5) (f (f (f (f (l 15) (f (l 6) (l 11))) (f (f (l 17) (f (f (f (l 14) (f (l 1) (f (l 2) (l 0)))) (l 8)) (f (l 3) (l 12)))) (l 13))) (l 7)) (l 4)))) (f (l 10) (l 9))),
(f (l 11) (f (l 9) (f (l 15) (f (f (f (f (l 13) (f (f (l 17) (l 8)) (l 2))) (f (f (l 3) (l 14)) (l 10))) (f (f (f (f (f (l 1) (l 16)) (l 0)) (f (l 12) (l 7))) (l 4)) (l 5))) (l 6)))))] (by decide +kernel)
def part196 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part196 : Found part196 :=
  batch [
(f (f (l 14) (f (l 3) (l 12))) (f (f (l 7) (f (l 17) (f (l 0) (f (l 10) (l 1))))) (f (f (f (l 4) (f (l 8) (f (l 16) (f (l 2) (l 13))))) (l 5)) (f (f (l 11) (l 6)) (f (l 15) (l 9)))))),
(f (l 1) (f (f (l 9) (f (l 15) (f (l 8) (f (f (f (f (l 7) (l 14)) (f (f (f (l 12) (l 13)) (f (l 3) (f (f (l 5) (f (f (l 10) (l 2)) (l 0))) (l 17)))) (l 16))) (l 6)) (l 4))))) (l 11))),
(f (f (l 15) (l 5)) (f (f (f (l 10) (l 3)) (l 2)) (f (l 8) (f (l 12) (f (f (f (l 0) (l 7)) (f (f (l 6) (f (f (l 11) (f (l 14) (l 9))) (l 13))) (f (f (l 1) (l 4)) (l 16)))) (l 17)))))),
(f (l 16) (f (f (l 0) (f (l 7) (l 14))) (f (f (f (f (f (f (f (l 2) (f (l 13) (l 4))) (f (l 5) (f (f (l 12) (l 10)) (l 11)))) (l 17)) (l 8)) (l 6)) (f (f (l 1) (l 15)) (l 9))) (l 3))))] (by decide +kernel)
def cert009 := ((part180 ++ part184) ++ (part188 ++ (part192 ++ part196)))
theorem ok_cert009 : Found cert009 := (Six.append (Six.append ok_part180 ok_part184) (Six.append ok_part188 (Six.append ok_part192 ok_part196)))
end Six
