import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part220 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part220 : Found part220 :=
  batch [
(f (f (l 2) (l 14)) (f (f (l 5) (f (f (l 17) (f (f (f (l 16) (l 3)) (f (f (f (l 4) (f (l 0) (f (l 6) (l 9)))) (l 15)) (l 13))) (f (f (f (l 12) (l 10)) (l 11)) (l 7)))) (l 8))) (l 1))),
(f (f (f (l 3) (f (l 9) (f (l 1) (l 12)))) (f (l 15) (l 7))) (f (f (f (f (f (f (l 10) (f (l 0) (l 11))) (l 14)) (f (l 5) (l 13))) (l 8)) (f (l 16) (l 6))) (f (l 2) (f (l 17) (l 4))))),
(f (f (l 1) (f (l 2) (l 10))) (f (f (l 8) (f (l 15) (f (f (l 7) (f (l 16) (f (f (l 17) (f (f (l 13) (l 5)) (l 12))) (f (f (l 6) (l 14)) (f (l 0) (f (l 9) (l 4))))))) (l 11)))) (l 3))),
(f (l 12) (f (f (l 10) (f (f (l 8) (f (l 17) (f (f (l 3) (f (l 13) (f (l 1) (l 7)))) (f (f (f (f (l 0) (f (l 5) (l 14))) (f (f (l 2) (l 11)) (l 6))) (l 16)) (l 15))))) (l 4))) (l 9)))] (by decide +kernel)
def part224 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part224 : Found part224 :=
  batch [
(f (l 7) (f (f (f (f (f (l 16) (f (f (l 17) (f (l 5) (f (f (l 12) (f (f (l 1) (f (l 10) (l 2))) (l 15))) (l 6)))) (f (l 9) (f (l 13) (l 4))))) (l 8)) (f (l 14) (l 3))) (l 0)) (l 11))),
(f (f (f (f (l 11) (l 2)) (l 3)) (l 15)) (f (f (f (f (f (f (l 6) (l 10)) (l 0)) (f (l 14) (l 5))) (f (l 7) (l 12))) (f (l 16) (l 8))) (f (l 13) (f (f (f (l 9) (l 4)) (l 1)) (l 17))))),
(f (f (f (f (l 11) (f (f (l 12) (l 0)) (l 9))) (l 7)) (f (l 4) (l 16))) (f (f (l 3) (f (f (f (l 1) (l 8)) (l 2)) (l 15))) (f (f (f (l 6) (l 17)) (f (l 10) (f (l 13) (l 5)))) (l 14)))),
(f (l 10) (f (f (f (l 14) (l 7)) (f (f (f (f (l 4) (f (l 8) (f (f (l 3) (f (l 1) (f (l 2) (l 9)))) (l 15)))) (f (f (l 6) (f (l 11) (l 12))) (l 16))) (l 17)) (l 5))) (f (l 13) (l 0))))] (by decide +kernel)
def part228 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part228 : Found part228 :=
  batch [
(f (f (l 16) (f (f (f (l 14) (f (l 11) (f (f (f (f (l 1) (l 0)) (l 7)) (f (l 17) (l 4))) (f (l 3) (f (l 10) (l 15)))))) (l 13)) (l 8))) (f (l 5) (f (f (f (l 2) (l 12)) (l 9)) (l 6)))),
(f (f (f (l 15) (l 8)) (f (l 6) (f (l 7) (f (f (f (l 17) (f (l 11) (f (l 1) (l 13)))) (l 5)) (l 14))))) (f (f (l 10) (f (l 4) (f (l 2) (l 12)))) (f (l 16) (f (l 3) (f (l 9) (l 0)))))),
(f (l 10) (f (l 9) (f (f (l 12) (f (f (f (l 17) (l 5)) (f (f (f (f (l 13) (l 6)) (f (l 0) (l 16))) (l 4)) (f (l 7) (f (f (f (l 11) (l 2)) (l 1)) (f (l 15) (l 3)))))) (l 8))) (l 14)))),
(f (l 11) (f (f (l 0) (f (f (f (f (f (f (l 12) (f (f (l 6) (l 15)) (l 1))) (l 3)) (f (f (l 13) (l 8)) (f (f (l 16) (l 9)) (f (l 10) (l 5))))) (l 17)) (f (l 7) (l 14))) (l 4))) (l 2)))] (by decide +kernel)
def part232 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part232 : Found part232 :=
  batch [
(f (l 6) (f (f (f (l 0) (l 2)) (f (f (l 15) (f (l 7) (f (l 16) (f (l 8) (f (f (f (l 14) (l 3)) (f (l 9) (l 12))) (f (f (f (l 1) (l 13)) (l 10)) (l 5))))))) (f (l 4) (l 17)))) (l 11))),
(f (f (l 15) (f (f (l 3) (f (l 16) (f (f (f (f (l 10) (l 7)) (f (l 14) (f (l 4) (f (f (l 12) (l 2)) (l 9))))) (l 6)) (l 17)))) (f (l 5) (l 13)))) (f (f (l 0) (f (l 1) (l 11))) (l 8))),
(f (f (f (f (l 3) (f (l 2) (l 10))) (f (l 16) (l 7))) (f (f (l 12) (l 5)) (l 15))) (f (f (l 6) (f (l 11) (l 14))) (f (f (f (f (l 9) (l 1)) (l 0)) (f (l 17) (l 8))) (f (l 4) (l 13))))),
(f (l 11) (f (f (l 2) (f (f (l 7) (f (f (f (l 6) (l 12)) (l 14)) (f (f (f (f (l 13) (l 8)) (f (l 9) (f (l 15) (l 1)))) (l 4)) (f (f (l 16) (f (l 10) (l 0))) (l 3))))) (l 17))) (l 5)))] (by decide +kernel)
def part236 := [
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (l 9) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part236 : Found part236 :=
  batch [
(f (l 9) (f (f (f (f (f (f (f (l 13) (f (f (l 1) (f (l 14) (l 2))) (l 4))) (l 8)) (f (l 11) (f (l 3) (l 17)))) (f (f (l 5) (l 16)) (f (l 12) (l 7)))) (l 6)) (l 10)) (f (l 0) (l 15)))),
(f (l 11) (f (f (f (f (f (l 4) (l 13)) (f (l 9) (f (l 15) (l 0)))) (f (l 7) (l 17))) (f (f (f (l 8) (l 16)) (f (f (l 1) (f (l 12) (l 2))) (l 3))) (f (l 5) (l 10)))) (f (l 6) (l 14)))),
(f (f (l 11) (l 1)) (f (l 9) (f (l 3) (f (f (l 8) (f (f (f (f (l 2) (l 16)) (f (l 12) (l 4))) (f (f (f (l 7) (f (l 0) (l 10))) (f (l 5) (l 13))) (f (l 6) (l 17)))) (l 14))) (l 15))))),
(f (f (l 4) (f (l 16) (f (l 8) (f (l 1) (f (l 11) (l 2)))))) (f (f (f (l 13) (l 6)) (f (l 7) (f (f (l 15) (l 9)) (f (l 12) (l 5))))) (f (l 17) (f (l 14) (f (l 3) (f (l 10) (l 0)))))))] (by decide +kernel)
def cert011 := ((part220 ++ part224) ++ (part228 ++ (part232 ++ part236)))
theorem ok_cert011 : Found cert011 := (Six.append (Six.append ok_part220 ok_part224) (Six.append ok_part228 (Six.append ok_part232 ok_part236)))
end Six
