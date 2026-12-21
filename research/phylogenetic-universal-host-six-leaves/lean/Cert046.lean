import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part920 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part920 : Found part920 :=
  batch [
(f (l 16) (f (f (f (f (f (l 7) (f (f (l 2) (l 9)) (l 1))) (l 14)) (f (l 5) (l 12))) (f (f (l 11) (f (l 0) (l 17))) (l 4))) (f (f (f (l 3) (l 15)) (f (l 10) (f (l 6) (l 13)))) (l 8)))),
(f (l 14) (f (f (f (l 5) (f (f (f (l 7) (l 15)) (f (f (f (l 17) (l 8)) (f (l 1) (f (l 11) (l 3)))) (f (l 13) (l 6)))) (f (l 4) (f (f (l 0) (l 12)) (l 10))))) (l 16)) (f (l 9) (l 2)))),
(f (f (f (f (l 17) (l 6)) (f (l 2) (l 12))) (f (l 9) (l 5))) (f (f (f (l 15) (l 4)) (f (l 16) (f (f (l 8) (f (l 11) (f (l 1) (l 13)))) (f (f (l 10) (f (l 14) (l 0))) (l 7))))) (l 3))),
(f (f (l 9) (l 3)) (f (l 1) (f (f (f (f (l 16) (l 6)) (f (f (l 8) (f (f (f (l 14) (f (l 0) (f (l 10) (l 2)))) (l 13)) (l 5))) (f (f (l 17) (l 12)) (l 4)))) (f (l 11) (l 7))) (l 15))))] (by decide +kernel)
def part924 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))]
theorem ok_part924 : Found part924 :=
  batch [
(f (f (l 3) (f (l 10) (l 13))) (f (f (l 17) (f (f (l 11) (f (l 16) (l 8))) (f (f (f (f (l 1) (f (l 2) (l 12))) (f (l 6) (l 15))) (l 4)) (l 14)))) (f (l 5) (f (l 0) (f (l 9) (l 7)))))),
(f (f (f (f (l 4) (l 17)) (f (f (l 2) (l 9)) (l 1))) (f (f (f (f (f (f (l 16) (f (l 7) (f (f (l 13) (l 0)) (l 10)))) (l 5)) (l 6)) (l 8)) (l 12)) (l 15))) (f (l 11) (f (l 3) (l 14)))),
(f (l 16) (f (f (f (f (l 11) (f (f (l 6) (l 9)) (f (f (l 2) (l 15)) (l 0)))) (l 5)) (f (f (f (f (l 12) (f (l 1) (l 13))) (f (l 8) (l 14))) (f (l 17) (l 4))) (l 7))) (f (l 3) (l 10)))),
(f (f (f (l 0) (f (l 2) (l 9))) (l 13)) (f (f (f (l 16) (f (f (l 15) (f (f (f (l 7) (f (l 5) (f (l 11) (f (l 12) (f (f (l 14) (l 1)) (l 10)))))) (l 4)) (l 17))) (l 6))) (l 8)) (l 3)))] (by decide +kernel)
def part928 := [
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part928 : Found part928 :=
  batch [
(f (l 1) (f (f (f (f (f (l 5) (l 16)) (f (l 10) (l 11))) (l 13)) (f (l 15) (f (f (l 7) (l 17)) (f (f (f (f (l 3) (l 14)) (f (l 8) (l 0))) (f (f (l 4) (l 12)) (l 9))) (l 6))))) (l 2))),
(f (f (l 17) (f (f (f (l 1) (l 13)) (l 10)) (f (f (f (l 4) (l 11)) (l 15)) (l 3)))) (f (f (f (f (l 14) (l 9)) (f (l 12) (l 6))) (f (l 7) (f (f (l 5) (f (l 0) (l 2))) (l 16)))) (l 8))),
(f (f (l 1) (l 11)) (f (l 10) (f (l 5) (f (l 3) (f (f (f (l 13) (f (f (f (l 0) (f (l 8) (l 9))) (l 4)) (l 16))) (f (f (f (l 12) (f (l 15) (l 2))) (f (l 14) (l 6))) (l 17))) (l 7)))))),
(f (f (f (l 13) (l 8)) (f (f (f (f (f (f (l 6) (f (f (l 2) (l 11)) (l 10))) (l 16)) (f (f (l 1) (f (l 12) (l 4))) (l 14))) (l 7)) (f (l 15) (l 5))) (l 17))) (f (l 0) (f (l 3) (l 9))))] (by decide +kernel)
def part932 := [
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part932 : Found part932 :=
  batch [
(f (f (f (f (f (f (l 14) (f (f (f (f (l 9) (l 1)) (l 6)) (f (l 17) (l 2))) (l 13))) (f (l 8) (l 16))) (f (f (l 12) (l 3)) (l 10))) (l 7)) (f (l 5) (l 15))) (f (f (l 4) (l 11)) (l 0))),
(f (l 16) (f (f (f (f (f (f (l 6) (f (l 0) (l 9))) (l 15)) (f (l 2) (l 13))) (f (f (f (l 7) (f (f (l 11) (l 3)) (l 1))) (l 14)) (l 17))) (f (l 8) (f (l 10) (f (l 12) (l 4))))) (l 5))),
(f (f (l 11) (f (l 4) (l 12))) (f (f (l 15) (f (f (l 16) (l 7)) (f (f (l 8) (f (f (l 0) (l 10)) (f (l 3) (l 13)))) (f (l 17) (f (f (l 1) (f (l 9) (l 2))) (f (l 14) (l 6))))))) (l 5))),
(f (f (l 10) (l 5)) (f (f (f (l 17) (f (l 12) (f (f (f (l 11) (f (l 14) (l 1))) (f (l 15) (l 7))) (f (f (l 3) (f (l 16) (f (f (l 9) (l 0)) (f (l 13) (l 4))))) (l 8))))) (l 6)) (l 2)))] (by decide +kernel)
def part936 := [
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part936 : Found part936 :=
  batch [
(f (l 10) (f (f (l 7) (f (f (f (l 17) (f (f (l 13) (f (l 11) (l 3))) (l 6))) (f (l 8) (f (l 12) (f (l 2) (f (f (l 1) (f (l 4) (l 9))) (l 15)))))) (f (l 5) (l 16)))) (f (l 14) (l 0)))),
(f (l 6) (f (f (f (l 16) (f (f (f (l 0) (f (l 3) (l 11))) (f (f (f (l 2) (l 15)) (l 9)) (f (l 13) (l 5)))) (l 7))) (f (f (f (l 14) (l 4)) (f (l 10) (l 1))) (f (l 12) (l 8)))) (l 17))),
(f (f (f (l 9) (f (l 3) (l 14))) (l 16)) (f (f (f (l 6) (f (f (l 2) (f (f (l 0) (f (l 5) (l 11))) (l 13))) (l 7))) (f (l 15) (f (f (f (f (l 4) (l 10)) (l 1)) (l 12)) (l 17)))) (l 8))),
(f (f (f (f (l 7) (f (l 16) (l 10))) (f (f (l 6) (f (l 17) (f (f (l 12) (l 2)) (l 1)))) (f (l 5) (l 13)))) (l 8)) (f (f (l 14) (f (f (l 0) (f (l 3) (l 9))) (f (l 4) (l 15)))) (l 11)))] (by decide +kernel)
def cert046 := ((part920 ++ part924) ++ (part928 ++ (part932 ++ part936)))
theorem ok_cert046 : Found cert046 := (Six.append (Six.append ok_part920 ok_part924) (Six.append ok_part928 (Six.append ok_part932 ok_part936)))
end Six
