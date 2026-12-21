import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part940 := [
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part940 : Found part940 :=
  batch [
(f (f (f (f (f (f (l 12) (l 6)) (l 15)) (f (f (f (f (l 3) (l 16)) (l 1)) (f (f (l 13) (l 4)) (l 10))) (l 8))) (f (l 17) (l 9))) (l 5)) (f (l 7) (f (f (l 0) (f (l 14) (l 2))) (l 11)))),
(f (f (l 7) (f (f (f (f (l 11) (l 13)) (f (l 8) (f (f (f (l 15) (l 5)) (f (l 14) (l 1))) (l 2)))) (l 10)) (l 12))) (f (f (f (l 17) (f (l 0) (f (l 9) (l 3)))) (f (l 6) (l 16))) (l 4))),
(f (f (l 4) (f (f (l 6) (l 14)) (f (l 1) (f (l 3) (l 11))))) (f (f (l 16) (f (f (l 15) (f (l 17) (f (f (f (l 9) (f (l 0) (f (l 13) (l 2)))) (f (l 12) (l 5))) (l 8)))) (l 10))) (l 7))),
(f (l 8) (f (f (f (f (l 17) (l 1)) (f (l 9) (l 5))) (f (l 12) (f (l 13) (l 3)))) (f (f (f (f (f (f (l 4) (f (l 14) (l 0))) (l 2)) (f (l 10) (l 7))) (f (l 11) (l 16))) (l 15)) (l 6))))] (by decide +kernel)
def part944 := [
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part944 : Found part944 :=
  batch [
(f (l 13) (f (f (f (f (l 17) (l 7)) (f (f (l 4) (f (f (l 0) (l 12)) (l 14))) (l 2))) (f (f (l 8) (f (f (f (l 9) (f (l 1) (l 16))) (f (l 5) (l 11))) (f (l 3) (l 15)))) (l 6))) (l 10))),
(f (f (l 14) (f (f (f (f (l 11) (f (l 3) (l 13))) (l 16)) (f (f (l 15) (l 1)) (f (l 9) (l 5)))) (l 8))) (f (f (f (f (l 12) (f (f (l 2) (l 0)) (l 17))) (l 7)) (f (l 4) (l 10))) (l 6))),
(f (f (l 17) (f (l 9) (l 2))) (f (f (f (f (f (f (l 6) (l 15)) (f (f (l 10) (l 3)) (l 0))) (f (l 4) (l 14))) (f (l 8) (f (l 13) (f (l 16) (f (l 1) (l 11)))))) (l 5)) (f (l 7) (l 12)))),
(f (f (f (l 4) (l 17)) (f (f (f (l 15) (f (f (l 10) (l 3)) (l 0))) (l 14)) (l 7))) (f (l 9) (f (f (f (l 12) (l 8)) (f (f (f (l 11) (f (l 1) (l 16))) (f (l 13) (l 5))) (l 2))) (l 6))))] (by decide +kernel)
def part948 := [
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part948 : Found part948 :=
  batch [
(f (l 11) (f (f (f (l 9) (f (f (l 17) (f (f (f (f (l 10) (f (l 1) (l 13))) (l 6)) (l 3)) (l 15))) (f (l 14) (l 8)))) (f (l 4) (f (f (l 7) (l 12)) (f (l 16) (f (l 2) (l 0)))))) (l 5))),
(f (f (f (l 5) (l 17)) (f (l 8) (f (f (l 11) (l 2)) (l 1)))) (f (f (l 6) (f (l 15) (f (f (l 12) (f (l 7) (f (l 10) (f (l 13) (l 0))))) (l 16)))) (f (l 3) (f (l 9) (f (l 14) (l 4)))))),
(f (l 2) (f (f (f (l 7) (f (l 16) (f (l 3) (f (l 5) (l 9))))) (f (f (l 17) (f (l 14) (f (f (l 11) (f (l 1) (l 13))) (l 8)))) (f (l 15) (l 6)))) (f (f (l 10) (f (l 12) (l 0))) (l 4)))),
(f (l 6) (f (f (l 17) (f (l 10) (f (l 3) (l 12)))) (f (f (f (f (l 13) (l 5)) (f (l 9) (l 0))) (f (l 15) (f (l 16) (f (f (f (l 7) (l 11)) (f (f (l 2) (l 14)) (l 1))) (l 4))))) (l 8))))] (by decide +kernel)
def part952 := [
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part952 : Found part952 :=
  batch [
(f (f (l 14) (f (f (l 7) (l 9)) (l 1))) (f (f (f (l 12) (f (l 8) (f (f (f (l 16) (f (f (f (l 15) (f (l 2) (l 0))) (f (l 13) (l 5))) (f (l 17) (l 4)))) (l 10)) (l 11)))) (l 6)) (l 3))),
(f (l 3) (f (f (l 11) (f (l 7) (f (f (f (l 17) (f (f (f (f (f (l 0) (l 10)) (l 15)) (f (l 13) (l 8))) (l 2)) (l 5))) (f (f (l 4) (l 14)) (f (l 1) (f (l 9) (l 6))))) (l 16)))) (l 12))),
(f (f (l 15) (f (f (l 3) (l 12)) (f (l 10) (f (l 7) (l 16))))) (f (f (l 5) (f (f (f (f (f (l 17) (l 0)) (l 11)) (l 14)) (l 8)) (l 4))) (f (l 2) (f (f (f (l 1) (l 13)) (l 9)) (l 6))))),
(f (f (l 6) (l 10)) (f (f (f (l 14) (f (f (l 1) (f (l 9) (l 2))) (l 7))) (f (f (l 16) (l 4)) (l 12))) (f (f (f (l 17) (l 8)) (f (l 11) (f (f (l 0) (l 3)) (l 13)))) (f (l 5) (l 15)))))] (by decide +kernel)
def part956 := [
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part956 : Found part956 :=
  batch [
(f (l 17) (f (f (f (l 9) (l 5)) (f (f (f (l 11) (f (l 2) (l 15))) (f (f (f (l 16) (f (l 7) (l 10))) (f (f (f (l 3) (f (l 4) (l 0))) (f (l 14) (l 6))) (l 12))) (l 8))) (l 13))) (l 1))),
(f (f (l 5) (f (l 16) (f (f (l 8) (f (f (f (l 1) (f (l 3) (l 9))) (f (l 6) (l 14))) (f (l 12) (l 17)))) (l 11)))) (f (f (l 10) (f (l 4) (l 13))) (f (f (l 0) (f (l 15) (l 2))) (l 7)))),
(f (f (l 9) (f (l 14) (l 4))) (f (f (f (f (l 13) (f (f (f (l 0) (f (l 3) (l 10))) (l 15)) (l 7))) (f (l 6) (l 12))) (f (l 5) (l 17))) (f (f (l 16) (f (f (l 11) (l 2)) (l 1))) (l 8)))),
(f (f (l 7) (f (l 17) (l 9))) (f (f (f (l 14) (f (l 11) (l 6))) (f (f (l 4) (l 1)) (l 3))) (f (f (f (f (l 15) (l 2)) (l 12)) (f (f (l 13) (f (l 10) (f (l 0) (l 16)))) (l 8))) (l 5))))] (by decide +kernel)
def cert047 := ((part940 ++ part944) ++ (part948 ++ (part952 ++ part956)))
theorem ok_cert047 : Found cert047 := (Six.append (Six.append ok_part940 ok_part944) (Six.append ok_part948 (Six.append ok_part952 ok_part956)))
end Six
