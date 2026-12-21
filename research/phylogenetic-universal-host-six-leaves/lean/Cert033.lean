import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part660 := [
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part660 : Found part660 :=
  batch [
(f (l 16) (f (f (f (f (l 7) (f (f (l 5) (f (l 10) (l 0))) (f (l 2) (l 14)))) (f (f (f (l 4) (l 17)) (f (f (l 13) (f (l 1) (l 9))) (f (l 12) (l 6)))) (l 15))) (f (l 3) (l 11))) (l 8))),
(f (f (f (f (f (f (l 6) (l 9)) (f (l 16) (l 0))) (f (l 12) (l 2))) (f (f (f (l 1) (l 15)) (l 10)) (l 11))) (l 7)) (f (f (f (l 17) (f (l 3) (f (l 13) (l 4)))) (l 8)) (f (l 14) (l 5)))),
(f (f (f (l 8) (l 13)) (f (f (f (f (l 7) (l 14)) (f (l 12) (f (f (l 5) (f (l 9) (f (l 17) (l 0)))) (l 2)))) (f (l 15) (l 3))) (l 6))) (f (f (l 10) (f (l 16) (l 4))) (f (l 11) (l 1)))),
(f (f (f (f (f (l 12) (f (l 7) (f (f (f (l 15) (l 5)) (l 10)) (l 3)))) (f (l 6) (l 16))) (f (l 17) (l 8))) (l 0)) (f (f (l 9) (f (l 14) (l 2))) (f (f (l 11) (f (l 1) (l 13))) (l 4))))] (by decide +kernel)
def part664 := [
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part664 : Found part664 :=
  batch [
(f (f (l 4) (l 13)) (f (l 11) (f (f (l 9) (f (l 3) (l 16))) (f (l 8) (f (f (f (f (f (f (f (l 15) (l 5)) (f (l 0) (f (l 10) (l 6)))) (l 12)) (l 17)) (f (l 14) (l 7))) (l 2)) (l 1)))))),
(f (l 15) (f (f (l 11) (f (l 12) (l 2))) (f (l 6) (f (f (f (l 8) (f (f (f (l 7) (l 13)) (f (l 10) (f (l 17) (l 3)))) (f (f (l 0) (f (l 9) (l 4))) (l 1)))) (f (l 5) (l 16))) (l 14))))),
(f (f (f (f (f (f (l 8) (f (l 11) (f (l 3) (l 13)))) (l 15)) (f (f (f (l 16) (f (f (l 6) (f (l 0) (l 10))) (l 2))) (l 12)) (l 7))) (f (f (l 17) (l 1)) (l 5))) (l 14)) (f (l 9) (l 4))),
(f (f (f (f (f (f (f (l 0) (f (l 10) (l 1))) (f (l 5) (l 16))) (f (l 4) (l 12))) (l 7)) (f (l 6) (l 15))) (f (l 2) (l 13))) (f (f (l 9) (f (l 17) (l 3))) (f (l 14) (f (l 11) (l 8)))))] (by decide +kernel)
def part668 := [
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))]
theorem ok_part668 : Found part668 :=
  batch [
(f (f (f (f (f (f (l 0) (l 9)) (l 1)) (l 12)) (l 8)) (l 16)) (f (l 17) (f (f (f (f (f (f (l 4) (f (f (f (l 5) (l 11)) (l 3)) (l 15))) (l 14)) (f (l 7) (l 13))) (l 6)) (l 10)) (l 2)))),
(f (f (l 6) (f (l 17) (f (l 8) (f (f (f (l 10) (l 13)) (f (l 5) (l 14))) (l 2))))) (f (f (f (l 3) (l 16)) (l 12)) (f (f (l 1) (f (f (l 11) (f (l 0) (f (l 4) (l 15)))) (l 9))) (l 7)))),
(f (f (l 14) (f (l 11) (f (f (f (f (f (f (l 12) (l 8)) (l 0)) (f (l 17) (l 2))) (f (l 6) (l 13))) (l 15)) (l 7)))) (f (f (f (l 10) (l 5)) (f (l 3) (l 16))) (f (f (l 4) (l 9)) (l 1)))),
(f (l 15) (f (f (f (f (l 6) (f (l 17) (f (l 0) (f (l 9) (l 2))))) (l 4)) (f (l 7) (l 13))) (f (f (f (l 8) (f (l 10) (f (l 14) (l 3)))) (f (f (l 5) (f (l 12) (l 1))) (l 16))) (l 11))))] (by decide +kernel)
def part672 := [
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part672 : Found part672 :=
  batch [
(f (f (f (l 12) (f (l 17) (l 5))) (l 1)) (f (l 13) (f (l 7) (f (f (f (l 10) (f (f (f (l 16) (f (l 11) (l 3))) (f (l 4) (f (f (l 2) (l 14)) (l 0)))) (l 9))) (f (l 15) (l 8))) (l 6))))),
(f (l 13) (f (f (l 9) (f (f (f (f (l 0) (f (l 11) (l 1))) (l 17)) (l 6)) (f (f (f (f (l 16) (f (l 3) (f (l 4) (l 10)))) (f (f (l 5) (l 12)) (l 14))) (l 8)) (f (l 15) (l 7))))) (l 2))),
(f (f (f (l 8) (f (l 12) (f (l 3) (l 14)))) (f (f (l 1) (l 9)) (f (l 4) (l 15)))) (f (f (f (f (l 16) (f (f (l 0) (f (l 10) (l 2))) (l 6))) (f (l 13) (l 5))) (l 17)) (f (l 7) (l 11)))),
(f (f (f (l 15) (f (f (f (l 5) (l 13)) (f (l 3) (f (l 8) (f (l 14) (f (l 9) (l 10)))))) (l 16))) (l 7)) (f (l 1) (f (f (f (l 12) (l 6)) (f (l 17) (f (l 0) (f (l 11) (l 2))))) (l 4))))] (by decide +kernel)
def part676 := [
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (l 9) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (l 9) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (f (l 1) (f (l 2) (l 3))) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (l 9) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part676 : Found part676 :=
  batch [
(f (f (l 7) (f (l 3) (f (l 2) (f (f (f (l 16) (f (f (f (l 10) (l 6)) (f (l 15) (l 9))) (l 13))) (l 8)) (l 17))))) (f (f (f (l 0) (f (l 5) (l 12))) (l 14)) (f (l 1) (f (l 4) (l 11))))),
(f (f (l 3) (l 17)) (f (l 9) (f (f (l 5) (f (f (f (f (l 6) (f (f (l 14) (l 1)) (l 13))) (f (l 15) (f (l 4) (l 12)))) (l 8)) (f (f (l 7) (f (l 16) (f (l 0) (l 10)))) (l 2)))) (l 11)))),
(f (f (l 5) (f (f (f (l 1) (l 10)) (l 9)) (l 16))) (f (f (l 13) (f (l 14) (l 2))) (f (l 17) (f (f (f (l 4) (f (f (l 7) (l 12)) (f (f (l 3) (l 15)) (l 0)))) (f (l 6) (l 11))) (l 8))))),
(f (f (l 14) (l 1)) (f (f (l 5) (f (f (l 11) (f (l 4) (l 17))) (f (f (f (f (l 0) (f (l 16) (l 2))) (l 12)) (f (l 6) (f (l 13) (f (f (l 9) (f (l 15) (l 3))) (l 8))))) (l 7)))) (l 10)))] (by decide +kernel)
def cert033 := ((part660 ++ part664) ++ (part668 ++ (part672 ++ part676)))
theorem ok_cert033 : Found cert033 := (Six.append (Six.append ok_part660 ok_part664) (Six.append ok_part668 (Six.append ok_part672 ok_part676)))
end Six
