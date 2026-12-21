import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part960 := [
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part960 : Found part960 :=
  batch [
(f (f (f (f (l 14) (f (l 1) (f (l 11) (l 8)))) (f (l 17) (l 3))) (l 5)) (f (f (l 10) (f (f (l 6) (f (f (l 15) (f (l 0) (f (l 12) (l 2)))) (l 13))) (l 4))) (f (l 9) (f (l 16) (l 7))))),
(f (l 17) (f (f (f (f (f (f (l 5) (f (l 7) (f (f (l 1) (l 12)) (l 9)))) (l 14)) (l 11)) (l 3)) (f (l 16) (f (f (l 13) (f (f (l 15) (l 4)) (f (f (l 6) (l 10)) (l 0)))) (l 8)))) (l 2))),
(f (l 0) (f (f (l 11) (f (l 7) (f (f (f (l 13) (f (l 17) (f (l 6) (f (f (l 10) (l 4)) (l 1))))) (f (f (f (l 2) (l 15)) (f (l 9) (f (l 12) (l 8)))) (l 14))) (l 5)))) (f (l 16) (l 3)))),
(f (f (l 16) (f (f (l 13) (l 2)) (l 1))) (f (f (l 12) (l 8)) (f (l 4) (f (l 9) (f (f (l 10) (f (f (f (f (l 3) (f (l 0) (f (l 5) (l 15)))) (l 11)) (l 17)) (f (l 14) (l 7)))) (l 6))))))] (by decide +kernel)
def part964 := [
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part964 : Found part964 :=
  batch [
(f (f (f (f (f (l 10) (l 16)) (l 5)) (f (f (l 17) (l 7)) (f (f (l 0) (f (l 3) (l 12))) (l 14)))) (f (l 8) (l 9))) (f (f (f (f (l 15) (l 2)) (f (l 6) (l 1))) (l 4)) (f (l 11) (l 13)))),
(f (l 6) (f (f (l 9) (f (f (f (f (f (l 5) (f (l 14) (f (f (l 8) (f (f (l 3) (l 11)) (l 1))) (l 17)))) (f (f (f (l 16) (l 0)) (f (l 10) (l 7))) (l 2))) (l 13)) (l 4)) (l 15))) (l 12))),
(f (f (l 15) (f (l 3) (f (f (l 1) (l 9)) (l 5)))) (f (f (f (f (l 16) (f (f (l 14) (f (f (l 4) (l 11)) (l 0))) (l 2))) (f (l 8) (l 13))) (l 6)) (f (f (l 12) (l 10)) (f (l 7) (l 17))))),
(f (f (f (l 2) (l 13)) (f (f (f (l 7) (f (f (l 3) (f (f (l 9) (l 15)) (l 5))) (l 12))) (f (l 17) (f (f (l 14) (l 6)) (f (l 0) (l 10))))) (f (l 8) (l 16)))) (f (l 1) (f (l 4) (l 11))))] (by decide +kernel)
def part968 := [
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part968 : Found part968 :=
  batch [
(f (f (f (l 14) (l 8)) (f (f (l 11) (f (f (f (l 17) (l 2)) (l 1)) (f (l 12) (l 5)))) (f (l 7) (l 15)))) (f (l 9) (f (f (f (f (f (f (l 16) (l 3)) (l 0)) (l 13)) (l 6)) (l 4)) (l 10)))),
(f (l 7) (f (l 9) (f (l 1) (f (l 14) (f (l 16) (f (f (f (f (l 11) (l 2)) (l 12)) (f (l 17) (l 5))) (f (l 6) (f (f (f (l 4) (f (l 0) (f (l 10) (l 3)))) (l 15)) (f (l 13) (l 8)))))))))),
(f (f (f (f (l 14) (l 1)) (f (l 5) (l 12))) (f (f (l 15) (f (l 10) (l 8))) (f (f (f (f (f (l 11) (f (f (l 2) (l 13)) (l 0))) (l 7)) (l 4)) (l 17)) (l 6)))) (f (f (l 9) (l 3)) (l 16))),
(f (f (l 9) (f (l 17) (l 7))) (f (f (f (f (f (f (l 12) (f (f (l 8) (l 1)) (f (l 2) (l 14)))) (f (f (l 10) (l 16)) (l 5))) (l 6)) (l 15)) (l 11)) (f (l 3) (f (f (l 4) (l 13)) (l 0)))))] (by decide +kernel)
def part972 := [
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (l 3)) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))]
theorem ok_part972 : Found part972 :=
  batch [
(f (l 11) (f (f (f (l 8) (f (f (f (l 0) (l 12)) (l 16)) (f (f (f (f (l 4) (l 15)) (l 9)) (l 2)) (l 14)))) (f (f (f (f (l 5) (l 10)) (l 1)) (l 3)) (f (l 17) (l 7)))) (f (l 13) (l 6)))),
(f (f (l 3) (l 13)) (f (l 9) (f (f (f (f (f (f (f (l 11) (l 1)) (l 17)) (f (f (f (l 7) (f (f (l 15) (l 2)) (l 0))) (l 10)) (f (l 12) (l 5)))) (l 8)) (f (l 14) (l 4))) (l 6)) (l 16)))),
(f (f (l 9) (l 0)) (f (f (f (f (l 15) (f (f (l 17) (l 7)) (f (f (l 6) (f (f (l 2) (l 13)) (l 11))) (l 5)))) (l 8)) (f (f (l 1) (f (l 10) (l 3))) (f (f (l 4) (l 14)) (l 12)))) (l 16))),
(f (l 12) (f (f (l 0) (f (l 13) (f (f (f (l 16) (f (f (f (f (f (l 5) (l 15)) (l 9)) (f (f (f (f (l 14) (l 3)) (l 1)) (l 11)) (l 17))) (l 7)) (f (l 6) (l 10)))) (l 4)) (l 8)))) (l 2)))] (by decide +kernel)
def part976 := [
(f (f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (f (l 2) (f (l 3) (l 4))) (f (l 5) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part976 : Found part976 :=
  batch [
(f (l 1) (f (f (f (l 17) (f (f (f (f (f (l 7) (l 13)) (f (l 14) (f (f (l 15) (l 4)) (f (f (l 9) (f (l 0) (l 11))) (l 3))))) (l 8)) (f (l 16) (l 5))) (l 6))) (l 12)) (f (l 10) (l 2)))),
(f (l 4) (f (f (f (f (f (f (l 0) (f (l 13) (l 3))) (l 6)) (f (l 15) (f (f (f (l 7) (l 12)) (l 10)) (l 2)))) (l 16)) (f (l 8) (l 17))) (f (f (l 14) (l 5)) (f (l 9) (f (l 1) (l 11)))))),
(f (f (f (f (l 13) (f (f (l 14) (l 6)) (f (l 0) (l 9)))) (l 4)) (f (f (l 11) (l 2)) (f (l 17) (l 8)))) (f (f (f (l 16) (f (f (f (l 15) (l 1)) (l 10)) (f (l 5) (l 12)))) (l 3)) (l 7))),
(f (l 16) (f (f (f (l 8) (f (f (l 13) (l 9)) (l 15))) (f (f (l 7) (f (f (f (l 12) (f (f (l 6) (f (l 1) (f (l 11) (l 2)))) (l 14))) (l 5)) (f (f (l 4) (l 10)) (l 0)))) (l 17))) (l 3)))] (by decide +kernel)
def cert048 := ((part960 ++ part964) ++ (part968 ++ (part972 ++ part976)))
theorem ok_cert048 : Found cert048 := (Six.append (Six.append ok_part960 ok_part964) (Six.append ok_part968 (Six.append ok_part972 ok_part976)))
end Six
