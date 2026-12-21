import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part280 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part280 : Found part280 :=
  batch [
(f (l 14) (f (f (l 9) (f (l 16) (f (f (f (l 4) (f (f (l 13) (l 3)) (f (l 6) (l 0)))) (f (l 7) (l 17))) (f (f (l 5) (f (f (l 15) (f (l 1) (f (l 2) (l 11)))) (l 12))) (l 10))))) (l 8))),
(f (l 6) (f (f (l 3) (l 10)) (f (l 12) (f (f (l 15) (f (f (l 2) (f (l 17) (l 8))) (f (l 0) (f (l 13) (f (f (f (f (l 9) (f (l 11) (l 1))) (l 5)) (f (l 4) (l 14))) (l 7)))))) (l 16))))),
(f (f (f (f (f (f (l 15) (f (f (l 7) (f (f (l 4) (f (l 0) (l 9))) (l 2))) (l 6))) (f (l 13) (l 1))) (l 17)) (l 14)) (f (l 12) (l 8))) (f (f (l 3) (f (f (l 11) (l 5)) (l 10))) (l 16))),
(f (f (f (l 8) (f (f (l 2) (f (l 12) (f (f (f (f (f (f (f (l 5) (f (f (l 1) (l 15)) (l 9))) (l 4)) (l 7)) (l 6)) (l 14)) (l 17)) (l 0)))) (f (l 3) (l 13)))) (l 11)) (f (l 10) (l 16)))] (by decide +kernel)
def part284 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part284 : Found part284 :=
  batch [
(f (f (l 11) (l 2)) (f (l 9) (f (f (f (f (l 6) (f (l 0) (f (l 1) (l 13)))) (f (l 16) (l 4))) (f (f (l 7) (f (f (l 8) (f (f (l 10) (f (l 5) (l 12))) (l 3))) (l 15))) (l 14))) (l 17)))),
(f (f (f (f (l 14) (l 5)) (f (f (l 16) (f (f (l 4) (l 11)) (l 1))) (l 7))) (f (l 6) (l 15))) (f (f (l 9) (f (l 12) (l 3))) (f (f (l 13) (f (f (l 10) (f (l 17) (l 0))) (l 8))) (l 2)))),
(f (f (f (f (f (l 15) (l 6)) (f (l 9) (l 2))) (l 4)) (f (l 13) (f (f (l 0) (f (l 12) (l 7))) (l 17)))) (f (f (l 14) (f (l 16) (f (l 10) (f (l 8) (l 11))))) (f (l 3) (f (l 5) (l 1))))),
(f (f (f (f (f (l 1) (f (l 4) (l 12))) (l 2)) (f (f (f (l 7) (l 14)) (l 9)) (l 11))) (l 8)) (f (f (f (l 6) (f (l 13) (f (f (l 3) (l 15)) (l 0)))) (f (l 17) (l 5))) (f (l 10) (l 16))))] (by decide +kernel)
def part288 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part288 : Found part288 :=
  batch [
(f (l 10) (f (f (f (l 6) (f (f (l 14) (f (f (l 5) (l 13)) (f (f (l 16) (f (f (l 2) (l 9)) (l 1))) (l 8)))) (f (l 4) (f (f (l 17) (f (l 0) (l 12))) (l 7))))) (l 15)) (f (l 3) (l 11)))),
(f (f (f (l 10) (l 3)) (l 0)) (f (f (l 17) (f (f (f (l 11) (f (l 4) (l 13))) (l 14)) (f (l 6) (f (f (f (f (l 9) (f (l 1) (f (l 12) (l 2)))) (l 8)) (l 16)) (f (l 5) (l 15)))))) (l 7))),
(f (l 16) (f (f (f (f (l 9) (f (l 4) (l 13))) (f (f (f (l 2) (l 14)) (l 0)) (l 5))) (f (l 15) (f (f (l 11) (f (f (f (f (l 6) (l 17)) (f (l 1) (l 12))) (l 3)) (l 8))) (l 7)))) (l 10))),
(f (f (f (f (f (f (f (l 7) (f (l 10) (f (l 0) (l 12)))) (l 15)) (l 13)) (f (l 17) (l 4))) (l 6)) (f (l 2) (f (f (l 5) (f (l 9) (l 1))) (l 16)))) (f (f (l 8) (f (l 11) (l 3))) (l 14)))] (by decide +kernel)
def part292 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part292 : Found part292 :=
  batch [
(f (f (f (l 17) (l 7)) (f (f (f (f (l 6) (l 11)) (l 14)) (f (l 2) (f (l 4) (l 13)))) (l 16))) (f (f (f (f (l 5) (f (l 0) (f (l 10) (l 1)))) (l 15)) (l 3)) (f (l 9) (f (l 12) (l 8))))),
(f (f (f (l 15) (f (l 0) (f (l 3) (l 9)))) (l 6)) (f (f (f (f (l 8) (f (l 16) (f (l 1) (f (l 2) (l 11))))) (f (l 13) (f (f (l 4) (l 10)) (l 14)))) (f (l 17) (l 7))) (f (l 5) (l 12)))),
(f (f (f (f (l 17) (f (l 11) (f (l 13) (l 3)))) (f (f (f (l 6) (l 14)) (f (f (l 9) (l 5)) (f (l 16) (l 8)))) (l 15))) (l 7)) (f (f (f (l 0) (f (l 1) (l 10))) (f (l 4) (l 12))) (l 2))),
(f (f (l 17) (f (l 10) (l 5))) (f (f (f (l 7) (l 11)) (f (l 9) (f (l 2) (f (l 1) (l 4))))) (f (f (f (f (f (l 13) (l 3)) (f (l 0) (l 16))) (l 14)) (l 8)) (f (f (l 6) (l 12)) (l 15)))))] (by decide +kernel)
def part296 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part296 : Found part296 :=
  batch [
(f (f (f (f (f (l 7) (f (f (f (f (l 5) (f (f (l 2) (l 1)) (l 17))) (f (l 11) (l 4))) (l 14)) (l 10))) (l 16)) (f (l 12) (l 6))) (f (l 3) (l 15))) (f (f (f (l 13) (l 0)) (l 9)) (l 8))),
(f (f (f (l 15) (l 1)) (f (l 5) (l 10))) (f (f (l 8) (f (f (l 14) (f (f (f (f (l 4) (l 13)) (f (f (l 2) (l 9)) (l 0))) (f (l 17) (l 11))) (f (l 7) (f (l 16) (l 12))))) (l 6))) (l 3))),
(f (f (f (f (l 5) (l 15)) (f (l 1) (l 12))) (f (l 3) (l 17))) (f (f (l 8) (f (f (l 7) (f (f (l 16) (l 11)) (f (f (l 4) (f (l 14) (l 0))) (f (f (l 2) (l 13)) (l 10))))) (l 6))) (l 9))),
(f (f (f (l 11) (l 0)) (f (l 5) (l 15))) (f (f (f (l 7) (f (f (f (l 8) (l 12)) (f (l 3) (f (f (l 13) (l 4)) (f (l 10) (f (l 1) (l 17)))))) (f (l 6) (l 14)))) (l 16)) (f (l 2) (l 9))))] (by decide +kernel)
def cert014 := ((part280 ++ part284) ++ (part288 ++ (part292 ++ part296)))
theorem ok_cert014 : Found cert014 := (Six.append (Six.append ok_part280 ok_part284) (Six.append ok_part288 (Six.append ok_part292 ok_part296)))
end Six
