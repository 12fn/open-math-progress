import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part900 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))]
theorem ok_part900 : Found part900 :=
  batch [
(f (f (l 17) (f (f (f (l 14) (l 0)) (l 5)) (l 10))) (f (f (f (l 15) (f (l 9) (l 8))) (f (f (f (l 4) (f (f (l 1) (f (l 12) (l 2))) (f (l 6) (l 13)))) (l 11)) (f (l 16) (l 7)))) (l 3))),
(f (l 0) (f (f (l 4) (l 11)) (f (l 13) (f (l 7) (f (f (f (f (l 6) (l 15)) (f (f (f (l 17) (l 8)) (f (l 1) (f (l 3) (l 9)))) (l 14))) (f (f (l 12) (f (l 10) (l 2))) (l 5))) (l 16)))))),
(f (f (l 1) (f (l 12) (l 7))) (f (f (f (l 8) (f (f (f (f (f (f (l 11) (l 3)) (l 2)) (l 16)) (l 13)) (f (f (l 0) (l 10)) (f (l 5) (l 15)))) (l 14))) (f (l 6) (f (l 17) (l 9)))) (l 4))),
(f (l 3) (f (f (f (f (l 15) (l 8)) (f (f (l 11) (l 2)) (l 1))) (l 14)) (f (f (f (f (l 0) (l 17)) (f (f (l 10) (f (l 7) (l 16))) (f (l 9) (f (l 12) (l 4))))) (f (l 6) (l 13))) (l 5))))] (by decide +kernel)
def part904 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part904 : Found part904 :=
  batch [
(f (f (f (f (l 17) (f (l 11) (l 4))) (f (f (f (l 15) (l 0)) (f (l 8) (l 9))) (l 13))) (l 5)) (f (f (f (l 3) (l 10)) (f (f (f (f (l 12) (l 2)) (l 1)) (f (l 16) (l 7))) (l 14))) (l 6))),
(f (l 4) (f (f (l 1) (f (f (l 7) (f (f (f (l 16) (f (l 12) (f (f (f (l 5) (f (f (l 2) (l 14)) (f (l 0) (l 8)))) (f (l 13) (l 6))) (l 11)))) (f (l 15) (l 3))) (l 9))) (l 10))) (l 17))),
(f (l 1) (f (f (l 14) (l 3)) (f (f (f (f (l 6) (f (l 16) (l 9))) (f (f (f (f (f (l 15) (l 2)) (f (l 0) (l 8))) (l 13)) (f (f (l 4) (l 17)) (l 11))) (l 12))) (f (l 5) (l 10))) (l 7)))),
(f (f (f (l 0) (f (l 13) (l 2))) (l 6)) (f (l 3) (f (f (f (l 16) (f (l 10) (l 5))) (f (f (f (l 15) (l 1)) (f (l 8) (l 9))) (f (l 11) (f (l 14) (l 4))))) (f (l 12) (f (l 7) (l 17))))))] (by decide +kernel)
def part908 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (f (l 5) (l 6)) (f (l 7) (l 8)))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part908 : Found part908 :=
  batch [
(f (f (f (f (f (l 17) (l 5)) (f (l 1) (l 10))) (f (f (l 4) (l 13)) (l 12))) (f (f (l 8) (l 15)) (l 11))) (f (l 14) (f (f (l 3) (f (f (l 16) (l 6)) (f (f (l 2) (l 9)) (l 0)))) (l 7)))),
(f (f (l 14) (f (f (f (l 1) (f (l 2) (l 9))) (l 5)) (f (l 16) (l 7)))) (f (f (f (l 6) (f (f (f (f (l 0) (f (l 13) (l 3))) (l 12)) (l 10)) (l 8))) (f (l 17) (f (l 4) (l 11)))) (l 15))),
(f (f (f (f (l 3) (f (f (f (f (l 17) (l 8)) (f (l 11) (l 9))) (f (l 7) (f (f (l 13) (f (f (l 10) (l 2)) (l 1))) (l 16)))) (l 4))) (l 14)) (l 5)) (f (f (l 6) (f (l 12) (l 0))) (l 15))),
(f (f (l 15) (l 7)) (f (f (f (l 11) (l 1)) (l 10)) (f (f (l 14) (f (l 6) (f (f (l 8) (f (f (f (l 13) (f (l 17) (f (l 0) (f (l 9) (l 2))))) (l 5)) (l 16))) (f (l 12) (l 3))))) (l 4))))] (by decide +kernel)
def part912 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part912 : Found part912 :=
  batch [
(f (f (l 17) (l 7)) (f (f (f (f (f (l 0) (f (l 8) (l 12))) (l 5)) (f (l 6) (f (f (l 10) (f (l 16) (l 3))) (l 13)))) (l 15)) (f (f (l 14) (f (f (l 2) (l 9)) (l 1))) (f (l 11) (l 4))))),
(f (l 11) (f (f (l 10) (f (l 15) (f (f (l 14) (f (l 16) (f (l 17) (f (l 7) (f (f (f (f (f (l 6) (f (l 9) (l 0))) (f (l 5) (l 13))) (l 8)) (l 12)) (f (l 1) (l 3))))))) (l 4)))) (l 2))),
(f (f (f (f (f (l 15) (f (l 8) (f (f (f (l 6) (f (l 10) (f (l 17) (l 2)))) (l 14)) (l 4)))) (l 1)) (l 3)) (f (l 13) (l 5))) (f (l 11) (f (f (l 16) (f (l 0) (l 9))) (f (l 12) (l 7))))),
(f (l 11) (f (f (f (f (f (f (l 12) (l 1)) (f (l 4) (l 14))) (f (l 13) (f (f (l 16) (l 7)) (f (f (f (f (l 2) (l 10)) (l 0)) (l 6)) (l 5))))) (l 8)) (f (l 15) (l 3))) (f (l 9) (l 17))))] (by decide +kernel)
def part916 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (f (l 4) (l 5))) (f (l 6) (f (l 7) (l 8)))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part916 : Found part916 :=
  batch [
(f (l 3) (f (f (f (f (l 1) (l 13)) (l 10)) (f (f (f (f (l 6) (l 16)) (f (f (l 5) (l 11)) (l 2))) (f (f (f (f (l 9) (f (l 15) (l 0))) (l 12)) (l 4)) (l 7))) (f (l 8) (l 14)))) (l 17))),
(f (f (f (f (f (f (l 15) (f (l 13) (f (f (l 0) (f (l 10) (l 7))) (l 16)))) (l 4)) (l 6)) (f (f (f (l 3) (l 17)) (f (l 11) (l 1))) (l 12))) (f (l 8) (l 14))) (f (l 5) (f (l 9) (l 2)))),
(f (f (l 8) (f (f (l 0) (f (l 17) (f (l 6) (f (f (l 15) (f (f (f (l 16) (l 7)) (f (l 1) (f (l 2) (l 11)))) (l 13))) (l 5))))) (l 4))) (f (f (l 10) (l 12)) (f (f (l 3) (l 9)) (l 14)))),
(f (l 10) (f (f (f (l 13) (l 6)) (f (l 2) (l 1))) (f (l 5) (f (f (f (f (f (l 12) (l 4)) (f (f (l 11) (f (l 14) (l 0))) (l 8))) (l 17)) (l 15)) (f (l 16) (f (f (l 7) (l 9)) (l 3)))))))] (by decide +kernel)
def cert045 := ((part900 ++ part904) ++ (part908 ++ (part912 ++ part916)))
theorem ok_cert045 : Found cert045 := (Six.append (Six.append ok_part900 ok_part904) (Six.append ok_part908 (Six.append ok_part912 ok_part916)))
end Six
