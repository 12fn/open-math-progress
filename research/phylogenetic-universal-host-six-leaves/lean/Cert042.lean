import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part840 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))]
theorem ok_part840 : Found part840 :=
  batch [
(f (l 7) (f (f (f (l 17) (f (f (f (l 16) (l 6)) (f (l 3) (f (l 11) (l 4)))) (f (f (l 9) (f (l 0) (l 12))) (f (l 8) (l 13))))) (f (f (f (l 15) (l 1)) (f (l 10) (l 5))) (l 2))) (l 14))),
(f (f (l 5) (l 16)) (f (f (f (l 17) (l 4)) (f (f (f (l 0) (l 10)) (l 8)) (l 14))) (f (f (f (l 12) (f (f (f (l 1) (f (l 3) (l 9))) (l 6)) (l 15))) (f (l 11) (f (l 13) (l 2)))) (l 7)))),
(f (f (f (f (l 6) (f (f (f (l 15) (l 3)) (f (f (l 5) (f (f (l 0) (l 16)) (l 10))) (l 12))) (l 7))) (f (l 13) (f (l 2) (l 9)))) (l 17)) (f (l 4) (f (f (l 14) (f (l 1) (l 11))) (l 8)))),
(f (l 2) (f (l 9) (f (f (f (f (f (f (f (l 5) (l 14)) (f (f (l 16) (l 0)) (l 10))) (f (f (l 15) (f (f (l 11) (f (l 3) (l 13))) (l 7))) (f (l 12) (l 6)))) (l 4)) (l 17)) (l 8)) (l 1))))] (by decide +kernel)
def part844 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part844 : Found part844 :=
  batch [
(f (f (l 9) (f (l 16) (l 8))) (f (f (f (f (l 1) (f (l 14) (l 5))) (f (l 3) (l 11))) (l 7)) (f (f (f (f (l 13) (l 4)) (l 12)) (f (f (f (l 0) (f (l 10) (l 2))) (l 17)) (l 6))) (l 15)))),
(f (f (f (f (f (l 14) (f (f (l 10) (l 5)) (l 3))) (f (l 12) (l 4))) (l 7)) (f (f (l 13) (f (f (l 15) (l 6)) (f (l 2) (f (l 0) (f (l 9) (l 8)))))) (l 16))) (f (l 17) (f (l 11) (l 1)))),
(f (f (f (f (f (l 15) (f (f (l 1) (l 4)) (l 3))) (f (f (l 12) (l 14)) (l 5))) (l 10)) (l 17)) (f (f (f (l 7) (f (l 13) (l 11))) (f (l 2) (f (f (l 9) (f (l 0) (l 16))) (l 6)))) (l 8))),
(f (l 14) (f (f (f (f (f (l 16) (f (l 12) (l 3))) (f (f (l 4) (f (f (l 8) (l 13)) (f (l 1) (l 10)))) (l 11))) (l 15)) (f (l 17) (f (f (f (l 0) (f (l 2) (l 9))) (l 6)) (l 7)))) (l 5)))] (by decide +kernel)
def part848 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part848 : Found part848 :=
  batch [
(f (f (f (f (l 14) (f (l 10) (l 6))) (f (l 4) (f (f (l 1) (l 2)) (l 7)))) (f (l 17) (f (l 8) (l 12)))) (f (l 9) (f (f (l 5) (f (f (f (l 0) (f (l 3) (l 11))) (l 15)) (l 13))) (l 16)))),
(f (l 14) (f (l 2) (f (f (f (f (l 5) (f (f (f (l 4) (f (l 6) (f (f (l 0) (f (l 3) (l 12))) (l 17)))) (f (l 13) (f (l 7) (l 9)))) (l 16))) (l 10)) (f (f (l 15) (l 8)) (l 11))) (l 1)))),
(f (l 5) (f (l 0) (f (f (l 3) (f (f (l 15) (f (f (f (l 14) (f (f (f (l 17) (f (l 10) (l 1))) (l 4)) (l 7))) (f (f (l 6) (l 16)) (f (f (l 9) (l 12)) (l 11)))) (l 13))) (l 8))) (l 2)))),
(f (l 11) (f (f (l 10) (l 12)) (f (f (f (f (l 8) (f (f (f (f (l 9) (f (l 13) (l 5))) (f (l 7) (f (l 0) (f (l 2) (l 17))))) (l 15)) (f (l 16) (l 6)))) (l 1)) (l 3)) (f (l 4) (l 14)))))] (by decide +kernel)
def part852 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part852 : Found part852 :=
  batch [
(f (f (f (l 16) (f (l 1) (l 9))) (l 5)) (f (f (l 15) (f (f (f (l 12) (l 2)) (l 10)) (l 7))) (f (f (f (l 13) (l 6)) (f (f (f (f (l 11) (f (l 14) (l 0))) (l 4)) (l 3)) (l 8))) (l 17)))),
(f (l 0) (f (f (l 5) (f (f (l 17) (l 3)) (f (f (f (l 6) (f (l 13) (f (l 15) (f (l 11) (f (l 12) (l 9)))))) (f (f (l 14) (l 8)) (f (f (l 4) (f (l 1) (l 2))) (l 16)))) (l 7)))) (l 10))),
(f (f (l 11) (l 5)) (f (f (l 6) (f (f (f (f (l 7) (l 17)) (f (l 12) (f (f (f (l 10) (l 3)) (l 1)) (l 13)))) (f (f (l 4) (f (f (l 8) (l 16)) (f (l 2) (l 9)))) (l 14))) (l 15))) (l 0))),
(f (f (l 11) (f (f (f (l 10) (l 3)) (l 1)) (l 17))) (f (f (l 5) (f (f (l 7) (f (l 9) (l 14))) (f (l 15) (f (f (l 8) (f (l 2) (f (f (l 12) (f (l 0) (l 13))) (l 4)))) (l 16))))) (l 6)))] (by decide +kernel)
def part856 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part856 : Found part856 :=
  batch [
(f (l 1) (f (f (f (l 15) (l 5)) (f (f (f (f (l 16) (f (f (f (f (f (l 0) (f (l 10) (l 4))) (l 13)) (f (f (l 9) (f (l 11) (l 2))) (l 6))) (l 7)) (l 17))) (l 14)) (l 8)) (l 3))) (l 12))),
(f (l 4) (f (f (l 14) (f (f (f (f (l 5) (f (f (l 6) (l 11)) (f (f (l 10) (l 2)) (l 1)))) (l 16)) (f (f (l 15) (l 7)) (l 12))) (f (l 17) (f (f (l 0) (f (l 3) (l 9))) (l 8))))) (l 13))),
(f (l 4) (f (l 15) (f (f (f (l 16) (l 1)) (f (l 6) (l 9))) (f (f (f (f (l 13) (l 0)) (l 17)) (f (f (f (f (l 12) (f (f (f (l 10) (l 3)) (l 2)) (l 14))) (l 11)) (l 8)) (l 5))) (l 7))))),
(f (f (f (l 7) (f (f (l 14) (f (l 4) (f (f (l 0) (l 15)) (f (l 8) (l 9))))) (f (f (f (f (l 13) (f (l 10) (f (l 12) (l 2)))) (l 6)) (l 17)) (l 16)))) (l 3)) (f (l 1) (f (l 11) (l 5))))] (by decide +kernel)
def cert042 := ((part840 ++ part844) ++ (part848 ++ (part852 ++ part856)))
theorem ok_cert042 : Found cert042 := (Six.append (Six.append ok_part840 ok_part844) (Six.append ok_part848 (Six.append ok_part852 ok_part856)))
end Six
