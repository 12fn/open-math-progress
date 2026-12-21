import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part860 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part860 : Found part860 :=
  batch [
(f (f (l 2) (l 11)) (f (f (l 7) (f (f (f (f (f (f (f (l 3) (l 15)) (l 9)) (l 13)) (f (l 6) (l 17))) (f (f (f (l 10) (f (l 1) (l 12))) (l 8)) (l 5))) (l 16)) (f (l 4) (l 14)))) (l 0))),
(f (l 2) (f (l 10) (f (l 1) (f (f (l 5) (f (f (f (l 14) (f (f (f (l 8) (f (l 12) (f (l 11) (l 17)))) (f (f (l 3) (f (f (l 4) (l 9)) (l 0))) (l 16))) (l 7))) (l 13)) (l 15))) (l 6))))),
(f (f (f (l 8) (l 16)) (f (f (f (l 7) (l 10)) (f (l 1) (f (l 2) (l 13)))) (l 5))) (f (f (f (l 11) (l 3)) (l 15)) (f (f (f (f (l 9) (f (l 0) (l 12))) (l 6)) (l 17)) (f (l 4) (l 14))))),
(f (f (f (l 10) (l 17)) (f (l 8) (l 13))) (f (f (f (f (f (f (l 9) (l 2)) (l 0)) (l 15)) (l 7)) (f (l 12) (l 4))) (f (f (l 16) (f (l 14) (f (l 6) (f (l 1) (f (l 3) (l 11)))))) (l 5))))] (by decide +kernel)
def part864 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (f (l 11) (l 12)))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))]
theorem ok_part864 : Found part864 :=
  batch [
(f (l 16) (f (f (f (f (l 7) (l 13)) (f (f (l 4) (f (l 0) (f (l 17) (l 2)))) (l 3))) (f (f (l 14) (f (f (f (l 1) (f (f (f (l 11) (l 12)) (l 15)) (l 5))) (l 8)) (l 6))) (l 9))) (l 10))),
(f (l 2) (f (l 9) (f (f (f (l 17) (f (f (f (f (f (l 12) (l 16)) (l 8)) (f (f (f (l 1) (f (l 3) (l 10))) (l 14)) (l 6))) (f (f (l 15) (l 11)) (l 5))) (f (l 4) (l 13)))) (l 7)) (l 0)))),
(f (f (f (f (l 0) (f (l 10) (l 2))) (l 7)) (f (l 5) (l 14))) (f (f (l 16) (f (f (l 17) (l 6)) (f (f (l 13) (f (f (f (l 1) (f (l 3) (l 9))) (l 4)) (f (l 8) (l 15)))) (l 12)))) (l 11))),
(f (f (f (f (f (f (f (l 14) (l 8)) (f (f (l 2) (l 17)) (f (f (l 5) (l 11)) (l 1)))) (l 10)) (l 6)) (f (l 7) (l 15))) (f (l 3) (l 12))) (f (f (l 4) (f (l 16) (f (l 0) (l 9)))) (l 13)))] (by decide +kernel)
def part868 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (f (f (l 4) (l 5)) (f (l 6) (f (l 7) (l 8))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part868 : Found part868 :=
  batch [
(f (f (f (f (f (l 1) (l 11)) (l 15)) (l 5)) (f (f (l 3) (l 13)) (l 10))) (f (f (l 7) (f (f (l 17) (f (l 0) (l 9))) (f (l 14) (f (l 16) (f (f (f (l 6) (l 12)) (l 2)) (l 4)))))) (l 8))),
(f (f (l 0) (f (l 10) (l 2))) (f (f (l 5) (f (f (f (f (f (f (l 12) (f (l 13) (l 3))) (f (l 17) (l 6))) (l 4)) (f (f (l 1) (l 9)) (l 16))) (f (f (l 15) (l 8)) (l 11))) (l 14))) (l 7))),
(f (l 11) (f (f (f (f (l 8) (l 10)) (l 16)) (f (f (f (f (f (l 1) (f (l 2) (l 14))) (f (l 9) (l 7))) (l 17)) (l 5)) (f (l 4) (f (l 12) (l 15))))) (f (l 6) (f (l 0) (f (l 13) (l 3)))))),
(f (f (f (f (l 2) (f (l 11) (l 6))) (f (l 4) (l 12))) (l 17)) (f (f (f (l 7) (f (f (l 1) (l 13)) (l 9))) (f (l 16) (f (f (f (l 8) (l 14)) (f (f (l 10) (l 3)) (l 0))) (l 5)))) (l 15)))] (by decide +kernel)
def part872 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part872 : Found part872 :=
  batch [
(f (f (f (l 16) (f (l 2) (f (l 11) (l 4)))) (f (l 13) (l 6))) (f (f (f (f (l 8) (l 15)) (f (l 9) (l 0))) (f (l 12) (l 3))) (f (f (f (f (l 5) (f (l 10) (l 1))) (l 17)) (l 14)) (l 7)))),
(f (f (f (l 10) (f (l 5) (l 11))) (f (l 15) (l 3))) (f (f (f (f (f (f (l 1) (f (l 2) (l 17))) (l 8)) (l 12)) (l 4)) (f (l 6) (l 14))) (f (f (f (l 7) (l 13)) (f (l 9) (l 0))) (l 16)))),
(f (l 10) (f (f (f (l 13) (f (f (l 12) (l 0)) (l 5))) (f (l 17) (l 3))) (f (l 15) (f (f (f (f (l 7) (f (l 16) (f (l 1) (f (l 9) (l 2))))) (l 4)) (l 6)) (f (f (l 14) (l 8)) (l 11)))))),
(f (f (f (f (f (f (f (l 1) (l 12)) (l 9)) (l 14)) (f (l 7) (l 15))) (f (f (l 10) (f (l 13) (l 2))) (f (l 4) (l 17)))) (l 8)) (f (f (f (l 6) (f (f (l 3) (l 11)) (l 0))) (l 16)) (l 5)))] (by decide +kernel)
def part876 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (f (l 3) (l 4)) (f (l 5) (f (l 6) (f (l 7) (l 8))))))) (f (f (l 9) (f (l 10) (l 11))) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part876 : Found part876 :=
  batch [
(f (f (f (f (l 15) (f (f (l 6) (f (l 7) (f (l 12) (f (f (l 1) (f (l 2) (l 10))) (f (l 3) (l 13)))))) (l 17))) (l 16)) (f (l 14) (f (f (l 0) (f (l 5) (l 9))) (l 4)))) (f (l 8) (l 11))),
(f (f (l 15) (f (f (l 2) (f (f (l 12) (l 7)) (f (f (f (l 13) (f (f (l 14) (f (l 17) (f (l 8) (f (l 0) (f (l 10) (l 3)))))) (l 5))) (f (l 6) (l 11))) (l 16)))) (l 4))) (f (l 9) (l 1))),
(f (f (l 10) (f (l 7) (l 11))) (f (f (l 3) (l 15)) (f (f (f (f (l 4) (f (l 0) (l 2))) (f (l 16) (l 8))) (l 12)) (f (l 14) (f (f (f (l 6) (l 13)) (f (f (l 1) (l 17)) (l 9))) (l 5)))))),
(f (f (f (l 16) (f (f (l 5) (f (l 7) (f (l 12) (f (l 9) (f (l 3) (l 14)))))) (l 6))) (f (l 0) (l 17))) (f (f (f (l 15) (l 8)) (f (l 1) (f (l 10) (l 2)))) (f (l 11) (f (l 4) (l 13)))))] (by decide +kernel)
def cert043 := ((part860 ++ part864) ++ (part868 ++ (part872 ++ part876)))
theorem ok_cert043 : Found cert043 := (Six.append (Six.append ok_part860 ok_part864) (Six.append ok_part868 (Six.append ok_part872 ok_part876)))
end Six
