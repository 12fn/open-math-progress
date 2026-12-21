import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part300 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (l 5) (f (l 6) (f (l 7) (l 8)))))))) (f (f (f (l 9) (l 10)) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (l 10) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (l 10) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part300 : Found part300 :=
  batch [
(f (f (l 1) (l 11)) (f (f (f (l 7) (l 14)) (f (f (l 5) (l 17)) (f (f (f (f (l 16) (l 9)) (f (f (l 6) (f (l 2) (l 13))) (f (l 12) (l 4)))) (f (f (l 10) (l 3)) (l 15))) (l 8)))) (l 0))),
(f (l 15) (f (f (f (f (l 4) (f (l 8) (f (l 11) (l 10)))) (f (f (l 17) (l 5)) (f (f (f (f (l 7) (f (f (l 1) (l 12)) (l 0))) (l 14)) (f (l 13) (l 3))) (f (l 16) (l 6))))) (l 9)) (l 2))),
(f (l 9) (f (f (l 4) (l 12)) (f (l 17) (f (l 14) (f (f (f (f (f (f (l 0) (l 3)) (l 13)) (l 11)) (l 6)) (f (l 7) (f (f (f (l 10) (l 5)) (f (l 1) (l 16))) (l 2)))) (f (l 15) (l 8))))))),
(f (f (l 10) (l 0)) (f (l 9) (f (f (l 5) (f (f (f (l 3) (l 16)) (l 12)) (f (f (f (f (f (l 4) (l 17)) (l 13)) (f (f (l 1) (f (l 15) (l 2))) (f (l 6) (l 11)))) (l 8)) (l 7)))) (l 14))))] (by decide +kernel)
def part304 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part304 : Found part304 :=
  batch [
(f (l 1) (f (f (f (f (l 5) (f (f (f (f (l 8) (l 10)) (l 0)) (f (l 4) (l 14))) (l 13))) (f (f (l 6) (f (l 11) (f (l 9) (f (l 15) (l 3))))) (l 17))) (f (l 16) (l 2))) (f (l 7) (l 12)))),
(f (f (f (f (l 13) (l 6)) (f (f (l 16) (f (f (l 7) (f (f (f (f (f (l 0) (l 10)) (l 14)) (f (l 12) (l 5))) (l 4)) (f (f (l 3) (l 17)) (l 11)))) (l 15))) (l 8))) (l 1)) (f (l 9) (l 2))),
(f (f (l 8) (f (l 5) (f (f (l 13) (l 4)) (f (f (l 16) (f (f (l 1) (l 12)) (l 9))) (l 7))))) (f (l 15) (f (f (l 3) (f (f (f (l 6) (f (l 11) (l 0))) (l 14)) (f (l 10) (l 2)))) (l 17)))),
(f (l 11) (f (f (l 14) (f (l 12) (f (f (f (l 16) (f (l 3) (f (l 0) (f (l 10) (l 5))))) (f (f (f (f (l 4) (l 13)) (f (f (l 15) (l 2)) (f (l 1) (l 6)))) (l 7)) (l 17))) (l 8)))) (l 9)))] (by decide +kernel)
def part308 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part308 : Found part308 :=
  batch [
(f (l 9) (f (f (l 5) (f (l 13) (f (l 17) (f (l 2) (f (f (f (l 7) (l 16)) (f (f (f (l 15) (l 6)) (f (f (l 0) (l 12)) (l 11))) (f (l 3) (f (l 4) (l 14))))) (l 8)))))) (f (l 10) (l 1)))),
(f (f (l 15) (f (f (f (f (f (f (l 1) (f (l 2) (l 12))) (l 6)) (f (l 11) (f (l 4) (l 16)))) (f (f (f (l 17) (f (l 10) (l 8))) (l 13)) (l 14))) (l 5)) (l 7))) (f (f (l 3) (l 9)) (l 0))),
(f (l 10) (f (f (f (l 16) (f (l 11) (l 4))) (f (f (f (l 7) (l 1)) (f (l 3) (l 17))) (l 14))) (f (f (f (f (l 8) (f (f (l 12) (l 0)) (l 9))) (f (l 15) (l 2))) (f (l 13) (l 5))) (l 6)))),
(f (f (f (l 14) (f (l 4) (l 10))) (f (l 3) (l 7))) (f (f (f (f (f (l 6) (l 11)) (f (l 17) (l 1))) (f (f (l 13) (f (f (l 5) (f (l 0) (f (l 2) (l 9)))) (l 8))) (l 12))) (l 15)) (l 16)))] (by decide +kernel)
def part312 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part312 : Found part312 :=
  batch [
(f (f (f (l 15) (f (f (l 12) (l 7)) (l 1))) (f (l 16) (f (l 2) (l 10)))) (f (f (f (f (l 14) (f (f (f (f (l 9) (f (l 17) (l 3))) (l 13)) (l 8)) (l 4))) (l 5)) (f (l 11) (l 0))) (l 6))),
(f (f (f (f (l 9) (f (l 0) (l 12))) (f (l 7) (l 15))) (f (l 16) (l 2))) (f (f (l 11) (f (f (l 14) (l 6)) (f (l 8) (f (f (f (l 17) (f (l 1) (l 3))) (l 5)) (f (l 13) (l 4)))))) (l 10))),
(f (l 8) (f (f (f (l 2) (l 16)) (f (f (f (l 7) (f (f (f (f (l 17) (f (l 0) (f (l 10) (l 1)))) (l 6)) (l 3)) (f (l 12) (l 15)))) (l 5)) (f (l 13) (f (f (l 4) (l 9)) (l 14))))) (l 11))),
(f (l 3) (f (f (f (f (f (f (l 6) (l 10)) (f (f (f (l 7) (l 13)) (f (l 16) (l 0))) (l 2))) (l 8)) (f (f (l 12) (f (f (l 1) (f (l 9) (l 5))) (f (l 17) (l 4)))) (l 15))) (l 11)) (l 14)))] (by decide +kernel)
def part316 := [
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (l 9) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (l 0) (f (l 1) (f (f (l 2) (l 3)) (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (l 8))))))) (f (f (l 9) (l 10)) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part316 : Found part316 :=
  batch [
(f (f (f (l 5) (l 16)) (f (f (l 13) (f (l 7) (f (f (f (f (f (l 14) (l 4)) (f (f (f (l 11) (l 0)) (l 17)) (l 8))) (l 15)) (l 2)) (l 6)))) (f (l 3) (l 12)))) (f (f (l 1) (l 10)) (l 9))),
(f (f (f (f (l 6) (f (f (f (l 12) (l 15)) (f (l 8) (l 13))) (l 2))) (l 5)) (l 14)) (f (f (f (l 0) (l 16)) (f (f (f (l 7) (l 9)) (f (f (l 3) (l 11)) (l 1))) (f (l 4) (l 10)))) (l 17))),
(f (f (f (l 17) (l 5)) (f (f (l 8) (f (f (l 0) (l 11)) (l 9))) (f (l 14) (l 2)))) (f (f (l 12) (f (f (l 10) (l 13)) (l 7))) (f (f (l 15) (f (f (l 3) (f (l 1) (l 4))) (l 16))) (l 6)))),
(f (f (f (f (f (l 14) (l 7)) (f (f (l 6) (l 15)) (f (l 10) (f (l 3) (l 12))))) (l 16)) (f (f (l 4) (f (l 17) (f (l 0) (l 9)))) (l 2))) (f (f (f (l 5) (l 11)) (l 1)) (f (l 13) (l 8))))] (by decide +kernel)
def cert015 := ((part300 ++ part304) ++ (part308 ++ (part312 ++ part316)))
theorem ok_cert015 : Found cert015 := (Six.append (Six.append ok_part300 ok_part304) (Six.append ok_part308 (Six.append ok_part312 ok_part316)))
end Six
