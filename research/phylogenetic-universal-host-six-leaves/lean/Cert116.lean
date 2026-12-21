import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part2320 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part2320 : Found part2320 :=
  batch [
(f (l 0) (f (l 13) (f (f (f (l 16) (f (l 7) (l 3))) (f (f (l 2) (f (l 6) (l 12))) (f (f (f (f (f (l 8) (l 11)) (f (l 1) (f (l 14) (l 5)))) (l 17)) (f (l 9) (l 15))) (l 4)))) (l 10)))),
(f (l 17) (f (f (f (f (f (f (l 0) (l 12)) (l 11)) (l 6)) (f (l 9) (l 14))) (l 4)) (f (f (l 8) (l 2)) (f (f (f (l 5) (l 3)) (f (f (l 1) (l 15)) (f (l 7) (l 13)))) (f (l 16) (l 10)))))),
(f (f (f (f (l 13) (l 7)) (l 4)) (f (l 14) (f (f (l 8) (l 1)) (l 6)))) (f (l 9) (f (f (l 2) (f (f (f (l 10) (f (l 11) (f (l 12) (l 0)))) (l 17)) (f (f (l 5) (l 3)) (l 15)))) (l 16)))),
(f (f (l 7) (f (l 11) (l 1))) (f (f (f (f (l 10) (l 4)) (f (l 16) (f (f (l 17) (f (l 3) (f (f (f (l 2) (l 6)) (f (f (l 0) (l 9)) (l 14))) (l 12)))) (l 8)))) (l 13)) (f (l 15) (l 5))))] (by decide +kernel)
def part2324 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part2324 : Found part2324 :=
  batch [
(f (f (f (l 2) (l 12)) (l 5)) (f (f (f (l 0) (f (l 10) (l 11))) (f (l 15) (l 3))) (f (f (l 4) (f (l 16) (l 8))) (f (l 9) (f (f (f (f (l 1) (l 17)) (f (l 13) (l 7))) (l 6)) (l 14)))))),
(f (f (f (f (l 4) (l 6)) (l 14)) (f (l 12) (l 10))) (f (f (f (f (f (f (l 1) (l 5)) (l 16)) (f (f (l 2) (l 13)) (l 11))) (f (l 9) (f (l 15) (l 3)))) (l 8)) (f (f (l 17) (l 0)) (l 7)))),
(f (f (f (l 5) (l 16)) (f (f (f (l 11) (l 1)) (l 12)) (l 10))) (f (f (l 4) (f (l 8) (l 15))) (f (f (f (f (l 14) (l 9)) (f (f (l 17) (l 6)) (l 0))) (f (f (l 13) (l 3)) (l 7))) (l 2)))),
(f (f (f (l 10) (l 17)) (l 3)) (f (f (f (f (l 2) (f (l 5) (l 16))) (f (f (l 7) (f (l 13) (l 1))) (l 12))) (l 15)) (f (f (l 8) (f (l 9) (f (l 11) (f (f (l 14) (l 6)) (l 0))))) (l 4))))] (by decide +kernel)
def part2328 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (l 12)) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (f (l 9) (l 10))))) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))]
theorem ok_part2328 : Found part2328 :=
  batch [
(f (f (l 15) (l 6)) (f (f (f (f (l 12) (l 1)) (f (f (l 17) (l 3)) (l 9))) (f (l 8) (f (f (f (f (f (l 4) (f (l 11) (l 5))) (l 14)) (l 13)) (f (f (l 16) (l 7)) (l 0))) (l 10)))) (l 2))),
(f (f (f (l 7) (l 0)) (f (l 3) (f (f (f (f (f (f (l 1) (l 16)) (f (l 5) (l 11))) (l 9)) (f (l 14) (l 4))) (l 15)) (f (l 8) (l 17))))) (f (f (l 10) (l 13)) (f (l 2) (f (l 6) (l 12))))),
(f (l 5) (f (f (l 3) (f (f (f (f (l 11) (l 10)) (l 0)) (f (f (f (f (f (l 13) (f (f (l 9) (l 2)) (l 14))) (f (f (l 16) (l 1)) (l 6))) (l 15)) (l 4)) (l 8))) (f (l 7) (l 17)))) (l 12))),
(f (l 8) (f (f (f (l 6) (l 11)) (f (f (l 10) (f (f (f (f (f (l 3) (f (l 7) (l 17))) (l 12)) (f (l 1) (l 5))) (l 14)) (f (l 4) (l 15)))) (f (l 9) (f (l 0) (l 13))))) (f (l 2) (l 16))))] (by decide +kernel)
def part2332 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part2332 : Found part2332 :=
  batch [
(f (l 16) (f (f (f (f (f (f (l 14) (l 3)) (l 8)) (f (f (l 17) (f (f (l 10) (f (l 1) (l 13))) (f (f (l 2) (f (l 12) (l 6))) (l 15)))) (l 4))) (l 7)) (f (f (l 5) (l 11)) (l 0))) (l 9))),
(f (f (l 17) (f (l 8) (f (l 1) (l 11)))) (f (f (f (f (f (f (l 9) (f (l 12) (l 4))) (f (l 16) (l 5))) (f (l 15) (l 0))) (f (f (l 14) (l 2)) (l 7))) (f (l 10) (l 3))) (f (l 13) (l 6)))),
(f (l 3) (f (f (f (l 1) (f (l 13) (l 8))) (f (f (f (f (f (l 7) (l 16)) (f (l 2) (f (l 6) (l 11)))) (f (l 14) (f (l 4) (l 9)))) (l 15)) (f (f (l 17) (l 10)) (l 0)))) (f (l 5) (l 12)))),
(f (f (f (l 11) (l 2)) (l 10)) (f (f (f (f (f (f (f (f (f (l 5) (l 17)) (l 1)) (f (f (l 9) (f (l 13) (l 4))) (l 14))) (l 7)) (f (l 15) (l 3))) (l 8)) (f (l 0) (l 6))) (l 16)) (l 12)))] (by decide +kernel)
def part2336 := [
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (f (l 11) (l 12)) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (f (l 3) (l 4)))) (f (f (f (l 5) (l 6)) (f (f (l 7) (l 8)) (f (l 9) (l 10)))) (f (f (l 11) (l 12)) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))]
theorem ok_part2336 : Found part2336 :=
  batch [
(f (l 14) (f (f (f (l 10) (f (l 11) (l 3))) (f (f (l 1) (f (l 8) (l 12))) (f (f (f (l 2) (l 16)) (f (f (f (l 0) (l 6)) (f (f (l 15) (f (l 4) (l 7))) (l 13))) (l 17))) (l 9)))) (l 5))),
(f (l 17) (f (f (f (f (f (l 1) (f (l 14) (l 7))) (f (l 3) (f (l 6) (l 15)))) (l 16)) (f (l 9) (f (f (f (l 13) (f (l 5) (l 0))) (f (f (l 12) (l 8)) (f (l 11) (l 4)))) (l 2)))) (l 10))),
(f (f (f (f (l 17) (l 7)) (l 2)) (f (l 0) (l 6))) (f (f (l 4) (l 12)) (f (f (f (f (l 10) (f (l 14) (f (f (l 5) (l 11)) (l 1)))) (f (l 13) (l 8))) (f (f (l 9) (l 16)) (l 3))) (l 15)))),
(f (f (l 11) (l 10)) (f (f (f (l 17) (l 4)) (f (f (f (f (l 9) (l 3)) (f (f (f (l 16) (f (l 7) (l 1))) (f (f (l 5) (l 13)) (l 12))) (l 15))) (f (l 8) (f (l 14) (l 2)))) (l 6))) (l 0)))] (by decide +kernel)
def cert116 := ((part2320 ++ part2324) ++ (part2328 ++ (part2332 ++ part2336)))
theorem ok_cert116 : Found cert116 := (Six.append (Six.append ok_part2320 ok_part2324) (Six.append ok_part2328 (Six.append ok_part2332 ok_part2336)))
end Six
