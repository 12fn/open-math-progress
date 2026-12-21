import Verify
namespace Six
open Tree
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def part1780 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (l 10) (f (f (l 11) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))))]
theorem ok_part1780 : Found part1780 :=
  batch [
(f (f (l 6) (l 17)) (f (f (l 12) (f (f (l 10) (l 4)) (l 1))) (f (f (f (l 15) (f (l 3) (l 8))) (f (f (f (l 7) (f (l 11) (f (l 0) (l 14)))) (f (l 16) (f (l 13) (l 2)))) (l 9))) (l 5)))),
(f (f (f (l 13) (l 1)) (f (l 16) (f (f (f (f (f (f (l 7) (l 12)) (f (l 15) (f (l 4) (l 2)))) (f (f (l 5) (l 11)) (l 3))) (l 8)) (l 9)) (l 17)))) (f (f (f (l 0) (l 10)) (l 6)) (l 14))),
(f (f (f (f (l 7) (f (l 4) (f (l 16) (f (l 17) (f (f (l 14) (f (l 10) (l 0))) (f (l 9) (l 12))))))) (l 8)) (f (l 3) (l 11))) (f (f (f (l 5) (l 2)) (l 15)) (f (l 6) (f (l 13) (l 1))))),
(f (l 16) (f (l 1) (f (f (f (f (f (f (f (f (l 11) (f (l 17) (l 0))) (f (l 6) (l 12))) (l 5)) (l 14)) (f (l 9) (l 2))) (f (f (l 15) (l 7)) (l 3))) (f (l 10) (f (l 4) (l 13)))) (l 8))))] (by decide +kernel)
def part1784 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (l 11)) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1784 : Found part1784 :=
  batch [
(f (l 14) (f (f (l 11) (f (f (f (f (f (l 6) (f (f (f (f (l 8) (l 0)) (l 13)) (f (f (l 3) (f (l 10) (l 4))) (l 17))) (l 15))) (f (l 16) (l 7))) (l 2)) (l 5)) (f (l 12) (l 9)))) (l 1))),
(f (f (f (l 8) (f (l 14) (l 2))) (f (f (f (l 3) (f (l 5) (l 13))) (f (f (f (l 10) (l 0)) (l 7)) (l 15))) (f (l 9) (l 16)))) (f (f (l 17) (l 4)) (f (f (f (l 1) (l 12)) (l 11)) (l 6)))),
(f (f (f (f (l 17) (f (l 9) (l 0))) (f (l 13) (f (f (l 15) (l 4)) (f (f (l 2) (l 11)) (l 7))))) (f (l 3) (l 6))) (f (f (f (l 10) (f (l 1) (l 12))) (f (l 14) (l 8))) (f (l 16) (l 5)))),
(f (f (l 6) (l 10)) (f (f (l 5) (f (f (f (f (l 3) (f (l 9) (l 16))) (f (f (f (f (l 7) (f (l 2) (l 11))) (f (l 15) (l 4))) (l 14)) (f (l 12) (l 0)))) (l 8)) (l 17))) (f (l 1) (l 13))))] (by decide +kernel)
def part1788 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (l 12))) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))]
theorem ok_part1788 : Found part1788 :=
  batch [
(f (l 3) (f (f (l 12) (f (l 14) (f (l 7) (f (f (l 4) (l 15)) (f (f (f (f (l 6) (f (l 10) (f (l 0) (f (l 5) (l 13))))) (f (l 8) (f (l 11) (l 2)))) (f (l 17) (l 1))) (l 9)))))) (l 16))),
(f (l 2) (f (f (f (l 15) (l 9)) (f (f (f (f (l 3) (l 6)) (l 14)) (f (f (l 1) (l 13)) (l 11))) (l 17))) (f (f (f (f (f (l 16) (l 8)) (f (l 4) (l 0))) (f (l 12) (l 5))) (l 10)) (l 7)))),
(f (f (f (f (l 13) (f (f (l 8) (l 16)) (f (f (l 10) (l 4)) (l 0)))) (l 17)) (l 5)) (f (f (f (l 9) (f (l 1) (l 14))) (f (f (l 7) (l 15)) (f (l 3) (l 11)))) (f (l 2) (f (l 12) (l 6))))),
(f (l 9) (f (f (f (l 6) (f (l 15) (f (l 0) (l 12)))) (f (l 17) (f (l 2) (f (l 4) (l 10))))) (f (l 1) (f (f (f (l 16) (f (f (l 8) (l 11)) (l 3))) (f (l 14) (f (l 5) (l 13)))) (l 7)))))] (by decide +kernel)
def part1792 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (l 10) (f (l 11) (f (l 12) (l 13)))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (l 5) (f (f (l 6) (l 7)) (f (l 8) (l 9))))) (f (f (f (l 10) (l 11)) (f (l 12) (l 13))) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (l 14) (f (l 15) (f (l 16) (l 17)))))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (l 12) (f (l 13) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))))]
theorem ok_part1792 : Found part1792 :=
  batch [
(f (f (f (l 0) (f (l 4) (l 16))) (l 13)) (f (f (l 8) (f (f (f (f (l 2) (f (l 11) (l 6))) (l 14)) (f (f (l 1) (f (l 12) (l 5))) (l 17))) (l 9))) (f (l 15) (f (l 3) (f (l 10) (l 7)))))),
(f (f (l 13) (f (f (f (l 1) (f (l 7) (l 10))) (l 16)) (l 5))) (f (l 8) (f (f (l 12) (l 2)) (f (f (f (f (f (l 14) (l 0)) (l 11)) (l 9)) (f (l 3) (f (l 4) (l 17)))) (f (l 15) (l 6)))))),
(f (f (l 15) (l 9)) (f (f (f (f (l 8) (l 16)) (f (f (f (l 7) (l 13)) (f (f (l 14) (l 0)) (l 11))) (l 5))) (l 3)) (f (f (l 4) (f (l 6) (f (f (l 2) (l 10)) (l 12)))) (f (l 17) (l 1))))),
(f (f (f (f (l 6) (f (l 13) (l 0))) (f (f (f (l 9) (l 12)) (l 3)) (l 17))) (l 7)) (f (f (f (l 15) (l 1)) (l 8)) (f (l 14) (f (f (l 16) (f (f (l 11) (l 4)) (l 10))) (f (l 5) (l 2))))))] (by decide +kernel)
def part1796 := [
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (l 12) (f (f (l 13) (l 14)) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (l 14) (f (l 15) (f (l 16) (l 17))))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (f (l 12) (l 13)) (f (f (l 14) (l 15)) (f (l 16) (l 17)))))))),
(f (f (f (l 0) (l 1)) (f (l 2) (l 3))) (f (f (l 4) (f (f (l 5) (l 6)) (f (l 7) (f (l 8) (l 9))))) (f (l 10) (f (l 11) (f (f (l 12) (f (l 13) (l 14))) (f (l 15) (f (l 16) (l 17))))))))]
theorem ok_part1796 : Found part1796 :=
  batch [
(f (f (l 4) (l 11)) (f (l 2) (f (l 7) (f (f (l 15) (l 5)) (f (l 13) (f (f (f (f (l 3) (f (l 12) (l 8))) (f (f (l 0) (l 10)) (f (l 14) (l 6)))) (f (l 1) (l 17))) (f (l 16) (l 9)))))))),
(f (f (f (l 0) (f (l 9) (l 10))) (f (f (l 6) (l 13)) (l 4))) (f (f (f (l 17) (l 2)) (f (f (f (l 11) (f (l 1) (l 12))) (f (l 15) (l 7))) (f (l 14) (l 5)))) (f (l 3) (f (l 16) (l 8))))),
(f (f (f (f (l 14) (l 7)) (l 1)) (f (f (f (f (l 11) (l 3)) (l 10)) (f (l 9) (l 16))) (l 13))) (f (f (l 5) (f (l 17) (l 0))) (f (l 8) (f (f (l 6) (l 12)) (f (l 2) (f (l 4) (l 15))))))),
(f (f (f (f (f (l 15) (f (f (f (l 0) (l 11)) (l 10)) (l 9))) (l 13)) (f (f (l 3) (l 16)) (l 5))) (l 7)) (f (f (f (l 6) (l 14)) (l 1)) (f (l 17) (f (l 8) (f (l 2) (f (l 12) (l 4)))))))] (by decide +kernel)
def cert089 := ((part1780 ++ part1784) ++ (part1788 ++ (part1792 ++ part1796)))
theorem ok_cert089 : Found cert089 := (Six.append (Six.append ok_part1780 ok_part1784) (Six.append ok_part1788 (Six.append ok_part1792 ok_part1796)))
end Six
