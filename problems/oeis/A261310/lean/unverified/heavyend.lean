
namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

set_option maxHeartbeats 2500000 in
theorem many_oversize (hc : ¬ (X n).Prime)
    (hs : 12*(2072656658160931119488*(12*K b n+31))^2 ≤ X b) :
    151 ≤ G b n := by
  let W : ℕ := 2072656658160931119488
  have hw : W * cost b n ≤ X b := h.scale_cost hc hs
  have hh0 : Bounded b n W 0 1 := h.start_group hw
  have inc1 {r y : ℕ} (c : Bounded b n W r y) :
      Bounded b n W (r+1) (2*y+5) := h.heavy_group c hw 1 1036328329080465559744 2 5
        (by decide +kernel) (by unfold W; decide +kernel) (by unfold W; decide +kernel) (by decide +kernel)
  have inc2 {r y : ℕ} (c : Bounded b n W r y) :
      Bounded b n W (r+2) (2*y+182105756451) := h.heavy_group c hw 2 45526328723 45526549500 182105756451
        (by decide +kernel) (by unfold W; decide +kernel) (by unfold W; decide +kernel) (by decide +kernel)
  have inc3 {r y : ℕ} (c : Bounded b n W r y) :
      Bounded b n W (r+3) (2*y+805150474489635) := h.heavy_group c hw 3 11584115 178922313716752 805150474489635
        (by decide +kernel) (by unfold W; decide +kernel) (by unfold W; decide +kernel) (by decide +kernel)
  have inc4 {r y : ℕ} (c : Bounded b n W r y) :
      Bounded b n W (r+4) (2*y+57335083051224461) := h.heavy_group c hw 4 192800 10750293870129311 57335083051224461
        (by decide +kernel) (by unfold W; decide +kernel) (by unfold W; decide +kernel) (by decide +kernel)
  have inc5 {r y : ℕ} (c : Bounded b n W r y) :
      Bounded b n W (r+5) (2*y+776189099357266133) := h.heavy_group c hw 5 16690 124185539734028228 776189099357266133
        (by decide +kernel) (by unfold W; decide +kernel) (by unfold W; decide +kernel) (by decide +kernel)
  have inc6 {r y : ℕ} (c : Bounded b n W r y) :
      Bounded b n W (r+6) (2*y+4553033572566579477) := h.heavy_group c hw 6 3278 632293062282163246 4553033572566579477
        (by decide +kernel) (by unfold W; decide +kernel) (by unfold W; decide +kernel) (by decide +kernel)
  have inc7 {r y : ℕ} (c : Bounded b n W r y) :
      Bounded b n W (r+7) (2*y+16501349092788584370) := h.heavy_group c hw 7 1026 2020133195088626823 16501349092788584370
        (by decide +kernel) (by unfold W; decide +kernel) (by unfold W; decide +kernel) (by decide +kernel)
  have inc8 {r y : ℕ} (c : Bounded b n W r y) :
      Bounded b n W (r+8) (2*y+44176431151345617671) := h.heavy_group c hw 8 429 4831367501540631981 44176431151345617671
        (by decide +kernel) (by unfold W; decide +kernel) (by unfold W; decide +kernel) (by decide +kernel)
  have inc9 {r y : ℕ} (c : Bounded b n W r y) :
      Bounded b n W (r+9) (2*y+96543568851458624205) := h.heavy_group c hw 9 218 9507599349362069356 96543568851458624205
        (by decide +kernel) (by unfold W; decide +kernel) (by unfold W; decide +kernel) (by decide +kernel)
  have inc11 {r y : ℕ} (c : Bounded b n W r y) :
      Bounded b n W (r+11) (2*y+312479896764320146183) := h.heavy_group c hw 11 80 25908208227011638994 312479896764320146183
        (by decide +kernel) (by unfold W; decide +kernel) (by unfold W; decide +kernel) (by decide +kernel)
  have hh1 : Bounded b n W 1 7 := inc1 (r := 0) (y := 1) hh0
  have hh2 : Bounded b n W 2 19 := inc1 (r := 1) (y := 7) hh1
  have hh3 : Bounded b n W 3 43 := inc1 (r := 2) (y := 19) hh2
  have hh4 : Bounded b n W 4 91 := inc1 (r := 3) (y := 43) hh3
  have hh5 : Bounded b n W 5 187 := inc1 (r := 4) (y := 91) hh4
  have hh6 : Bounded b n W 6 379 := inc1 (r := 5) (y := 187) hh5
  have hh7 : Bounded b n W 7 763 := inc1 (r := 6) (y := 379) hh6
  have hh8 : Bounded b n W 8 1531 := inc1 (r := 7) (y := 763) hh7
  have hh9 : Bounded b n W 9 3067 := inc1 (r := 8) (y := 1531) hh8
  have hh10 : Bounded b n W 10 6139 := inc1 (r := 9) (y := 3067) hh9
  have hh11 : Bounded b n W 11 12283 := inc1 (r := 10) (y := 6139) hh10
  have hh12 : Bounded b n W 12 24571 := inc1 (r := 11) (y := 12283) hh11
  have hh13 : Bounded b n W 13 49147 := inc1 (r := 12) (y := 24571) hh12
  have hh14 : Bounded b n W 14 98299 := inc1 (r := 13) (y := 49147) hh13
  have hh15 : Bounded b n W 15 196603 := inc1 (r := 14) (y := 98299) hh14
  have hh16 : Bounded b n W 16 393211 := inc1 (r := 15) (y := 196603) hh15
  have hh17 : Bounded b n W 17 786427 := inc1 (r := 16) (y := 393211) hh16
  have hh18 : Bounded b n W 18 1572859 := inc1 (r := 17) (y := 786427) hh17
  have hh19 : Bounded b n W 19 3145723 := inc1 (r := 18) (y := 1572859) hh18
  have hh20 : Bounded b n W 20 6291451 := inc1 (r := 19) (y := 3145723) hh19
  have hh21 : Bounded b n W 21 12582907 := inc1 (r := 20) (y := 6291451) hh20
  have hh22 : Bounded b n W 22 25165819 := inc1 (r := 21) (y := 12582907) hh21
  have hh23 : Bounded b n W 23 50331643 := inc1 (r := 22) (y := 25165819) hh22
  have hh24 : Bounded b n W 24 100663291 := inc1 (r := 23) (y := 50331643) hh23
  have hh25 : Bounded b n W 25 201326587 := inc1 (r := 24) (y := 100663291) hh24
  have hh26 : Bounded b n W 26 402653179 := inc1 (r := 25) (y := 201326587) hh25
  have hh27 : Bounded b n W 27 805306363 := inc1 (r := 26) (y := 402653179) hh26
  have hh28 : Bounded b n W 28 1610612731 := inc1 (r := 27) (y := 805306363) hh27
  have hh29 : Bounded b n W 29 3221225467 := inc1 (r := 28) (y := 1610612731) hh28
  have hh30 : Bounded b n W 30 6442450939 := inc1 (r := 29) (y := 3221225467) hh29
  have hh31 : Bounded b n W 31 12884901883 := inc1 (r := 30) (y := 6442450939) hh30
  have hh32 : Bounded b n W 32 25769803771 := inc1 (r := 31) (y := 12884901883) hh31
  have hh33 : Bounded b n W 33 51539607547 := inc1 (r := 32) (y := 25769803771) hh32
  have hh34 : Bounded b n W 34 103079215099 := inc1 (r := 33) (y := 51539607547) hh33
  have hh35 : Bounded b n W 35 206158430203 := inc1 (r := 34) (y := 103079215099) hh34
  have hh37 : Bounded b n W 37 594422616857 := inc2 (r := 35) (y := 206158430203) hh35
  have hh39 : Bounded b n W 39 1370950990165 := inc2 (r := 37) (y := 594422616857) hh37
  have hh41 : Bounded b n W 41 2924007736781 := inc2 (r := 39) (y := 1370950990165) hh39
  have hh43 : Bounded b n W 43 6030121230013 := inc2 (r := 41) (y := 2924007736781) hh41
  have hh45 : Bounded b n W 45 12242348216477 := inc2 (r := 43) (y := 6030121230013) hh43
  have hh47 : Bounded b n W 47 24666802189405 := inc2 (r := 45) (y := 12242348216477) hh45
  have hh49 : Bounded b n W 49 49515710135261 := inc2 (r := 47) (y := 24666802189405) hh47
  have hh51 : Bounded b n W 51 99213526026973 := inc2 (r := 49) (y := 49515710135261) hh49
  have hh53 : Bounded b n W 53 198609157810397 := inc2 (r := 51) (y := 99213526026973) hh51
  have hh55 : Bounded b n W 55 397400421377245 := inc2 (r := 53) (y := 198609157810397) hh53
  have hh57 : Bounded b n W 57 794982948510941 := inc2 (r := 55) (y := 397400421377245) hh55
  have hh59 : Bounded b n W 59 1590148002778333 := inc2 (r := 57) (y := 794982948510941) hh57
  have hh62 : Bounded b n W 62 3985446480046301 := inc3 (r := 59) (y := 1590148002778333) hh59
  have hh65 : Bounded b n W 65 8776043434582237 := inc3 (r := 62) (y := 3985446480046301) hh62
  have hh68 : Bounded b n W 68 18357237343654109 := inc3 (r := 65) (y := 8776043434582237) hh65
  have hh71 : Bounded b n W 71 37519625161797853 := inc3 (r := 68) (y := 18357237343654109) hh68
  have hh74 : Bounded b n W 74 75844400798085341 := inc3 (r := 71) (y := 37519625161797853) hh71
  have hh77 : Bounded b n W 77 152493952070660317 := inc3 (r := 74) (y := 75844400798085341) hh74
  have hh81 : Bounded b n W 81 362322987192545095 := inc4 (r := 77) (y := 152493952070660317) hh77
  have hh85 : Bounded b n W 85 781981057436314651 := inc4 (r := 81) (y := 362322987192545095) hh81
  have hh89 : Bounded b n W 89 1621297197923853763 := inc4 (r := 85) (y := 781981057436314651) hh85
  have hh93 : Bounded b n W 93 3299929478898931987 := inc4 (r := 89) (y := 1621297197923853763) hh89
  have hh98 : Bounded b n W 98 7376048057155130107 := inc5 (r := 93) (y := 3299929478898931987) hh93
  have hh103 : Bounded b n W 103 15528285213667526347 := inc5 (r := 98) (y := 7376048057155130107) hh98
  have hh109 : Bounded b n W 109 35609603999901632171 := inc6 (r := 103) (y := 15528285213667526347) hh103
  have hh115 : Bounded b n W 115 75772241572369843819 := inc6 (r := 109) (y := 35609603999901632171) hh109
  have hh122 : Bounded b n W 122 168045832237528272008 := inc7 (r := 115) (y := 75772241572369843819) hh115
  have hh130 : Bounded b n W 130 380268095626402161687 := inc8 (r := 122) (y := 168045832237528272008) hh122
  have hh139 : Bounded b n W 139 857079760104262947579 := inc9 (r := 130) (y := 380268095626402161687) hh130
  have hh150 : Bounded b n W 150 2026639416972846041341 := inc11 (r := 139) (y := 857079760104262947579) hh139
  exact h.finish_group (k := 150) (z := 2026639416972846041341) (W := W) hh150 (by unfold W; decide +kernel)

theorem tail_many (hc : ¬ (X n).Prime) (hp : 7423324954239199027046423520156332469633548205395617645572714229 ≤ X b)
    (hk : K b n ≤ 1000000000) : 151 ≤ G b n := by
  apply h.many_oversize hc
  have h1 := Nat.mul_le_mul_left 2072656658160931119488 (show 12*K b n+31 ≤ 12*1000000000+31 by omega)
  exact (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left h1 2)).trans
    ((by decide +kernel : 12*(2072656658160931119488*(12*1000000000+31))^2 ≤ 7423324954239199027046423520156332469633548205395617645572714229).trans hp)
end Cycle
