
set_option maxHeartbeats 50000 in
theorem block2 {k z : ℕ} (hbig : 68514318644421639919854954486730290349 ≤ X b) (hw : 2400000000000000000 * B b ≤ X b) (c : Covered b n 2400000000000000000 k z) :
      Covered b n 2400000000000000000 (k+2) (2*z+19719526+2*(11+19722464)) :=
    h.group (m := 2) c hw 121688649046 19722464 19719526 (by decide +kernel) (by decide +kernel)
      (le_trans (by decide +kernel) (Nat.mul_le_mul_left 19719526 hbig))

set_option maxHeartbeats 50000 in
theorem block3 {k z : ℕ} (hbig : 68514318644421639919854954486730290349 ≤ X b) (hw : 2400000000000000000 * B b ≤ X b) (c : Covered b n 2400000000000000000 k z) :
      Covered b n 2400000000000000000 (k+3) (2*z+40350248530+3*(11+40350486342)) :=
    h.group (m := 3) c hw 59478837 40350486342 40350248530 (by decide +kernel) (by decide +kernel)
      (le_trans (by decide +kernel) (Nat.mul_le_mul_left 40350248530 hbig))

set_option maxHeartbeats 50000 in
theorem block4 {k z : ℕ} (hbig : 68514318644421639919854954486730290349 ≤ X b) (hw : 2400000000000000000 * B b ≤ X b) (c : Covered b n 2400000000000000000 k z) :
      Covered b n 2400000000000000000 (k+4) (2*z+3911954029182+4*(11+3911948557877)) :=
    h.group (m := 4) c hw 613505 3911948557877 3911954029182 (by decide +kernel) (by decide +kernel)
      (le_trans (by decide +kernel) (Nat.mul_le_mul_left 3911954029182 hbig))

set_option maxHeartbeats 50000 in
theorem block5 {k z : ℕ} (hbig : 68514318644421639919854954486730290349 ≤ X b) (hw : 2400000000000000000 * B b ≤ X b) (c : Covered b n 2400000000000000000 k z) :
      Covered b n 2400000000000000000 (k+5) (2*z+82562733727830+5*(11+82556499604417)) :=
    h.group (m := 5) c hw 29071 82556499604417 82562733727830 (by decide +kernel) (by decide +kernel)
      (le_trans (by decide +kernel) (Nat.mul_le_mul_left 82562733727830 hbig))

set_option maxHeartbeats 50000 in
theorem block6 {k z : ℕ} (hbig : 68514318644421639919854954486730290349 ≤ X b) (hw : 2400000000000000000 * B b ≤ X b) (c : Covered b n 2400000000000000000 k z) :
      Covered b n 2400000000000000000 (k+6) (2*z+728802453224545+6*(11+729040097205347)) :=
    h.group (m := 6) c hw 3292 729040097205347 728802453224545 (by decide +kernel) (by decide +kernel)
      (le_trans (by decide +kernel) (Nat.mul_le_mul_left 728802453224545 hbig))

set_option maxHeartbeats 50000 in
theorem block7 {k z : ℕ} (hbig : 68514318644421639919854954486730290349 ≤ X b) (hw : 2400000000000000000 * B b ≤ X b) (c : Covered b n 2400000000000000000 k z) :
      Covered b n 2400000000000000000 (k+7) (2*z+3747259167743308+7*(11+3732503888024884)) :=
    h.group (m := 7) c hw 643 3732503888024884 3747259167743308 (by decide +kernel) (by decide +kernel)
      (le_trans (by decide +kernel) (Nat.mul_le_mul_left 3747259167743308 hbig))

set_option maxHeartbeats 50000 in
theorem block8 {k z : ℕ} (hbig : 68514318644421639919854954486730290349 ≤ X b) (hw : 2400000000000000000 * B b ≤ X b) (c : Covered b n 2400000000000000000 k z) :
      Covered b n 2400000000000000000 (k+8) (2*z+13087858621300442+8*(11+13333333333333334)) :=
    h.group (m := 8) c hw 180 13333333333333334 13087858621300442 (by decide +kernel) (by decide +kernel)
      (le_trans (by decide +kernel) (Nat.mul_le_mul_left 13087858621300442 hbig))

theorem at_least_142 (hbig : 68514318644421639919854954486730290349 ≤ X b)
    (hcomp : ¬ (X n).Prime) : 142 ≤ K b n := by
  let W : ℕ := 2400000000000000000
  have hw : W * B b ≤ X b := by
    have hs : B b * B b ≤ 11 * X b + 10 := Nat.sqrt_le _
    have ht : W * W * (11 * X b + 10) ≤ X b * X b := by
      unfold W
      nlinarith only [hbig, Nat.mul_le_mul_right (X b) hbig]
    have hu := (Nat.mul_le_mul_left (W*W) hs).trans ht
    nlinarith only [hu]
  have h0 : Covered b n W 0 10 := by
    refine ⟨?_, fun _ _ _ _ hk => by omega⟩
    unfold W
    omega
  have h1 : Covered b n W 1 42 := h.single (k := 0) (z := 10) h0 hw
  have h2 : Covered b n W 2 106 := h.single (k := 1) (z := 42) h1 hw
  have h3 : Covered b n W 3 234 := h.single (k := 2) (z := 106) h2 hw
  have h4 : Covered b n W 4 490 := h.single (k := 3) (z := 234) h3 hw
  have h5 : Covered b n W 5 1002 := h.single (k := 4) (z := 490) h4 hw
  have h6 : Covered b n W 6 2026 := h.single (k := 5) (z := 1002) h5 hw
  have h7 : Covered b n W 7 4074 := h.single (k := 6) (z := 2026) h6 hw
  have h8 : Covered b n W 8 8170 := h.single (k := 7) (z := 4074) h7 hw
  have h9 : Covered b n W 9 16362 := h.single (k := 8) (z := 8170) h8 hw
  have h10 : Covered b n W 10 32746 := h.single (k := 9) (z := 16362) h9 hw
  have h11 : Covered b n W 11 65514 := h.single (k := 10) (z := 32746) h10 hw
  have h12 : Covered b n W 12 131050 := h.single (k := 11) (z := 65514) h11 hw
  have h13 : Covered b n W 13 262122 := h.single (k := 12) (z := 131050) h12 hw
  have h14 : Covered b n W 14 524266 := h.single (k := 13) (z := 262122) h13 hw
  have h15 : Covered b n W 15 1048554 := h.single (k := 14) (z := 524266) h14 hw
  have h16 : Covered b n W 16 2097130 := h.single (k := 15) (z := 1048554) h15 hw
  have h17 : Covered b n W 17 4194282 := h.single (k := 16) (z := 2097130) h16 hw
  have h18 : Covered b n W 18 8388586 := h.single (k := 17) (z := 4194282) h17 hw
  have h19 : Covered b n W 19 16777194 := h.single (k := 18) (z := 8388586) h18 hw
  have h20 : Covered b n W 20 33554410 := h.single (k := 19) (z := 16777194) h19 hw
  have h21 : Covered b n W 21 67108842 := h.single (k := 20) (z := 33554410) h20 hw
  have h23 : Covered b n W 23 193382160 := h.block2 (k := 21) (z := 67108842) hbig hw h21
  have h25 : Covered b n W 25 445928796 := h.block2 (k := 23) (z := 193382160) hbig hw h23
  have h27 : Covered b n W 27 951022068 := h.block2 (k := 25) (z := 445928796) hbig hw h25
  have h29 : Covered b n W 29 1961208612 := h.block2 (k := 27) (z := 951022068) hbig hw h27
  have h31 : Covered b n W 31 3981581700 := h.block2 (k := 29) (z := 1961208612) hbig hw h29
  have h33 : Covered b n W 33 8022327876 := h.block2 (k := 31) (z := 3981581700) hbig hw h31
  have h35 : Covered b n W 35 16103820228 := h.block2 (k := 33) (z := 8022327876) hbig hw h33
  have h37 : Covered b n W 37 32266804932 := h.block2 (k := 35) (z := 16103820228) hbig hw h35
  have h39 : Covered b n W 39 64592774340 := h.block2 (k := 37) (z := 32266804932) hbig hw h37
  have h41 : Covered b n W 41 129244713156 := h.block2 (k := 39) (z := 64592774340) hbig hw h39
  have h43 : Covered b n W 43 258548590788 := h.block2 (k := 41) (z := 129244713156) hbig hw h41
  have h46 : Covered b n W 46 678498889165 := h.block3 (k := 43) (z := 258548590788) hbig hw h43
  have h49 : Covered b n W 49 1518399485919 := h.block3 (k := 46) (z := 678498889165) hbig hw h46
  have h52 : Covered b n W 52 3198200679427 := h.block3 (k := 49) (z := 1518399485919) hbig hw h49
  have h55 : Covered b n W 55 6557803066443 := h.block3 (k := 52) (z := 3198200679427) hbig hw h52
  have h58 : Covered b n W 58 13277007840475 := h.block3 (k := 55) (z := 6557803066443) hbig hw h55
  have h61 : Covered b n W 61 26715417388539 := h.block3 (k := 58) (z := 13277007840475) hbig hw h58
  have h64 : Covered b n W 64 53592236484667 := h.block3 (k := 61) (z := 26715417388539) hbig hw h61
  have h68 : Covered b n W 68 126744221230068 := h.block4 (k := 64) (z := 53592236484667) hbig hw h64
  have h72 : Covered b n W 72 273048190720870 := h.block4 (k := 68) (z := 126744221230068) hbig hw h68
  have h76 : Covered b n W 76 565656129702474 := h.block4 (k := 72) (z := 273048190720870) hbig hw h72
  have h80 : Covered b n W 80 1150872007665682 := h.block4 (k := 76) (z := 565656129702474) hbig hw h76
  have h84 : Covered b n W 84 2321303763592098 := h.block4 (k := 80) (z := 1150872007665682) hbig hw h80
  have h89 : Covered b n W 89 5137952758934166 := h.block5 (k := 84) (z := 2321303763592098) hbig hw h84
  have h94 : Covered b n W 94 10771250749618302 := h.block5 (k := 89) (z := 5137952758934166) hbig hw h89
  have h99 : Covered b n W 99 22037846730986574 := h.block5 (k := 94) (z := 10771250749618302) hbig hw h94
  have h105 : Covered b n W 105 49178736498429841 := h.block6 (k := 99) (z := 22037846730986574) hbig hw h99
  have h111 : Covered b n W 111 103460516033316375 := h.block6 (k := 105) (z := 49178736498429841) hbig hw h105
  have h118 : Covered b n W 118 236795818450550323 := h.block7 (k := 111) (z := 103460516033316375) hbig hw h111
  have h125 : Covered b n W 125 503466423285018219 := h.block7 (k := 118) (z := 236795818450550323) hbig hw h118
  have h133 : Covered b n W 133 1126687371858003640 := h.block8 (k := 125) (z := 503466423285018219) hbig hw h125
  have h141 : Covered b n W 141 2373129269003974482 := h.block8 (k := 133) (z := 1126687371858003640) hbig hw h133
  clear * - h hbig hw hcomp h141 W
  have hc : ¬ (C n).Prime := by simpa [C, h.stop] using hcomp
  by_contra! hs
  have he := h.pre_bound h141 hw h.lt le_rfl hc (by omega)
  have hl : X b ≤ H n := by
    have := h.lt
    rw [H, h.stop]
    unfold X
    omega
  have hup := Nat.mul_le_mul_left W hl
  have hlt := Nat.mul_lt_mul_of_pos_right (show 2373129269003974482+11 < W by decide +kernel)
    (show 0 < X b by omega)
  omega

end Cycle
