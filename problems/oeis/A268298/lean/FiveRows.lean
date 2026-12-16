import FiveIntervals
open Finset OMA.S_oeis_a268298
namespace A268298

set_option maxHeartbeats 4000000 in
lemma five_intervals {x y : ℕ} (hx : 2000 ≤ x) (hxy : x<y) (hl : 6*x<5*y) (hu : 5*y ≤ 12*x) :
    2*fiveA x y < fiveA y x := by
  by_cases h0 : 17*y ≤ 21*x
  · exact five_range (d:=5) (a:=6) (b:=19) (e:=17) (f:=88) (L:=247) (U:=238)
      hx hxy hu (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  by_cases h1 : 17*y ≤ 22*x
  · exact five_range (d:=17) (a:=21) (b:=64) (e:=17) (f:=93) (L:=267) (U:=263)
      hx hxy hu (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  by_cases h2 : 19*y ≤ 26*x
  · exact five_range (d:=17) (a:=22) (b:=63) (e:=19) (f:=111) (L:=304) (U:=297)
      hx hxy hu (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  by_cases h3 : 17*y ≤ 25*x
  · exact five_range (d:=19) (a:=26) (b:=69) (e:=17) (f:=108) (L:=353) (U:=347)
      hx hxy hu (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  by_cases h4 : 5*y ≤ 8*x
  · exact five_range (d:=17) (a:=25) (b:=60) (e:=1) (f:=7) (L:=427) (U:=416)
      hx hxy hu (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  by_cases h5 : 9*y ≤ 16*x
  · exact five_range (d:=5) (a:=8) (b:=17) (e:=9) (f:=71) (L:=527) (U:=520)
      hx hxy hu (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  by_cases h6 : 20*y ≤ 39*x
  · exact five_range (d:=9) (a:=16) (b:=29) (e:=4) (f:=35) (L:=670) (U:=632)
      hx hxy hu (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  by_cases h7 : 6*y ≤ 13*x
  · exact five_range (d:=20) (a:=39) (b:=61) (e:=6) (f:=59) (L:=802) (U:=789)
      hx hxy hu (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  by_cases h8 : 3*y ≤ 7*x
  · exact five_range (d:=6) (a:=13) (b:=17) (e:=3) (f:=32) (L:=936) (U:=921)
      hx hxy hu (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  exact five_range (d:=3) (a:=7) (b:=8) (e:=1) (f:=11) (L:=1001) (U:=977)
      hx hxy hu (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
