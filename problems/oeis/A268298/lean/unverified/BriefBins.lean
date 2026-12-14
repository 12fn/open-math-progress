import BriefCompare
open Finset OMA.S_oeis_a268298
namespace A268298


set_option maxRecDepth 5000 in
lemma brief_low_5 {Q t : ℕ} (hq : 1000000 ≤ Q) (ht : t<5*Q) (hl : 2*(5*Q)<3*t)
    (hg : 243*(5*Q+1-t) < 122*t) :
    (5*Q).choose (5*Q+1-t) < (t*5).choose (Q-1) := by
  let x := Q/3
  have hq1 : 3*x ≤ Q := by dsimp [x];omega
  have hq2 : Q < 3*(x+1) := by dsimp [x];omega
  have hx : 2048 ≤ x := by dsimp [x];omega
  have hh := brief_compare (N:=49) (K:=3) (M:=15) (J:=6) (u:=2^15)
    hx (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply lt_of_le_of_lt _ (lt_of_lt_of_le hh _)
  · refine le_trans (Nat.choose_le_choose _ ?_) (bin_monotone_half ?_ ?_) <;> omega
  refine le_trans (Nat.choose_le_choose _ ?_) (bin_monotone_half ?_ ?_) <;> omega

set_option maxRecDepth 5000 in
lemma brief_low_11 {Q t : ℕ} (hq : 1000000 ≤ Q) (ht : t<11*Q) (hl : 2*(11*Q)<3*t)
    (hg : 243*(11*Q+1-t) < 62*t) :
    (11*Q).choose (11*Q+1-t) < (t*11).choose (Q-1) := by
  let x := Q/118
  have hq1 : 118*x ≤ Q := by dsimp [x];omega
  have hq2 : Q < 118*(x+1) := by dsimp [x];omega
  have hx : 2048 ≤ x := by dsimp [x];omega
  have hh := brief_compare (N:=11375) (K:=118) (M:=1298) (J:=264) (u:=2^946)
    hx (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply lt_of_le_of_lt _ (lt_of_lt_of_le hh _)
  · refine le_trans (Nat.choose_le_choose _ ?_) (bin_monotone_half ?_ ?_) <;> omega
  refine le_trans (Nat.choose_le_choose _ ?_) (bin_monotone_half ?_ ?_) <;> omega

set_option maxRecDepth 5000 in
lemma brief_high_11 {Q t : ℕ} (hq : 1000000 ≤ Q) (ht : t<11*Q) (hl : 2*(11*Q)<3*t)
    (hg : 67*t ≤ 243*(11*Q+1-t)) :
    (t*11).choose Q < (11*Q).choose (11*Q+1-t) := by
  let x := Q/8
  have hq1 : 8*x ≤ Q := by dsimp [x];omega
  have hq2 : Q < 8*(x+1) := by dsimp [x];omega
  have hx : 2048 ≤ x := by dsimp [x];omega
  have hh := brief_compare (N:=88) (K:=19) (M:=759) (J:=8) (u:=2^65)
    hx (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply lt_of_le_of_lt _ (lt_of_lt_of_le hh _)
  · refine le_trans (Nat.choose_le_choose _ ?_) (bin_monotone_half ?_ ?_) <;> omega
  refine le_trans (Nat.choose_le_choose _ ?_) (bin_monotone_half ?_ ?_) <;> omega

set_option maxRecDepth 5000 in
lemma brief_low_17 {Q t : ℕ} (hq : 1000000 ≤ Q) (ht : t<17*Q) (hl : 2*(17*Q)<3*t)
    (hg : 243*(17*Q+1-t) < 21*t) :
    (17*Q).choose (17*Q+1-t) < (t*17).choose (Q-1) := by
  let x := Q/2
  have hq1 : 2*x ≤ Q := by dsimp [x];omega
  have hq2 : Q < 2*(x+1) := by dsimp [x];omega
  have hx : 2048 ≤ x := by dsimp [x];omega
  have hh := brief_compare (N:=532) (K:=2) (M:=34) (J:=3) (u:=2^15)
    hx (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply lt_of_le_of_lt _ (lt_of_lt_of_le hh _)
  · refine le_trans (Nat.choose_le_choose _ ?_) (bin_monotone_half ?_ ?_) <;> omega
  refine le_trans (Nat.choose_le_choose _ ?_) (bin_monotone_half ?_ ?_) <;> omega

set_option maxRecDepth 5000 in
lemma brief_high_17 {Q t : ℕ} (hq : 1000000 ≤ Q) (ht : t<17*Q) (hl : 2*(17*Q)<3*t)
    (hg : 54*t ≤ 243*(17*Q+1-t)) :
    (t*17).choose Q < (17*Q).choose (17*Q+1-t) := by
  let x := Q/1
  have hq1 : 1*x ≤ Q := by dsimp [x];omega
  have hq2 : Q < 1*(x+1) := by dsimp [x];omega
  have hx : 2048 ≤ x := by dsimp [x];omega
  have hh := brief_compare (N:=17) (K:=3) (M:=237) (J:=1) (u:=2^10)
    hx (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply lt_of_le_of_lt _ (lt_of_lt_of_le hh _)
  · refine le_trans (Nat.choose_le_choose _ ?_) (bin_monotone_half ?_ ?_) <;> omega
  refine le_trans (Nat.choose_le_choose _ ?_) (bin_monotone_half ?_ ?_) <;> omega

set_option maxRecDepth 5000 in
lemma brief_low_23 {Q t : ℕ} (hq : 1000000 ≤ Q) (ht : t<23*Q) (hl : 2*(23*Q)<3*t)
    (hg : 243*(23*Q+1-t) < 21*t) :
    (23*Q).choose (23*Q+1-t) < (t*23).choose (Q-1) := by
  let x := Q/3
  have hq1 : 3*x ≤ Q := by dsimp [x];omega
  have hq2 : Q < 3*(x+1) := by dsimp [x];omega
  have hx : 2048 ≤ x := by dsimp [x];omega
  have hh := brief_compare (N:=1460) (K:=3) (M:=69) (J:=6) (u:=2^30)
    hx (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply lt_of_le_of_lt _ (lt_of_lt_of_le hh _)
  · refine le_trans (Nat.choose_le_choose _ ?_) (bin_monotone_half ?_ ?_) <;> omega
  refine le_trans (Nat.choose_le_choose _ ?_) (bin_monotone_half ?_ ?_) <;> omega

set_option maxRecDepth 5000 in
lemma brief_high_23 {Q t : ℕ} (hq : 1000000 ≤ Q) (ht : t<23*Q) (hl : 2*(23*Q)<3*t)
    (hg : 54*t ≤ 243*(23*Q+1-t)) :
    (t*23).choose Q < (23*Q).choose (23*Q+1-t) := by
  let x := Q/1
  have hq1 : 1*x ≤ Q := by dsimp [x];omega
  have hq2 : Q < 1*(x+1) := by dsimp [x];omega
  have hx : 2048 ≤ x := by dsimp [x];omega
  have hh := brief_compare (N:=23) (K:=4) (M:=433) (J:=1) (u:=2^11)
    hx (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply lt_of_le_of_lt _ (lt_of_lt_of_le hh _)
  · refine le_trans (Nat.choose_le_choose _ ?_) (bin_monotone_half ?_ ?_) <;> omega
  refine le_trans (Nat.choose_le_choose _ ?_) (bin_monotone_half ?_ ?_) <;> omega

set_option maxRecDepth 5000 in
lemma brief_low_29 {Q t : ℕ} (hq : 1000000 ≤ Q) (ht : t<29*Q) (hl : 2*(29*Q)<3*t)
    (hg : 243*(29*Q+1-t) < 19*t) :
    (29*Q).choose (29*Q+1-t) < (t*29).choose (Q-1) := by
  let x := Q/17
  have hq1 : 17*x ≤ Q := by dsimp [x];omega
  have hq2 : Q < 17*(x+1) := by dsimp [x];omega
  have hx : 2048 ≤ x := by dsimp [x];omega
  have hh := brief_compare (N:=13260) (K:=17) (M:=493) (J:=36) (u:=2^186)
    hx (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply lt_of_le_of_lt _ (lt_of_lt_of_le hh _)
  · refine le_trans (Nat.choose_le_choose _ ?_) (bin_monotone_half ?_ ?_) <;> omega
  refine le_trans (Nat.choose_le_choose _ ?_) (bin_monotone_half ?_ ?_) <;> omega

set_option maxRecDepth 5000 in
lemma brief_high_29 {Q t : ℕ} (hq : 1000000 ≤ Q) (ht : t<29*Q) (hl : 2*(29*Q)<3*t)
    (hg : 20*t ≤ 243*(29*Q+1-t)) :
    (t*29).choose Q < (29*Q).choose (29*Q+1-t) := by
  let x := Q/10
  have hq1 : 10*x ≤ Q := by dsimp [x];omega
  have hq2 : Q < 10*(x+1) := by dsimp [x];omega
  have hx : 2048 ≤ x := by dsimp [x];omega
  have hh := brief_compare (N:=290) (K:=22) (M:=7771) (J:=10) (u:=2^111)
    hx (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply lt_of_le_of_lt _ (lt_of_lt_of_le hh _)
  · refine le_trans (Nat.choose_le_choose _ ?_) (bin_monotone_half ?_ ?_) <;> omega
  refine le_trans (Nat.choose_le_choose _ ?_) (bin_monotone_half ?_ ?_) <;> omega
