import Power11CertOnly
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace A126326Powers
open A126326Squares (State scale baseStep tail tailSeed)
def block11 (v : State ℤ) : State ℤ := ((-366098251945)*v.1+(613569541220)*v.2.1+(564913435171)*v.2.2,(-1129826870342)*v.1+(1893555488739)*v.2.1+(1743396411562)*v.2.2,(-3486792823124)*v.1+(5843758775906)*v.2.1+(5380348311863)*v.2.2)

theorem d_eleven (v : State ℤ) : dStep^[11] v = block11 v := by
  rw [show 11=5+(5+1) by decide,Function.iterate_add_apply,Function.iterate_add_apply,d_five,d_five]
  rcases v with ⟨a,b,c⟩
  simp [Function.iterate_one,dStep,block5,block11]
  ring_nf
  simp

theorem base_thirtythree (v : State ℤ) : baseStep^[33] v = scale 2048 (block11 v) := by
  have h := blocks baseStep dStep 3 2 base_three d_scale 11 v
  simpa [d_eleven] using h

theorem block11_scale (a : ℤ) (v : State ℤ) : block11 (scale a v) = scale a (block11 v) := by
  rcases v with ⟨x,y,z⟩
  simp only [block11,scale,Prod.mk.injEq]
  ring_nf
  simp

theorem observe11 : Function.Semiconj (observe block11) block11 (step coeff11) := by
  intro v
  rcases v with ⟨x,y,z⟩
  simp only [observe,block11,step,coeff11,Prod.mk.injEq]
  ring_nf
  simp

theorem tail_blocks11 (r k : ℕ) :
    tail (r+66*k) = 2048^k*value coeff11 (observe block11 (tailSeed r)) k := by
  unfold tail
  rw [show (r+66*k)%2=r%2 by omega,show (r+66*k)/2=33*k+r/2 by omega,
    Function.iterate_add_apply,first_blocks block11 coeff11 33 2048 base_thirtythree block11_scale observe11]
  rfl

end A126326Powers

namespace A126326Powers
open A126326Squares (tail tailSeed baseStep)

theorem tailSeed_add_two (r : ℕ) : tailSeed (r+2) = baseStep (tailSeed r) := by
  unfold tailSeed
  rw [show (r+2)%2=r%2 by omega,show (r+2)/2=r/2+1 by omega,
    Function.iterate_succ_apply']

theorem tailSeed_value11_0 : tailSeed 0 = (752, 1968, 6594) := by
  rfl

theorem tailSeed_value11_1 : tailSeed 1 = (1618, 5090, 15620) := by
  rfl

theorem tailSeed_value11_2 : tailSeed 2 = (1968, 6594, 19556) := by
  have h := tailSeed_add_two 0
  rw [tailSeed_value11_0] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_3 : tailSeed 3 = (5090, 15620, 48364) := by
  have h := tailSeed_add_two 1
  rw [tailSeed_value11_1] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_4 : tailSeed 4 = (6594, 19556, 61552) := by
  have h := tailSeed_add_two 2
  rw [tailSeed_value11_2] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_5 : tailSeed 5 = (15620, 48364, 149028) := by
  have h := tailSeed_add_two 3
  rw [tailSeed_value11_3] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_6 : tailSeed 6 = (19556, 61552, 188140) := by
  have h := tailSeed_add_two 4
  rw [tailSeed_value11_4] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_7 : tailSeed 7 = (48364, 149028, 460272) := by
  have h := tailSeed_add_two 5
  rw [tailSeed_value11_5] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_8 : tailSeed 8 = (61552, 188140, 583376) := by
  have h := tailSeed_add_two 6
  rw [tailSeed_value11_6] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_9 : tailSeed 9 = (149028, 460272, 1419928) := by
  have h := tailSeed_add_two 7
  rw [tailSeed_value11_7] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_10 : tailSeed 10 = (188140, 583376, 1796208) := by
  have h := tailSeed_add_two 8
  rw [tailSeed_value11_8] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_11 : tailSeed 11 = (460272, 1419928, 4382888) := by
  have h := tailSeed_add_two 9
  rw [tailSeed_value11_9] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_12 : tailSeed 12 = (583376, 1796208, 5549640) := by
  have h := tailSeed_add_two 10
  rw [tailSeed_value11_10] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_13 : tailSeed 13 = (1419928, 4382888, 13524944) := by
  have h := tailSeed_add_two 11
  rw [tailSeed_value11_11] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_14 : tailSeed 14 = (1796208, 5549640, 17117360) := by
  have h := tailSeed_add_two 12
  rw [tailSeed_value11_12] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_15 : tailSeed 15 = (4382888, 13524944, 41741584) := by
  have h := tailSeed_add_two 13
  rw [tailSeed_value11_13] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_16 : tailSeed 16 = (5549640, 17117360, 52840864) := by
  have h := tailSeed_add_two 14
  rw [tailSeed_value11_14] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_17 : tailSeed 17 = (13524944, 41741584, 128817168) := by
  have h := tailSeed_add_two 15
  rw [tailSeed_value11_15] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_18 : tailSeed 18 = (17117360, 52840864, 163051888) := by
  have h := tailSeed_add_two 16
  rw [tailSeed_value11_16] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_19 : tailSeed 19 = (41741584, 128817168, 397550784) := by
  have h := tailSeed_add_two 17
  rw [tailSeed_value11_17] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_20 : tailSeed 20 = (52840864, 163051888, 503232512) := by
  have h := tailSeed_add_two 18
  rw [tailSeed_value11_18] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_21 : tailSeed 21 = (128817168, 397550784, 1226887072) := by
  have h := tailSeed_add_two 19
  rw [tailSeed_value11_19] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_22 : tailSeed 22 = (163051888, 503232512, 1552990848) := by
  have h := tailSeed_add_two 20
  rw [tailSeed_value11_20] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_23 : tailSeed 23 = (397550784, 1226887072, 3786342944) := by
  have h := tailSeed_add_two 21
  rw [tailSeed_value11_21] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_24 : tailSeed 24 = (503232512, 1552990848, 4792807968) := by
  have h := tailSeed_add_two 22
  rw [tailSeed_value11_22] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_25 : tailSeed 25 = (1226887072, 3786342944, 11685132608) := by
  have h := tailSeed_add_two 23
  rw [tailSeed_value11_23] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_26 : tailSeed 26 = (1552990848, 4792807968, 14791114304) := by
  have h := tailSeed_add_two 24
  rw [tailSeed_value11_24] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_27 : tailSeed 27 = (3786342944, 11685132608, 36061862848) := by
  have h := tailSeed_add_two 25
  rw [tailSeed_value11_25] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_28 : tailSeed 28 = (4792807968, 14791114304, 45647478784) := by
  have h := tailSeed_add_two 26
  rw [tailSeed_value11_26] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_29 : tailSeed 29 = (11685132608, 36061862848, 111291570240) := by
  have h := tailSeed_add_two 27
  rw [tailSeed_value11_27] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_30 : tailSeed 30 = (14791114304, 45647478784, 140873798848) := by
  have h := tailSeed_add_two 28
  rw [tailSeed_value11_28] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_31 : tailSeed 31 = (36061862848, 111291570240, 343460326656) := by
  have h := tailSeed_add_two 29
  rw [tailSeed_value11_29] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_32 : tailSeed 32 = (45647478784, 140873798848, 434755284224) := by
  have h := tailSeed_add_two 30
  rw [tailSeed_value11_30] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_33 : tailSeed 33 = (111291570240, 343460326656, 1059963208576) := by
  have h := tailSeed_add_two 31
  rw [tailSeed_value11_31] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_34 : tailSeed 34 = (140873798848, 434755284224, 1341710806272) := by
  have h := tailSeed_add_two 32
  rw [tailSeed_value11_32] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_35 : tailSeed 35 = (343460326656, 1059963208576, 3271184583296) := by
  have h := tailSeed_add_two 33
  rw [tailSeed_value11_33] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_36 : tailSeed 36 = (434755284224, 1341710806272, 4140695151744) := by
  have h := tailSeed_add_two 34
  rw [tailSeed_value11_34] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_37 : tailSeed 37 = (1059963208576, 3271184583296, 10095301347584) := by
  have h := tailSeed_add_two 35
  rw [tailSeed_value11_35] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_38 : tailSeed 38 = (1341710806272, 4140695151744, 12778722960128) := by
  have h := tailSeed_add_two 36
  rw [tailSeed_value11_36] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_39 : tailSeed 39 = (3271184583296, 10095301347584, 31155414611200) := by
  have h := tailSeed_add_two 37
  rw [tailSeed_value11_37] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_40 : tailSeed 40 = (4140695151744, 12778722960128, 39436804914688) := by
  have h := tailSeed_add_two 38
  rw [tailSeed_value11_38] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_41 : tailSeed 41 = (10095301347584, 31155414611200, 96149665446144) := by
  have h := tailSeed_add_two 39
  rw [tailSeed_value11_39] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_42 : tailSeed 42 = (12778722960128, 39436804914688, 121707111366400) := by
  have h := tailSeed_add_two 40
  rw [tailSeed_value11_40] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_43 : tailSeed 43 = (31155414611200, 96149665446144, 296730386641920) := by
  have h := tailSeed_add_two 41
  rw [tailSeed_value11_41] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_44 : tailSeed 44 = (39436804914688, 121707111366400, 375603996471296) := by
  have h := tailSeed_add_two 42
  rw [tailSeed_value11_42] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_45 : tailSeed 45 = (96149665446144, 296730386641920, 915748605846016) := by
  have h := tailSeed_add_two 43
  rw [tailSeed_value11_43] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_46 : tailSeed 46 = (121707111366400, 375603996471296, 1159162828578816) := by
  have h := tailSeed_add_two 44
  rw [tailSeed_value11_44] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_47 : tailSeed 47 = (296730386641920, 915748605846016, 2826119427367424) := by
  have h := tailSeed_add_two 45
  rw [tailSeed_value11_45] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_48 : tailSeed 48 = (375603996471296, 1159162828578816, 3577327420310016) := by
  have h := tailSeed_add_two 46
  rw [tailSeed_value11_46] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_49 : tailSeed 49 = (915748605846016, 2826119427367424, 8721772504835072) := by
  have h := tailSeed_add_two 47
  rw [tailSeed_value11_47] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_50 : tailSeed 50 = (1159162828578816, 3577327420310016, 11040098161992704) := by
  have h := tailSeed_add_two 48
  rw [tailSeed_value11_48] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_51 : tailSeed 51 = (2826119427367424, 8721772504835072, 26916525507447808) := by
  have h := tailSeed_add_two 49
  rw [tailSeed_value11_49] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_52 : tailSeed 52 = (3577327420310016, 11040098161992704, 34071180348067840) := by
  have h := tailSeed_add_two 50
  rw [tailSeed_value11_50] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_53 : tailSeed 53 = (8721772504835072, 26916525507447808, 83067902179501056) := by
  have h := tailSeed_add_two 51
  rw [tailSeed_value11_51] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_54 : tailSeed 54 = (11040098161992704, 34071180348067840, 105148098503486464) := by
  have h := tailSeed_add_two 52
  rw [tailSeed_value11_52] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_55 : tailSeed 55 = (26916525507447808, 83067902179501056, 256358361379123200) := by
  have h := tailSeed_add_two 53
  rw [tailSeed_value11_53] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_56 : tailSeed 56 = (34071180348067840, 105148098503486464, 324500722075258880) := by
  have h := tailSeed_add_two 54
  rw [tailSeed_value11_54] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_57 : tailSeed 57 = (83067902179501056, 256358361379123200, 791155280461355008) := by
  have h := tailSeed_add_two 55
  rw [tailSeed_value11_55] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_58 : tailSeed 58 = (105148098503486464, 324500722075258880, 1001451477468327936) := by
  have h := tailSeed_add_two 56
  rw [tailSeed_value11_56] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_59 : tailSeed 59 = (256358361379123200, 791155280461355008, 2441608202080200704) := by
  have h := tailSeed_add_two 57
  rw [tailSeed_value11_57] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_60 : tailSeed 60 = (324500722075258880, 1001451477468327936, 3090609646230718464) := by
  have h := tailSeed_add_two 58
  rw [tailSeed_value11_58] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_61 : tailSeed 61 = (791155280461355008, 2441608202080200704, 7535120803247575040) := by
  have h := tailSeed_add_two 59
  rw [tailSeed_value11_59] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_62 : tailSeed 62 = (1001451477468327936, 3090609646230718464, 9538023758184230912) := by
  have h := tailSeed_add_two 60
  rw [tailSeed_value11_60] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_63 : tailSeed 63 = (2441608202080200704, 7535120803247575040, 23254363853893242880) := by
  have h := tailSeed_add_two 61
  rw [tailSeed_value11_61] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_64 : tailSeed 64 = (3090609646230718464, 9538023758184230912, 29435583146354679808) := by
  have h := tailSeed_add_two 62
  rw [tailSeed_value11_62] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_65 : tailSeed 65 = (7535120803247575040, 23254363853893242880, 71765994516616384512) := by
  have h := tailSeed_add_two 63
  rw [tailSeed_value11_63] at h
  norm_num [baseStep] at h
  exact h

theorem nonpower_tail_residue11 (r : Fin 66) (k : ℕ) : ¬ IsPower 11 (tail (r.val+66*k)) := by
  have hp : (2048:ℤ)^k = ((2:ℤ)^k)^11 := by simpa only [Int.reducePow] using pow_comm 11 k
  fin_cases r <;> rw [tail_blocks11,hp] <;>
    apply nonpower_scaled 11 (by decide) ((2:ℤ)^k) _ (pow_ne_zero k (by decide))
  · rw [tailSeed_value11_0]
    change ¬ IsPower 11 (value coeff11 seed11_0 k)
    exact nonpower11_0 k
  · rw [tailSeed_value11_1]
    change ¬ IsPower 11 (value coeff11 seed11_1 k)
    exact nonpower11_1 k
  · rw [tailSeed_value11_2]
    change ¬ IsPower 11 (value coeff11 seed11_2 k)
    exact nonpower11_2 k
  · rw [tailSeed_value11_3]
    change ¬ IsPower 11 (value coeff11 seed11_3 k)
    exact nonpower11_3 k
  · rw [tailSeed_value11_4]
    change ¬ IsPower 11 (value coeff11 seed11_4 k)
    exact nonpower11_4 k
  · rw [tailSeed_value11_5]
    change ¬ IsPower 11 (value coeff11 seed11_5 k)
    exact nonpower11_5 k
  · rw [tailSeed_value11_6]
    change ¬ IsPower 11 (value coeff11 seed11_6 k)
    exact nonpower11_6 k
  · rw [tailSeed_value11_7]
    change ¬ IsPower 11 (value coeff11 seed11_7 k)
    exact nonpower11_7 k
  · rw [tailSeed_value11_8]
    change ¬ IsPower 11 (value coeff11 seed11_8 k)
    exact nonpower11_8 k
  · rw [tailSeed_value11_9]
    change ¬ IsPower 11 (value coeff11 seed11_9 k)
    exact nonpower11_9 k
  · rw [tailSeed_value11_10]
    change ¬ IsPower 11 (value coeff11 seed11_10 k)
    exact nonpower11_10 k
  · rw [tailSeed_value11_11]
    change ¬ IsPower 11 (value coeff11 seed11_11 k)
    exact nonpower11_11 k
  · rw [tailSeed_value11_12]
    change ¬ IsPower 11 (value coeff11 seed11_12 k)
    exact nonpower11_12 k
  · rw [tailSeed_value11_13]
    change ¬ IsPower 11 (value coeff11 seed11_13 k)
    exact nonpower11_13 k
  · rw [tailSeed_value11_14]
    change ¬ IsPower 11 (value coeff11 seed11_14 k)
    exact nonpower11_14 k
  · rw [tailSeed_value11_15]
    change ¬ IsPower 11 (value coeff11 seed11_15 k)
    exact nonpower11_15 k
  · rw [tailSeed_value11_16]
    change ¬ IsPower 11 (value coeff11 seed11_16 k)
    exact nonpower11_16 k
  · rw [tailSeed_value11_17]
    change ¬ IsPower 11 (value coeff11 seed11_17 k)
    exact nonpower11_17 k
  · rw [tailSeed_value11_18]
    change ¬ IsPower 11 (value coeff11 seed11_18 k)
    exact nonpower11_18 k
  · rw [tailSeed_value11_19]
    change ¬ IsPower 11 (value coeff11 seed11_19 k)
    exact nonpower11_19 k
  · rw [tailSeed_value11_20]
    change ¬ IsPower 11 (value coeff11 seed11_20 k)
    exact nonpower11_20 k
  · rw [tailSeed_value11_21]
    change ¬ IsPower 11 (value coeff11 seed11_21 k)
    exact nonpower11_21 k
  · rw [tailSeed_value11_22]
    change ¬ IsPower 11 (value coeff11 seed11_22 k)
    exact nonpower11_22 k
  · rw [tailSeed_value11_23]
    change ¬ IsPower 11 (value coeff11 seed11_23 k)
    exact nonpower11_23 k
  · rw [tailSeed_value11_24]
    change ¬ IsPower 11 (value coeff11 seed11_24 k)
    exact nonpower11_24 k
  · rw [tailSeed_value11_25]
    change ¬ IsPower 11 (value coeff11 seed11_25 k)
    exact nonpower11_25 k
  · rw [tailSeed_value11_26]
    change ¬ IsPower 11 (value coeff11 seed11_26 k)
    exact nonpower11_26 k
  · rw [tailSeed_value11_27]
    change ¬ IsPower 11 (value coeff11 seed11_27 k)
    exact nonpower11_27 k
  · rw [tailSeed_value11_28]
    change ¬ IsPower 11 (value coeff11 seed11_28 k)
    exact nonpower11_28 k
  · rw [tailSeed_value11_29]
    change ¬ IsPower 11 (value coeff11 seed11_29 k)
    exact nonpower11_29 k
  · rw [tailSeed_value11_30]
    change ¬ IsPower 11 (value coeff11 seed11_30 k)
    exact nonpower11_30 k
  · rw [tailSeed_value11_31]
    change ¬ IsPower 11 (value coeff11 seed11_31 k)
    exact nonpower11_31 k
  · rw [tailSeed_value11_32]
    change ¬ IsPower 11 (value coeff11 seed11_32 k)
    exact nonpower11_32 k
  · rw [tailSeed_value11_33]
    change ¬ IsPower 11 (value coeff11 seed11_33 k)
    exact nonpower11_33 k
  · rw [tailSeed_value11_34]
    change ¬ IsPower 11 (value coeff11 seed11_34 k)
    exact nonpower11_34 k
  · rw [tailSeed_value11_35]
    change ¬ IsPower 11 (value coeff11 seed11_35 k)
    exact nonpower11_35 k
  · rw [tailSeed_value11_36]
    change ¬ IsPower 11 (value coeff11 seed11_36 k)
    exact nonpower11_36 k
  · rw [tailSeed_value11_37]
    change ¬ IsPower 11 (value coeff11 seed11_37 k)
    exact nonpower11_37 k
  · rw [tailSeed_value11_38]
    change ¬ IsPower 11 (value coeff11 seed11_38 k)
    exact nonpower11_38 k
  · rw [tailSeed_value11_39]
    change ¬ IsPower 11 (value coeff11 seed11_39 k)
    exact nonpower11_39 k
  · rw [tailSeed_value11_40]
    change ¬ IsPower 11 (value coeff11 seed11_40 k)
    exact nonpower11_40 k
  · rw [tailSeed_value11_41]
    change ¬ IsPower 11 (value coeff11 seed11_41 k)
    exact nonpower11_41 k
  · rw [tailSeed_value11_42]
    change ¬ IsPower 11 (value coeff11 seed11_42 k)
    exact nonpower11_42 k
  · rw [tailSeed_value11_43]
    change ¬ IsPower 11 (value coeff11 seed11_43 k)
    exact nonpower11_43 k
  · rw [tailSeed_value11_44]
    change ¬ IsPower 11 (value coeff11 seed11_44 k)
    exact nonpower11_44 k
  · rw [tailSeed_value11_45]
    change ¬ IsPower 11 (value coeff11 seed11_45 k)
    exact nonpower11_45 k
  · rw [tailSeed_value11_46]
    change ¬ IsPower 11 (value coeff11 seed11_46 k)
    exact nonpower11_46 k
  · rw [tailSeed_value11_47]
    change ¬ IsPower 11 (value coeff11 seed11_47 k)
    exact nonpower11_47 k
  · rw [tailSeed_value11_48]
    change ¬ IsPower 11 (value coeff11 seed11_48 k)
    exact nonpower11_48 k
  · rw [tailSeed_value11_49]
    change ¬ IsPower 11 (value coeff11 seed11_49 k)
    exact nonpower11_49 k
  · rw [tailSeed_value11_50]
    change ¬ IsPower 11 (value coeff11 seed11_50 k)
    exact nonpower11_50 k
  · rw [tailSeed_value11_51]
    change ¬ IsPower 11 (value coeff11 seed11_51 k)
    exact nonpower11_51 k
  · rw [tailSeed_value11_52]
    change ¬ IsPower 11 (value coeff11 seed11_52 k)
    exact nonpower11_52 k
  · rw [tailSeed_value11_53]
    change ¬ IsPower 11 (value coeff11 seed11_53 k)
    exact nonpower11_53 k
  · rw [tailSeed_value11_54]
    change ¬ IsPower 11 (value coeff11 seed11_54 k)
    exact nonpower11_54 k
  · rw [tailSeed_value11_55]
    change ¬ IsPower 11 (value coeff11 seed11_55 k)
    exact nonpower11_55 k
  · rw [tailSeed_value11_56]
    change ¬ IsPower 11 (value coeff11 seed11_56 k)
    exact nonpower11_56 k
  · rw [tailSeed_value11_57]
    change ¬ IsPower 11 (value coeff11 seed11_57 k)
    exact nonpower11_57 k
  · rw [tailSeed_value11_58]
    change ¬ IsPower 11 (value coeff11 seed11_58 k)
    exact nonpower11_58 k
  · rw [tailSeed_value11_59]
    change ¬ IsPower 11 (value coeff11 seed11_59 k)
    exact nonpower11_59 k
  · rw [tailSeed_value11_60]
    change ¬ IsPower 11 (value coeff11 seed11_60 k)
    exact nonpower11_60 k
  · rw [tailSeed_value11_61]
    change ¬ IsPower 11 (value coeff11 seed11_61 k)
    exact nonpower11_61 k
  · rw [tailSeed_value11_62]
    change ¬ IsPower 11 (value coeff11 seed11_62 k)
    exact nonpower11_62 k
  · rw [tailSeed_value11_63]
    change ¬ IsPower 11 (value coeff11 seed11_63 k)
    exact nonpower11_63 k
  · rw [tailSeed_value11_64]
    change ¬ IsPower 11 (value coeff11 seed11_64 k)
    exact nonpower11_64 k
  · rw [tailSeed_value11_65]
    change ¬ IsPower 11 (value coeff11 seed11_65 k)
    exact nonpower11_65 k

theorem nonpower_tail11 (n : ℕ) : ¬ IsPower 11 (tail n) := by
  have h := nonpower_tail_residue11 ⟨n%66,Nat.mod_lt n (by decide)⟩ (n/66)
  simpa only [Nat.mod_add_div] using h

theorem tail_ne_power_multiple11 (n k : ℕ) (x : ℤ) : tail n ≠ x^(11*k) := by
  intro he
  apply nonpower_tail11 n
  refine ⟨x^k,?_⟩
  rw [he,← pow_mul,Nat.mul_comm]
end A126326Powers
namespace A126326Powers

theorem power_exponent_coprime2310 (n k : ℕ) (x : ℤ)
    (h : A126326Squares.tail n = x^k) : k.Coprime 2310 := by
  have h11 : ¬11 ∣ k := by
    rintro ⟨j,rfl⟩
    exact tail_ne_power_multiple11 n j x h
  have hc11 : k.Coprime 11 :=
    ((show Nat.Prime 11 by decide).coprime_iff_not_dvd.mpr h11).symm
  change k.Coprime (210*11)
  exact Nat.coprime_mul_iff_right.mpr ⟨power_exponent_coprime n k x h,hc11⟩

end A126326Powers

#print axioms A126326Powers.power_exponent_coprime2310
