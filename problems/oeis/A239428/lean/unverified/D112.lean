import D111
namespace A239428.Frequent
open OMA.S_oeis_a239428 Finset Batch Explicit
open Triple (order)
open scoped Classical
variable {n m u v G : ℕ}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem tail_part : 488667 ≤ (group 8385361).card := by
  have h2199889 : 2199889 ≤ 2199889 ∧ 0 ≤ (good 2199889 2199889).card :=
    ⟨le_rfl,Nat.zero_le _⟩
  have h2326353 : 2199889 ≤ 2326353 ∧ 10714 ≤ (good 2199889 2326353).card :=
    grade_step (i:=2199889) (c:=146666) (d:=154589) (k:=988) (C:=data2199889) (v:=10714)
      (g:=0) (b:=2199889) (by decide) (by decide) (by decide) stage2199889.1 joint2199889 h2199889
  have h2452817 : 2199889 ≤ 2452817 ∧ 20594 ≤ (good 2199889 2452817).card :=
    grade_step (i:=2326353) (c:=154589) (d:=162481) (k:=988) (C:=data2326353) (v:=9880)
      (g:=10714) (b:=2199889) (by decide) (by decide) (by decide) stage2326353.1 joint2326353 h2326353
  have h2579281 : 2199889 ≤ 2579281 ∧ 31102 ≤ (good 2199889 2579281).card :=
    grade_step (i:=2452817) (c:=162481) (d:=170289) (k:=988) (C:=data2452817) (v:=10508)
      (g:=20594) (b:=2199889) (by decide) (by decide) (by decide) stage2452817.1 joint2452817 h2452817
  have h2705745 : 2199889 ≤ 2705745 ∧ 41653 ≤ (good 2199889 2705745).card :=
    grade_step (i:=2579281) (c:=170289) (d:=178063) (k:=988) (C:=data2579281) (v:=10551)
      (g:=31102) (b:=2199889) (by decide) (by decide) (by decide) stage2579281.1 joint2579281 h2579281
  have h2832209 : 2199889 ≤ 2832209 ∧ 52143 ≤ (good 2199889 2832209).card :=
    grade_step (i:=2705745) (c:=178063) (d:=185740) (k:=988) (C:=data2705745) (v:=10490)
      (g:=41653) (b:=2199889) (by decide) (by decide) (by decide) stage2705745.1 joint2705745 h2705745
  have h2958673 : 2199889 ≤ 2958673 ∧ 62832 ≤ (good 2199889 2958673).card :=
    grade_step (i:=2832209) (c:=185740) (d:=193554) (k:=988) (C:=data2832209) (v:=10689)
      (g:=52143) (b:=2199889) (by decide) (by decide) (by decide) stage2832209.1 joint2832209 h2832209
  have h3085137 : 2199889 ≤ 3085137 ∧ 72886 ≤ (good 2199889 3085137).card :=
    grade_step (i:=2958673) (c:=193554) (d:=201266) (k:=988) (C:=data2958673) (v:=10054)
      (g:=62832) (b:=2199889) (by decide) (by decide) (by decide) stage2958673.1 joint2958673 h2958673
  have h3211601 : 2199889 ≤ 3211601 ∧ 83353 ≤ (good 2199889 3211601).card :=
    grade_step (i:=3085137) (c:=201266) (d:=208867) (k:=988) (C:=data3085137) (v:=10467)
      (g:=72886) (b:=2199889) (by decide) (by decide) (by decide) stage3085137.1 joint3085137 h3085137
  have h3338065 : 2199889 ≤ 3338065 ∧ 93642 ≤ (good 2199889 3338065).card :=
    grade_step (i:=3211601) (c:=208867) (d:=216559) (k:=988) (C:=data3211601) (v:=10289)
      (g:=83353) (b:=2199889) (by decide) (by decide) (by decide) stage3211601.1 joint3211601 h3211601
  have h3464529 : 2199889 ≤ 3464529 ∧ 104028 ≤ (good 2199889 3464529).card :=
    grade_step (i:=3338065) (c:=216559) (d:=224269) (k:=988) (C:=data3338065) (v:=10386)
      (g:=93642) (b:=2199889) (by decide) (by decide) (by decide) stage3338065.1 joint3338065 h3338065
  have h3590993 : 2199889 ≤ 3590993 ∧ 114068 ≤ (good 2199889 3590993).card :=
    grade_step (i:=3464529) (c:=224269) (d:=232053) (k:=988) (C:=data3464529) (v:=10040)
      (g:=104028) (b:=2199889) (by decide) (by decide) (by decide) stage3464529.1 joint3464529 h3464529
  have h3717457 : 2199889 ≤ 3717457 ∧ 123896 ≤ (good 2199889 3717457).card :=
    grade_step (i:=3590993) (c:=232053) (d:=239626) (k:=988) (C:=data3590993) (v:=9828)
      (g:=114068) (b:=2199889) (by decide) (by decide) (by decide) stage3590993.1 joint3590993 h3590993
  have h3843921 : 2199889 ≤ 3843921 ∧ 134433 ≤ (good 2199889 3843921).card :=
    grade_step (i:=3717457) (c:=239626) (d:=247216) (k:=988) (C:=data3717457) (v:=10537)
      (g:=123896) (b:=2199889) (by decide) (by decide) (by decide) stage3717457.1 joint3717457 h3717457
  have h3970385 : 2199889 ≤ 3970385 ∧ 144697 ≤ (good 2199889 3970385).card :=
    grade_step (i:=3843921) (c:=247216) (d:=254831) (k:=988) (C:=data3843921) (v:=10264)
      (g:=134433) (b:=2199889) (by decide) (by decide) (by decide) stage3843921.1 joint3843921 h3843921
  have h4096849 : 2199889 ≤ 4096849 ∧ 154697 ≤ (good 2199889 4096849).card :=
    grade_step (i:=3970385) (c:=254831) (d:=262353) (k:=988) (C:=data3970385) (v:=10000)
      (g:=144697) (b:=2199889) (by decide) (by decide) (by decide) stage3970385.1 joint3970385 h3970385
  have h4223313 : 2199889 ≤ 4223313 ∧ 164989 ≤ (good 2199889 4223313).card :=
    grade_step (i:=4096849) (c:=262353) (d:=269896) (k:=988) (C:=data4096849) (v:=10292)
      (g:=154697) (b:=2199889) (by decide) (by decide) (by decide) stage4096849.1 joint4096849 h4096849
  have h4349777 : 2199889 ≤ 4349777 ∧ 174883 ≤ (good 2199889 4349777).card :=
    grade_step (i:=4223313) (c:=269896) (d:=277614) (k:=988) (C:=data4223313) (v:=9894)
      (g:=164989) (b:=2199889) (by decide) (by decide) (by decide) stage4223313.1 joint4223313 h4223313
  have h4476241 : 2199889 ≤ 4476241 ∧ 184726 ≤ (good 2199889 4476241).card :=
    grade_step (i:=4349777) (c:=277614) (d:=285142) (k:=988) (C:=data4349777) (v:=9843)
      (g:=174883) (b:=2199889) (by decide) (by decide) (by decide) stage4349777.1 joint4349777 h4349777
  have h4602705 : 2199889 ≤ 4602705 ∧ 194369 ≤ (good 2199889 4602705).card :=
    grade_step (i:=4476241) (c:=285142) (d:=292625) (k:=988) (C:=data4476241) (v:=9643)
      (g:=184726) (b:=2199889) (by decide) (by decide) (by decide) stage4476241.1 joint4476241 h4476241
  have h4729169 : 2199889 ≤ 4729169 ∧ 204253 ≤ (good 2199889 4729169).card :=
    grade_step (i:=4602705) (c:=292625) (d:=300137) (k:=988) (C:=data4602705) (v:=9884)
      (g:=194369) (b:=2199889) (by decide) (by decide) (by decide) stage4602705.1 joint4602705 h4602705
  have h4855633 : 2199889 ≤ 4855633 ∧ 215061 ≤ (good 2199889 4855633).card :=
    grade_step (i:=4729169) (c:=300137) (d:=307691) (k:=988) (C:=data4729169) (v:=10808)
      (g:=204253) (b:=2199889) (by decide) (by decide) (by decide) stage4729169.1 joint4729169 h4729169
  have h4982097 : 2199889 ≤ 4982097 ∧ 224836 ≤ (good 2199889 4982097).card :=
    grade_step (i:=4855633) (c:=307691) (d:=315057) (k:=988) (C:=data4855633) (v:=9775)
      (g:=215061) (b:=2199889) (by decide) (by decide) (by decide) stage4855633.1 joint4855633 h4855633
  have h5108561 : 2199889 ≤ 5108561 ∧ 235351 ≤ (good 2199889 5108561).card :=
    grade_step (i:=4982097) (c:=315057) (d:=322505) (k:=988) (C:=data4982097) (v:=10515)
      (g:=224836) (b:=2199889) (by decide) (by decide) (by decide) stage4982097.1 joint4982097 h4982097
  have h5235025 : 2199889 ≤ 5235025 ∧ 245106 ≤ (good 2199889 5235025).card :=
    grade_step (i:=5108561) (c:=322505) (d:=330062) (k:=988) (C:=data5108561) (v:=9755)
      (g:=235351) (b:=2199889) (by decide) (by decide) (by decide) stage5108561.1 joint5108561 h5108561
  have h5361489 : 2199889 ≤ 5361489 ∧ 255090 ≤ (good 2199889 5361489).card :=
    grade_step (i:=5235025) (c:=330062) (d:=337580) (k:=988) (C:=data5235025) (v:=9984)
      (g:=245106) (b:=2199889) (by decide) (by decide) (by decide) stage5235025.1 joint5235025 h5235025
  have h5487953 : 2199889 ≤ 5487953 ∧ 264969 ≤ (good 2199889 5487953).card :=
    grade_step (i:=5361489) (c:=337580) (d:=345017) (k:=988) (C:=data5361489) (v:=9879)
      (g:=255090) (b:=2199889) (by decide) (by decide) (by decide) stage5361489.1 joint5361489 h5361489
  have h5614417 : 2199889 ≤ 5614417 ∧ 274944 ≤ (good 2199889 5614417).card :=
    grade_step (i:=5487953) (c:=345017) (d:=352512) (k:=988) (C:=data5487953) (v:=9975)
      (g:=264969) (b:=2199889) (by decide) (by decide) (by decide) stage5487953.1 joint5487953 h5487953
  have h5740881 : 2199889 ≤ 5740881 ∧ 284328 ≤ (good 2199889 5740881).card :=
    grade_step (i:=5614417) (c:=352512) (d:=359952) (k:=988) (C:=data5614417) (v:=9384)
      (g:=274944) (b:=2199889) (by decide) (by decide) (by decide) stage5614417.1 joint5614417 h5614417
  have h5867345 : 2199889 ≤ 5867345 ∧ 293712 ≤ (good 2199889 5867345).card :=
    grade_step (i:=5740881) (c:=359952) (d:=367459) (k:=988) (C:=data5740881) (v:=9384)
      (g:=284328) (b:=2199889) (by decide) (by decide) (by decide) stage5740881.1 joint5740881 h5740881
  have h5993809 : 2199889 ≤ 5993809 ∧ 303684 ≤ (good 2199889 5993809).card :=
    grade_step (i:=5867345) (c:=367459) (d:=374845) (k:=988) (C:=data5867345) (v:=9972)
      (g:=293712) (b:=2199889) (by decide) (by decide) (by decide) stage5867345.1 joint5867345 h5867345
  have h6120273 : 2199889 ≤ 6120273 ∧ 313046 ≤ (good 2199889 6120273).card :=
    grade_step (i:=5993809) (c:=374845) (d:=382230) (k:=988) (C:=data5993809) (v:=9362)
      (g:=303684) (b:=2199889) (by decide) (by decide) (by decide) stage5993809.1 joint5993809 h5993809
  have h6246737 : 2199889 ≤ 6246737 ∧ 323114 ≤ (good 2199889 6246737).card :=
    grade_step (i:=6120273) (c:=382230) (d:=389724) (k:=988) (C:=data6120273) (v:=10068)
      (g:=313046) (b:=2199889) (by decide) (by decide) (by decide) stage6120273.1 joint6120273 h6120273
  have h6373201 : 2199889 ≤ 6373201 ∧ 333256 ≤ (good 2199889 6373201).card :=
    grade_step (i:=6246737) (c:=389724) (d:=397098) (k:=988) (C:=data6246737) (v:=10142)
      (g:=323114) (b:=2199889) (by decide) (by decide) (by decide) stage6246737.1 joint6246737 h6246737
  have h6499665 : 2199889 ≤ 6499665 ∧ 342790 ≤ (good 2199889 6499665).card :=
    grade_step (i:=6373201) (c:=397098) (d:=404469) (k:=988) (C:=data6373201) (v:=9534)
      (g:=333256) (b:=2199889) (by decide) (by decide) (by decide) stage6373201.1 joint6373201 h6373201
  have h6626129 : 2199889 ≤ 6626129 ∧ 353018 ≤ (good 2199889 6626129).card :=
    grade_step (i:=6499665) (c:=404469) (d:=411743) (k:=988) (C:=data6499665) (v:=10228)
      (g:=342790) (b:=2199889) (by decide) (by decide) (by decide) stage6499665.1 joint6499665 h6499665
  have h6752593 : 2199889 ≤ 6752593 ∧ 362463 ≤ (good 2199889 6752593).card :=
    grade_step (i:=6626129) (c:=411743) (d:=419066) (k:=988) (C:=data6626129) (v:=9445)
      (g:=353018) (b:=2199889) (by decide) (by decide) (by decide) stage6626129.1 joint6626129 h6626129
  have h6879057 : 2199889 ≤ 6879057 ∧ 372030 ≤ (good 2199889 6879057).card :=
    grade_step (i:=6752593) (c:=419066) (d:=426432) (k:=988) (C:=data6752593) (v:=9567)
      (g:=362463) (b:=2199889) (by decide) (by decide) (by decide) stage6752593.1 joint6752593 h6752593
  have h7005521 : 2199889 ≤ 7005521 ∧ 382617 ≤ (good 2199889 7005521).card :=
    grade_step (i:=6879057) (c:=426432) (d:=433757) (k:=988) (C:=data6879057) (v:=10587)
      (g:=372030) (b:=2199889) (by decide) (by decide) (by decide) stage6879057.1 joint6879057 h6879057
  have h7131985 : 2199889 ≤ 7131985 ∧ 392338 ≤ (good 2199889 7131985).card :=
    grade_step (i:=7005521) (c:=433757) (d:=441067) (k:=988) (C:=data7005521) (v:=9721)
      (g:=382617) (b:=2199889) (by decide) (by decide) (by decide) stage7005521.1 joint7005521 h7005521
  have h7258449 : 2199889 ≤ 7258449 ∧ 401744 ≤ (good 2199889 7258449).card :=
    grade_step (i:=7131985) (c:=441067) (d:=448458) (k:=988) (C:=data7131985) (v:=9406)
      (g:=392338) (b:=2199889) (by decide) (by decide) (by decide) stage7131985.1 joint7131985 h7131985
  have h7384913 : 2199889 ≤ 7384913 ∧ 411854 ≤ (good 2199889 7384913).card :=
    grade_step (i:=7258449) (c:=448458) (d:=455780) (k:=988) (C:=data7258449) (v:=10110)
      (g:=401744) (b:=2199889) (by decide) (by decide) (by decide) stage7258449.1 joint7258449 h7258449
  have h7511377 : 2199889 ≤ 7511377 ∧ 422508 ≤ (good 2199889 7511377).card :=
    grade_step (i:=7384913) (c:=455780) (d:=463119) (k:=988) (C:=data7384913) (v:=10654)
      (g:=411854) (b:=2199889) (by decide) (by decide) (by decide) stage7384913.1 joint7384913 h7384913
  have h7637841 : 2199889 ≤ 7637841 ∧ 432479 ≤ (good 2199889 7637841).card :=
    grade_step (i:=7511377) (c:=463119) (d:=470413) (k:=988) (C:=data7511377) (v:=9971)
      (g:=422508) (b:=2199889) (by decide) (by decide) (by decide) stage7511377.1 joint7511377 h7511377
  have h7764305 : 2199889 ≤ 7764305 ∧ 442175 ≤ (good 2199889 7764305).card :=
    grade_step (i:=7637841) (c:=470413) (d:=477699) (k:=988) (C:=data7637841) (v:=9696)
      (g:=432479) (b:=2199889) (by decide) (by decide) (by decide) stage7637841.1 joint7637841 h7637841
  have h7890769 : 2199889 ≤ 7890769 ∧ 452417 ≤ (good 2199889 7890769).card :=
    grade_step (i:=7764305) (c:=477699) (d:=484990) (k:=988) (C:=data7764305) (v:=10242)
      (g:=442175) (b:=2199889) (by decide) (by decide) (by decide) stage7764305.1 joint7764305 h7764305
  have h8017233 : 2199889 ≤ 8017233 ∧ 462069 ≤ (good 2199889 8017233).card :=
    grade_step (i:=7890769) (c:=484990) (d:=492348) (k:=988) (C:=data7890769) (v:=9652)
      (g:=452417) (b:=2199889) (by decide) (by decide) (by decide) stage7890769.1 joint7890769 h7890769
  have h8143697 : 2199889 ≤ 8143697 ∧ 471350 ≤ (good 2199889 8143697).card :=
    grade_step (i:=8017233) (c:=492348) (d:=499654) (k:=988) (C:=data8017233) (v:=9281)
      (g:=462069) (b:=2199889) (by decide) (by decide) (by decide) stage8017233.1 joint8017233 h8017233
  have h8258897 : 2199889 ≤ 8258897 ∧ 479248 ≤ (good 2199889 8258897).card :=
    grade_step (i:=8143697) (c:=499654) (d:=506210) (k:=900) (C:=data8143697) (v:=7898)
      (g:=471350) (b:=2199889) (by decide) (by decide) (by decide) stage8143697.1 joint8143697 h8143697
  have h8385361 : 2199889 ≤ 8385361 ∧ 488667 ≤ (good 2199889 8385361).card :=
    grade_step (i:=8258897) (c:=506210) (d:=513516) (k:=988) (C:=data8258897) (v:=9419)
      (g:=479248) (b:=2199889) (by decide) (by decide) (by decide) stage8258897.1 joint8258897 h8258897
  apply h8385361.2.trans
  exact card_le_card (filter_subset_filter _ (Ioc_subset_Ioc_left (by decide)))

end A239428.Frequent
