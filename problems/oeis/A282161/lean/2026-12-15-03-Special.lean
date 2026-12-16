import SeedRotate
namespace A282161.Rotate
open OMA.S_oeis_a282161

lemma explicit_two {n x y z w x' y' z' w' : ℕ}
    (h : P n x y z w) (h' : P n x' y' z' w') (hne : x ≠ x') : 1 < a n :=
  (Set.one_lt_ncard (finite_reps n)).mpr
    ⟨(x,y,z,w),h,(x',y',z',w'),h',fun e => hne (congrArg Prod.fst e)⟩

lemma seed23_109 : 1 < a (109^4*23) := by
  apply explicit_two (x:=11881) (y:=35643) (z:=23762) (w:=35643)
    (x':=1) (y':=41411) (z':=20709) (w':=33210)
  · exact ⟨by decide,⟨109,by decide⟩,⟨154453,by decide⟩,by decide⟩
  · exact ⟨by decide,⟨1,by decide⟩,⟨37,by decide⟩,by decide⟩
  · decide

lemma seed28_67 : 1 < a (67^4*28) := by
  apply explicit_two (x:=4489) (y:=4489) (z:=4489) (w:=22445)
    (x':=1) (y':=19855) (z':=9931) (w':=8449)
  · exact ⟨by decide,⟨67,by decide⟩,⟨58357,by decide⟩,by decide⟩
  · exact ⟨by decide,⟨1,by decide⟩,⟨37,by decide⟩,by decide⟩
  · decide

lemma seed79_389 : 1 < a (389^4*79) := by
  apply explicit_two (x:=151321) (y:=756605) (z:=302642) (w:=1059247)
    (x':=1) (y':=1190627) (z':=595310) (w':=192247)
  · exact ⟨by decide,⟨389,by decide⟩,⟨1967173,by decide⟩,by decide⟩
  · exact ⟨by decide,⟨1,by decide⟩,⟨37,by decide⟩,by decide⟩
  · decide

lemma seed119_541 : 1 < a (541^4*119) := by
  apply explicit_two (x:=292681) (y:=2634129) (z:=292681) (w:=1756086)
    (x':=1) (y':=2669979) (z':=1334989) (w':=1132614)
  · exact ⟨by decide,⟨541,by decide⟩,⟨10829197,by decide⟩,by decide⟩
  · exact ⟨by decide,⟨1,by decide⟩,⟨13,by decide⟩,by decide⟩
  · decide

lemma seed191_67 : 1 < a (67^4*191) := by
  apply explicit_two (x:=40401) (y:=22445) (z:=31423) (w:=26934)
    (x':=1) (y':=54211) (z':=27105) (w':=13242)
  · exact ⟨by decide,⟨201,by decide⟩,⟨525213,by decide⟩,by decide⟩
  · exact ⟨by decide,⟨1,by decide⟩,⟨13,by decide⟩,by decide⟩
  · decide

lemma seed223_1109 : 1 < a (1109^4*223) := by
  apply explicit_two (x:=1229881) (y:=15988453) (z:=8609167) (w:=2459762)
    (x':=9) (y':=12177945) (z':=6088941) (w':=12326146)
  · exact ⟨by decide,⟨1109,by decide⟩,⟨15988453,by decide⟩,by decide⟩
  · exact ⟨by decide,⟨3,by decide⟩,⟨333,by decide⟩,by decide⟩
  · decide

lemma seed263_829 : 1 < a (829^4*263) := by
  apply explicit_two (x:=6185169) (y:=8934133) (z:=1374482) (w:=2061723)
    (x':=25) (y':=9954222) (z':=4976887) (w':=599175)
  · exact ⟨by decide,⟨2487,by decide⟩,⟨80407197,by decide⟩,by decide⟩
  · exact ⟨by decide,⟨5,by decide⟩,⟨2260,by decide⟩,by decide⟩
  · decide

lemma seed463_2309 : 1 < a (2309^4*463) := by
  apply explicit_two (x:=5331481) (y:=101298139) (z:=53314810) (w:=5331481)
    (x':=1) (y':=102588175) (z':=51294091) (w':=2283394)
  · exact ⟨by decide,⟨2309,by decide⟩,⟨69309253,by decide⟩,by decide⟩
  · exact ⟨by decide,⟨1,by decide⟩,⟨37,by decide⟩,by decide⟩
  · decide

lemma seed703_29 : 1 < a (29^4*703) := by
  apply explicit_two (x:=841) (y:=10933) (z:=5887) (w:=18502)
    (x':=9) (y':=18813) (z':=9698) (w':=7017)
  · exact ⟨by decide,⟨29,by decide⟩,⟨10933,by decide⟩,by decide⟩
  · exact ⟨by decide,⟨3,by decide⟩,⟨2917,by decide⟩,by decide⟩
  · decide

lemma seed860_487 : 1 < a (487^4*860) := by
  apply explicit_two (x:=948676) (y:=4269042) (z:=4269042) (w:=3320366)
    (x':=1) (y':=2695187) (z':=1347597) (w':=6268509)
  · exact ⟨by decide,⟨974,by decide⟩,⟨24191238,by decide⟩,by decide⟩
  · exact ⟨by decide,⟨1,by decide⟩,⟨37,by decide⟩,by decide⟩
  · decide

lemma seed1052_607 : 1 < a (607^4*1052) := by
  apply explicit_two (x:=1473796) (y:=11053470) (z:=2210694) (w:=3684490)
    (x':=9) (y':=10115643) (z':=5057749) (w':=3860939)
  · exact ⟨by decide,⟨1214,by decide⟩,⟨37581798,by decide⟩,by decide⟩
  · exact ⟨by decide,⟨3,by decide⟩,⟨733,by decide⟩,by decide⟩
  · decide

lemma seed703_11 : 1 < a (11^4*703) := by
  apply explicit_two (x:=121) (y:=1573) (z:=847) (w:=2662)
    (x':=1) (y':=2653) (z':=1327) (w':=1222)
  · exact ⟨by decide,⟨11,by decide⟩,⟨1573,by decide⟩,by decide⟩
  · exact ⟨by decide,⟨1,by decide⟩,⟨13,by decide⟩,by decide⟩
  · decide

theorem split_seed {m p : ℕ} (hm : m ∈ seeds) (hh : Hard m)
    (hp : p.Prime) (ho : Odd p) (hi : ¬Inert p) (hl : 8388608 ≤ p^4*m)
    (h : Hard (p^4*m)) : 1 < a (p^4*m) := by
  have h5 : p ≠ 5 := by
    rintro rfl
    have : m ≤ 1052 := by simp [seeds] at hm;omega
    omega
  simp only [seeds, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact False.elim ((by decide : ¬(1%8=7 ∨ 1%32=28)) hh)
  · by_cases hd : p ∣ 109
    · have hc : p=109 := by
        simp only [Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 109)] at hd
        omega
      subst p
      exact seed23_109
    exact wide_seed (t:=1) (D:=1) (u:=8) (w:=3) hp ho h5 hi h
      (by decide) ⟨8,18,by decide⟩ (by decide) (by decide) (by decide) (by decide) hd
  · by_cases hd : p ∣ 134
    · have hc : p=67 := by
        simp only [show 134=2*67 by decide,
          hp.dvd_mul,
          Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
          Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 67)] at hd
        rw [Nat.odd_iff] at ho
        omega
      subst p
      exact seed28_67
    exact wide_seed (t:=1) (D:=1) (u:=3) (w:=5) hp ho h5 hi h
      (by decide) ⟨8,18,by decide⟩ (by decide) (by decide) (by decide) (by decide) hd
  · by_cases hd : p ∣ 389
    · have hc : p=389 := by
        simp only [Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 389)] at hd
        omega
      subst p
      exact seed79_389
    exact wide_seed (t:=1) (D:=1) (u:=12) (w:=7) hp ho h5 hi h
      (by decide) ⟨8,18,by decide⟩ (by decide) (by decide) (by decide) (by decide) hd
  · by_cases hd : p ∣ 541
    · have hc : p=541 := by
        simp only [Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 541)] at hd
        omega
      subst p
      exact seed119_541
    exact wide_seed (t:=1) (D:=7) (u:=19) (w:=6) hp ho h5 hi h
      (by decide) ⟨2,72,by decide⟩ (by decide) (by decide) (by decide) (by decide) hd
  · by_cases hd : p ∣ 469
    · have hc : p=67 := by
        simp only [show 469=7*67 by decide,
          hp.dvd_mul,
          Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
          Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 67)] at hd
        rcases hd with rfl|h₀
        · norm_num at hl
        exact h₀
      subst p
      exact seed191_67
    exact special191 hp ho h5 hi h hd
  · by_cases hd : p ∣ 1109
    · have hc : p=1109 := by
        simp only [Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1109)] at hd
        omega
      subst p
      exact seed223_1109
    exact wide_seed (t:=1) (D:=1) (u:=33) (w:=2) hp ho h5 hi h
      (by decide) ⟨8,18,by decide⟩ (by decide) (by decide) (by decide) (by decide) hd
  · by_cases hd : p ∣ 829
    · have hc : p=829 := by
        simp only [Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 829)] at hd
        omega
      subst p
      exact seed263_829
    exact wide_seed (t:=3) (D:=9) (u:=28) (w:=3) hp ho h5 hi h
      (by decide) ⟨72,162,by decide⟩ (by decide) (by decide) (by decide) (by decide) hd
  · by_cases hd : p ∣ 2309
    · have hc : p=2309 := by
        simp only [Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2309)] at hd
        omega
      subst p
      exact seed463_2309
    exact wide_seed (t:=1) (D:=1) (u:=48) (w:=1) hp ho h5 hi h
      (by decide) ⟨8,18,by decide⟩ (by decide) (by decide) (by decide) (by decide) hd
  · by_cases hd : p ∣ 3509
    · have hc : p=29 ∨ p=11 := by
        simp only [show 3509=11*11*29 by decide,
          hp.dvd_mul,
          Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
          Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 29)] at hd
        omega
      rcases hc with rfl|rfl
      · exact seed703_29
      · exact seed703_11
    exact wide_seed (t:=1) (D:=1) (u:=33) (w:=22) hp ho h5 hi h
      (by decide) ⟨8,18,by decide⟩ (by decide) (by decide) (by decide) (by decide) hd
  · by_cases hd : p ∣ 3896
    · have hc : p=487 := by
        simp only [show 3896=2*2*2*487 by decide,
          hp.dvd_mul,
          Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
          Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 487)] at hd
        rw [Nat.odd_iff] at ho
        omega
      subst p
      exact seed860_487
    exact wide_seed (t:=2) (D:=18) (u:=54) (w:=14) hp ho h5 hi h
      (by decide) ⟨12,192,by decide⟩ (by decide) (by decide) (by decide) (by decide) hd
  · by_cases hd : p ∣ 4856
    · have hc : p=607 := by
        simp only [show 4856=2*2*2*607 by decide,
          hp.dvd_mul,
          Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
          Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 607)] at hd
        rw [Nat.odd_iff] at ho
        omega
      subst p
      exact seed1052_607
    exact wide_seed (t:=2) (D:=18) (u:=66) (w:=10) hp ho h5 hi h
      (by decide) ⟨12,192,by decide⟩ (by decide) (by decide) (by decide) (by decide) hd
end A282161.Rotate
