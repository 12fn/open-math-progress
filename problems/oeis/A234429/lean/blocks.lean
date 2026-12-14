import OMAStatements.S_oeis_a234429

open OMA.S_oeis_a234429

namespace A234429

lemma decimal_split (n : ℕ) : digitSum n = n % 10 + digitSum (n / 10) := by
  rcases Nat.eq_zero_or_pos n with rfl | hp
  · decide
  · simp [digitSum, Nat.digits_def' (by decide : 1 < 10) hp]

lemma decimal_join (a b k : ℕ) (hb : b < 10^k) :
    digitSum (a*10^k+b) = digitSum a + digitSum b := by
  induction k generalizing b with
  | zero =>
    have : b = 0 := by simpa using hb
    subst b
    simp [digitSum]
  | succ k ih =>
    rw [pow_succ, ← Nat.mul_assoc] at *
    have h : b / 10 < 10^k := by omega
    rw [decimal_split (a * 10^k * 10 + b), decimal_split b]
    simp only [Nat.mul_add_mod_self_right]
    rw [show (a * 10^k * 10 + b) / 10 = a * 10^k + b/10 by omega]
    rw [ih _ h]
    omega

lemma decimal_complement (k n t : ℕ) (h : n+t+1=10^k) :
    digitSum n + digitSum t = 9*k := by
  induction k generalizing n t with
  | zero =>
    have hn : n = 0 := by omega
    have ht : t = 0 := by omega
    subst n t
    decide
  | succ k ih =>
    rw [pow_succ] at h
    have hi := ih (n/10) (t/10) (by omega)
    rw [decimal_split n, decimal_split t]
    omega

lemma square_blocks (u v k : ℕ) (hu : 0<u) (hv : 0<v)
    (hcross : 2*u*v ≤ 10^k) (hlow : v^2 < 10^k) :
    (u*10^k-v)^2 =
      ((u^2-1)*10^k+(10^k-2*u*v))*10^k+v^2 := by
  have hu2 : 1 ≤ u^2 := Nat.one_le_pow 2 u hu
  have hvu : v ≤ u*10^k := by
    have h1 : v ≤ 10^k := by nlinarith [Nat.one_le_pow 2 v hv]
    exact h1.trans (Nat.le_mul_of_pos_left _ hu)
  zify [hvu, hu2, hcross]
  ring

lemma square_block_sum (u v k : ℕ) (hu : 0<u) (hv : 0<v)
    (hcross : 2*u*v ≤ 10^k) (hlow : v^2 < 10^k) :
    digitSum ((u*10^k-v)^2) + digitSum (2*u*v-1) =
      9*k + digitSum (u^2-1) + digitSum (v^2) := by
  rw [square_blocks u v k hu hv hcross hlow, decimal_join _ _ _ hlow]
  have hpos : 0 < 2*u*v := by positivity
  have hcomp := decimal_complement k (10^k-2*u*v) (2*u*v-1) (by omega)
  rw [decimal_join _ _ _ (by omega)]
  omega

lemma separated_square (z j : ℕ) (h1 : 2*z < 10^j) (h2 : z^2 < 10^j) :
    digitSum ((10^j+z)^2) = 1 + digitSum (2*z) + digitSum (z^2) := by
  have e : (10^j+z)^2 = (1*10^j+2*z)*10^j+z^2 := by ring
  rw [e, decimal_join _ _ _ h2, decimal_join _ _ _ h1]
  rfl

lemma two_blocks (u k : ℕ) (hu : 0 < u) (hk : 2 ≤ 10^k) :
    digitSum (2*(u*10^k-1)) + 1 = digitSum (2*u-1) + 9*k := by
  have hpos : 0 < u*10^k := by positivity
  have hpow : 0 < 10^k := by positivity
  have e : 2*(u*10^k-1) = (2*u-1)*10^k+(10^k-2) := by
    zify [show 1 ≤ u*10^k by omega, show 1 ≤ 2*u by omega, hk]
    ring
  have c := decimal_complement k (10^k-2) 1 (by omega)
  rw [e, decimal_join _ _ _ (by omega)]
  have h1 : digitSum 1 = 1 := by decide
  omega

lemma shifted_square (u k j : ℕ) (hu : 0 < u) (hk : 2*u ≤ 10^k)
    (h1 : 2*(u*10^k-1) < 10^j) (h2 : (u*10^k-1)^2 < 10^j) :
    digitSum ((10^j + (u*10^k-1))^2) = 18*k + digitSum (u^2-1)+1 := by
  rw [separated_square _ _ h1 h2]
  have hsep := square_block_sum u 1 k hu (by decide) (by simpa using hk) (by simp; omega)
  have htwo := two_blocks u k hu (by omega)
  simp only [mul_one, one_pow] at hsep
  have hunit : digitSum 1 = 1 := by decide
  omega

lemma prime_avoidance (u k j Q : ℕ) (hu : 0 < u) (hk : 0 < k) (hj : 0 < j)
    (hQ : 0 < Q) (hdiv : Q.factorial ∣ j)
    (hsmooth : ∀ r : ℕ, r.Prime → r ∣ u → r ∣ 10) :
    (10^j + (u*10^k-1)).Coprime Q := by
  by_contra h
  obtain ⟨r, hr, hroot, hrQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hpos : 0 < u*10^k := by positivity
  have heq : (10^j + (u*10^k-1))+1 = 10^j + u*10^k := by omega
  by_cases ht : r ∣ 10
  · have h1 : r ∣ 10^j := ht.trans (dvd_pow_self _ (by omega : j ≠ 0))
    have h2 : r ∣ u*10^k :=
      (ht.trans (dvd_pow_self _ (by omega : k ≠ 0))).trans (dvd_mul_left _ _)
    have hc := dvd_add h1 h2
    rw [← heq] at hc
    exact hr.not_dvd_one ((Nat.dvd_add_iff_right hroot).2 hc)
  · have hrp := hr.two_le
    have hrle := Nat.le_of_dvd hQ hrQ
    have hf := Nat.dvd_factorial (m := r-1) (n := Q) (by omega) (by omega)
    obtain ⟨d, hd⟩ := hf.trans hdiv
    have hm : 10^j ≡ 1 [MOD r] := by
      rw [hd, pow_mul]
      simpa using (Nat.ModEq.pow_card_sub_one_eq_one hr
        (hr.coprime_iff_not_dvd.mpr ht).symm).pow d
    have hroot' : 10^j + (u*10^k-1) ≡ u*10^k [MOD r] := by
      have he : 1+(u*10^k-1) = u*10^k := by omega
      simpa only [he] using hm.add_right (u*10^k-1)
    have hprod : r ∣ u*10^k := (hroot'.dvd_iff (dvd_refl _)).mp hroot
    rcases hr.dvd_mul.mp hprod with h | h
    · exact ht (hsmooth r hr h)
    · exact ht (hr.dvd_of_dvd_pow h)

lemma rough_shift (u k Q B : ℕ) (hu : 0 < u) (hk : 0 < k) (hQ : 0 < Q)
    (hs : u ∣ 10^7) (hcross : 2*u ≤ 10^k) :
    ∃ x : ℕ, B < x ∧ x.Coprime Q ∧ digitSum (x^2) = 18*k + digitSum (u^2-1)+1 := by
  let z := u*10^k-1
  let L := 2*z + z^2 + B + 1
  let j := L*Q.factorial
  have hL : L ≤ j := Nat.le_mul_of_pos_right _ (Nat.factorial_pos Q)
  have hlarge : j < 10^j := Nat.lt_pow_self (by decide)
  have hj : 0 < j := by dsimp [L] at hL; omega
  refine ⟨10^j + z, ?_, prime_avoidance u k j Q hu hk hj hQ (dvd_mul_left _ _)
    (fun r hr hru => hr.dvd_of_dvd_pow (hru.trans hs)), ?_⟩
  · dsimp [L] at hL
    omega
  · apply shifted_square u k j hu hcross
    all_goals dsimp [L, z] at hL; omega

lemma admissible_offsets {s : ℕ} (h : s%3=1) :
    ∃ u c : ℕ, 0<u ∧ u ≤ 78125 ∧ u ∣ 10^7 ∧ digitSum (u^2-1)+1=c ∧
      c ≤ 34 ∧ s%18=c%18 := by
  have hres : s%18=1 ∨ s%18=4 ∨ s%18=7 ∨ s%18=10 ∨ s%18=13 ∨ s%18=16 := by omega
  rcases hres with h | h | h | h | h | h
  · exact ⟨1,1,by decide,by decide,by decide,by decide,by decide,h⟩
  · exact ⟨2,4,by decide,by decide,by decide,by decide,by decide,h⟩
  · exact ⟨4,7,by decide,by decide,by decide,by decide,by decide,h⟩
  · exact ⟨8,10,by decide,by decide,by decide,by decide,by decide,h⟩
  · exact ⟨16,13,by decide,by decide,by decide,by decide,by decide,h⟩
  · exact ⟨78125,34,by decide,by decide,by decide,by decide,by decide,h⟩

theorem large_rough_square (s Q B : ℕ) (hs : 142 ≤ s) (hm : s%3=1) (hQ : 0<Q) :
    ∃ x : ℕ, B<x ∧ x.Coprime Q ∧ digitSum (x^2)=s := by
  obtain ⟨u,c,hu,hbound,hdiv,hval,hc,hres⟩ := admissible_offsets hm
  let k := (s-c)/18
  have h6 : 6 ≤ k := by dsimp [k]; omega
  have hbig : 10^6 ≤ (10:ℕ)^k := Nat.pow_le_pow_right (by decide) h6
  obtain ⟨x,hB',hQ',hx⟩ := rough_shift u k Q B hu (by omega) hQ hdiv (by omega)
  refine ⟨x,hB',hQ',?_⟩
  dsimp [k] at hx
  omega

lemma separated_square_of (A z j : ℕ) (h1 : 2*A*z < 10^j) (h2 : z^2 < 10^j) :
    digitSum ((A*10^j+z)^2) = digitSum (A^2) + digitSum (2*A*z) + digitSum (z^2) := by
  rw [show (A*10^j+z)^2 = ((A^2)*10^j+2*A*z)*10^j+z^2 by ring,
      decimal_join _ _ _ h2, decimal_join _ _ _ h1]

lemma shifted_square_general (A u k j : ℕ) (hA : 0<A) (hu : 0<u)
    (h1 : 2*A*u ≤ 10^k) (h2 : 2*A^2 ≤ 10^k)
    (h3 : 2*A*(u*10^k-A) < 10^j) (h4 : (u*10^k-A)^2 < 10^j) :
    digitSum ((A*10^j + (u*10^k-A))^2) + digitSum (2*A^2-1) =
      18*k + digitSum (u^2-1) + 2*digitSum (A^2) := by
  rw [separated_square_of _ _ _ h3 h4]
  have hA2 : 0<A^2 := by positivity
  have hAu : 0<2*A*u := by positivity
  have haB : A ≤ 10^k := by nlinarith [Nat.le_mul_of_pos_right A hA]
  have hau : A ≤ u*10^k := haB.trans (Nat.le_mul_of_pos_left _ hu)
  have hcross := square_block_sum u A k hu hA (by nlinarith) (by omega)
  have hcomp := decimal_complement k (10^k-2*A^2) (2*A^2-1) (by omega)
  have hl : 2*A*(u*10^k-A) = (2*A*u-1)*10^k+(10^k-2*A^2) := by
    zify [hau, show 1 ≤ 2*A*u by omega, h2]
    ring
  rw [hl, decimal_join _ _ _ (by omega)]
  rw [show 2*u*A=2*A*u by ring] at hcross
  omega

lemma separated_coprime (A z j Q : ℕ) (hj : 0<j) (hQ : 0<Q)
    (hjQ : Q.factorial ∣ j) (hz : z.Coprime 10)
    (hsm : ∀ r : ℕ, r.Prime → r ∣ A+z → r ∣ 10) :
    (A*10^j+z).Coprime Q := by
  by_contra h
  obtain ⟨r,hr,hx,hrQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  by_cases ht : r ∣ 10
  · have hpow : r ∣ A*10^j := (ht.trans (dvd_pow_self _ (by omega : j≠0))).trans
      (dvd_mul_left _ _)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨r,hr,(Nat.dvd_add_iff_right hpow).2 hx,ht⟩) hz
  · have h2 := hr.two_le
    have hle := Nat.le_of_dvd hQ hrQ
    have hfac := Nat.dvd_factorial (m := r-1) (n := Q) (by omega) (by omega)
    obtain ⟨d,hd⟩ := hfac.trans hjQ
    have hm : 10^j ≡ 1 [MOD r] := by
      rw [hd,pow_mul]
      simpa using (Nat.ModEq.pow_card_sub_one_eq_one hr
        (hr.coprime_iff_not_dvd.mpr ht).symm).pow d
    have he : A*10^j+z ≡ A+z [MOD r] := by simpa using (hm.mul_left A).add_right z
    exact ht (hsm r hr ((he.dvd_iff (dvd_refl _)).mp hx))

lemma rough_separated (A z Q B : ℕ) (hA : 0<A) (hQ : 0<Q) (hz : z.Coprime 10)
    (hsm : ∀ r : ℕ, r.Prime → r ∣ A+z → r ∣ 10) :
    ∃ x : ℕ, B<x ∧ x.Coprime Q ∧
      digitSum (x^2) = digitSum (A^2)+digitSum (2*A*z)+digitSum (z^2) := by
  let L := 2*A*z + z^2 + B + 1
  let j := L*Q.factorial
  have hL : L ≤ j := Nat.le_mul_of_pos_right _ (Nat.factorial_pos Q)
  have hlarge : j < 10^j := Nat.lt_pow_self (by decide)
  have hj : 0<j := by dsimp [L] at hL; omega
  have hmul : 10^j ≤ A*10^j := Nat.le_mul_of_pos_left _ hA
  refine ⟨A*10^j+z, ?_, separated_coprime _ _ _ _ hj hQ (dvd_mul_left _ _) hz hsm,
      separated_square_of _ _ _ ?_ ?_⟩ <;> dsimp [L] at hL <;> omega

lemma rough_general (A u k Q B : ℕ) (hA : 0<A) (hu : 0<u) (hk : 0<k) (hQ : 0<Q)
    (hAc : A.Coprime 10) (hus : u ∣ 10^7)
    (h1 : 2*A*u ≤ 10^k) (h2 : 2*A^2 ≤ 10^k) :
    ∃ x : ℕ, B<x ∧ x.Coprime Q ∧
      digitSum (x^2)+digitSum (2*A^2-1) = 18*k+digitSum (u^2-1)+2*digitSum (A^2) := by
  let z := u*10^k-A
  have haB : A ≤ 10^k := by nlinarith [Nat.le_mul_of_pos_right A hA]
  have hau : A ≤ u*10^k := haB.trans (Nat.le_mul_of_pos_left _ hu)
  have haz : A+z = u*10^k := by dsimp [z]; omega
  have h10 : 10 ∣ u*10^k := (dvd_pow_self _ (by omega : k≠0)).trans (dvd_mul_left _ _)
  have hz : z.Coprime 10 := by
    by_contra hbad
    obtain ⟨r,hr,hrz,hrt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
    have hsum : r ∣ z+A := by rw [add_comm,haz]; exact hrt.trans h10
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨r,hr,(Nat.dvd_add_iff_right hrz).2 hsum,hrt⟩) hAc
  have hsm : ∀ r : ℕ, r.Prime → r ∣ A+z → r ∣ 10 := by
    intro r hr h
    rw [haz] at h
    rcases hr.dvd_mul.mp h with h | h
    · exact hr.dvd_of_dvd_pow (h.trans hus)
    · exact hr.dvd_of_dvd_pow h
  obtain ⟨x,hx,hc,hs⟩ := rough_separated A z Q B hA hQ hz hsm
  refine ⟨x,hx,hc,?_⟩
  let j := 2*A*z+z^2+1
  have hj := j.lt_pow_self (by decide : 1<10)
  have hx1 : 2*A*z<10^j := lt_trans (by dsimp [j]; omega) hj
  have hx2 : z^2<10^j := lt_trans (by dsimp [j]; omega) hj
  have hf := shifted_square_general A u k j hA hu h1 h2 hx1 hx2
  rw [separated_square_of _ _ _ hx1 hx2] at hf
  rw [hs]
  exact hf

lemma rough_residue (A u d s Q B : ℕ)
    (hA : 0<A) (hu : 0<u) (hQ : 0<Q) (ha : A.Coprime 10) (hsmooth : u ∣ 10^7)
    (hd : d+digitSum (2*A^2-1) = digitSum (u^2-1)+2*digitSum (A^2))
    (hb1 : 2*A*u ≤ 100) (hb2 : 2*A^2 ≤ 100) (hs : 36+d ≤ s) (hres : s%18=d%18) :
    ∃ x : ℕ, B<x ∧ x.Coprime Q ∧ digitSum (x^2)=s := by
  let k := (s-d)/18
  have hk : 2≤k := by dsimp [k]; omega
  have h100 : 100 ≤ (10:ℕ)^k := Nat.pow_le_pow_right (n := 10) (by decide) hk
  obtain ⟨x,hx,hc,h⟩ := rough_general A u k Q B hA hu (by omega) hQ ha hsmooth
    (hb1.trans h100) (hb2.trans h100)
  refine ⟨x,hx,hc,?_⟩
  dsimp [k] at h
  omega

theorem rough_square_from_37 (s Q B : ℕ) (hs : 37 ≤ s) (hm : s%3=1) (hQ : 0<Q) :
    ∃ x : ℕ, B<x ∧ x.Coprime Q ∧ digitSum (x^2)=s := by
  have hr : s%18=1 ∨ s%18=4 ∨ s%18=7 ∨ s%18=10 ∨ s%18=13 ∨ s%18=16 := by omega
  rcases hr with h | h | h | h | h | h
  · apply rough_residue 1 1 1 s Q B <;> first | assumption | decide
  · apply rough_residue 1 2 4 s Q B <;> first | assumption | decide | omega
  · apply rough_residue 1 4 7 s Q B <;> first | assumption | decide | omega
  · apply rough_residue 3 1 10 s Q B <;> first | assumption | decide | omega
  · apply rough_residue 3 2 13 s Q B <;> first | assumption | decide | omega
  · apply rough_residue 3 4 16 s Q B <;> first | assumption | decide | omega

lemma small_rough (u v s Q B : ℕ) (hu : 0<u) (hQ : 0<Q)
    (hv : v.Coprime 10) (hs : u+v ∣ 10^7)
    (hval : digitSum (u^2)+digitSum (2*u*v)+digitSum (v^2)=s) :
    ∃ x : ℕ, B<x ∧ x.Coprime Q ∧ digitSum (x^2)=s := by
  obtain ⟨x,hx,hc,ht⟩ := rough_separated u v Q B hu hQ hv
    (fun r hr hd => hr.dvd_of_dvd_pow (hd.trans hs))
  exact ⟨x,hx,hc,ht.trans hval⟩

theorem rough_square_from_13 (s Q B : ℕ) (hs : 13 ≤ s) (hm : s%3=1) (hQ : 0<Q) :
    ∃ x : ℕ, B<x ∧ x.Coprime Q ∧ digitSum (x^2)=s := by
  by_cases h : 37 ≤ s
  · exact rough_square_from_37 s Q B h hm hQ
  have hc : s=13 ∨ s=16 ∨ s=19 ∨ s=22 ∨ s=25 ∨ s=28 ∨ s=31 ∨ s=34 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small_rough 15 1 _ _ _ (by decide) hQ (by decide) (by decide) (by decide)
  · exact small_rough 3 1 _ _ _ (by decide) hQ (by decide) (by decide) (by decide)
  · exact small_rough 7 1 _ _ _ (by decide) hQ (by decide) (by decide) (by decide)
  · exact small_rough 19 1 _ _ _ (by decide) hQ (by decide) (by decide) (by decide)
  · exact small_rough 31 1 _ _ _ (by decide) hQ (by decide) (by decide) (by decide)
  · exact small_rough 7 3 _ _ _ (by decide) hQ (by decide) (by decide) (by decide)
  · exact small_rough 9 7 _ _ _ (by decide) hQ (by decide) (by decide) (by decide)
  · exact small_rough 29 3 _ _ _ (by decide) hQ (by decide) (by decide) (by decide)

end A234429
