theorem truncated_high {S : Finset ℕ} {m p c : ℕ} (hp : p.Prime) (hcm : c ≤ m)
    (hx : ∀ x ∈ S, x < 4^m) (ho : Separated S) :
    (∑ x ∈ S, ∑ j ∈ range c, if max (8*m) (4^j) ≤ wt p x then 4^(j+1) else 0)
      ≤ 16 * 2^m * 2^c := by
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ range c, (16*2^m) * 2^j := by
      apply sum_le_sum
      intro j hj
      let U := S.filter (fun x => max (8*m) (4^j) ≤ wt p x)
      obtain ⟨M,hM,hd⟩ := common_power (S := U) (b := max (8*m) (4^j)) hp
        (fun _ h => (mem_filter.mp h).2)
      have hc := high_hits ((mem_range.mp hj).le.trans hcm) hM
        (fun x h => hx x (mem_filter.mp (show x ∈ U from h)).1)
        (fun x h u hu v hv => ho x (mem_filter.mp h).1 u (mem_filter.mp hu).1 v (mem_filter.mp hv).1) hd
      rw [← sum_filter, sum_const, smul_eq_mul]
      apply (Nat.mul_le_mul_right _ hc).trans
      have he : (2:ℕ)^(m-j) * 2^j = 2^m := by rw [← pow_add, Nat.sub_add_cancel ((mem_range.mp hj).le.trans hcm)]
      have ha : (4:ℕ)^j = 2^j*2^j := by rw [← mul_pow]; rfl
      rw [pow_succ, ha, ← he]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum, Nat.geomSum_eq (by decide : 2 ≤ 2)]
      simp only [Nat.reduceSub, Nat.div_one]
      calc
        _ ≤ 16 * 2^m * 2^c := Nat.mul_le_mul_left _ (Nat.sub_le _ _)


theorem truncated_weight {w m c : ℕ} (hw : w < 4^c) :
    w + 1 ≤ 16*m + 1 + ∑ j ∈ range c, if max (8*m) (4^j) ≤ w then 4^(j+1) else 0 := by
  by_cases h : w ≤ 16*m
  · omega
  have hn : 0 < w := by omega
  let j := Nat.log 4 w
  have hj : j < c := Nat.log_lt_of_lt_pow hn.ne' hw
  have hmax : max (8*m) (4^j) ≤ w := max_le (by omega) (Nat.pow_log_le_self _ hn.ne')
  have hs := single_le_sum (f := fun j => if max (8*m) (4^j) ≤ w then 4^(j+1) else 0)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)
  rw [if_pos hmax] at hs
  have ht : w < 4^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  omega

theorem four_as_two (m : ℕ) : (4:ℕ)^m = 2^(2*m) := by rw [pow_mul]; rfl


theorem trimmed_mass {p m : ℕ} {S : Finset ℕ} (hp : p.Prime)
    (hp0 : 2^(8*m) ≤ p) (hx : ∀ x ∈ S, x < 4^(8*m)) (ho : Separated S)
    (hw : ∀ x ∈ S, wt p x < 4^(6*m)) :
    p^(termsProd S).factorization p ≤ 2^((256*m+18)*2^(14*m)) := by
  let U := S.filter fun x => p ∣ 2^x-x
  have hu : ∀ x ∈ U, x ∈ S := fun _ h => (mem_filter.mp h).1
  have hu' : ∀ x ∈ U, x < 4^(8*m) := fun _ h => hx _ (hu _ h)
  have hc : U.card ≤ 2*2^(14*m) := by
    have h := low_hits (by omega : 2*m ≤ 8*m) (by
      rw [show 4*(2*m)=8*m by ring]; exact hp0 : 2^(4*(2*m)) ≤ p)
      hu' (fun x h => (mem_filter.mp h).2)
    rw [four_as_two, mul_assoc, ← pow_add, show 2*m+2*(8*m-2*m)=14*m by omega] at h
    exact h
  have hh := truncated_high hp (by omega : 6*m ≤ 8*m) hu'
    (fun x h u hu1 v hv => ho x (hu _ h) u (hu _ hu1) v (hu _ hv))
  rw [mul_assoc, ← pow_add, show 8*m+6*m=14*m by ring] at hh
  have hsum : ∑ x ∈ U, (wt p x + 1) ≤ (256*m+18)*2^(14*m) := by
    have hm := sum_le_sum (s := U) (fun x h =>
      truncated_weight (m := 8*m) (hw x (hu x h)))
    conv_rhs at hm => rw [sum_add_distrib, sum_const, smul_eq_mul]
    exact hm.trans ((Nat.add_le_add (Nat.mul_le_mul_right _ hc) hh).trans (le_of_eq (by ring)))
  unfold termsProd
  rw [Nat.factorization_prod_apply (fun x _ => (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne'),
    ← prod_pow_eq_pow_sum]
  calc
    _ = ∏ x ∈ U, p^(2^x-x).factorization p := by
      symm
      apply prod_subset (filter_subset _ _)
      intro x hx hx'
      have hd : ¬p ∣ 2^x-x := fun hd => hx' (mem_filter.mpr ⟨hx,hd⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hd, pow_zero]
    _ ≤ ∏ x ∈ U, 2^(wt p x+1) := prod_le_prod' fun x _ =>
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
    _ = 2^(∑ x ∈ U, (wt p x+1)) := prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hsum


def Peak (m x : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ 4^(6*m) ≤ wt p x

def supportBefore (N : ℕ) := (termsProd (Ico 1 N)).primeFactors

theorem within_support {S : Finset ℕ} {N : ℕ} (h : S ⊆ Ico 1 N) :
    (termsProd S).primeFactors ⊆ supportBefore N := by
  intro p hp
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hp,hd.trans (prod_dvd_prod_of_subset S (Ico 1 N)
    (fun x => 2^x-x) h),(termsProd_pos _).ne'⟩

theorem nonpeak_sum {m : ℕ} {S : Finset ℕ} (hx : ∀ x ∈ S, x < 4^(8*m))
    (ho : Separated S) (hw : ∀ x ∈ S, ¬ Peak m x) :
    termsProd S ≤ 2^(81*4^(8*m)*2^(8*m) +
      ((256*m+18)*2^(14*m))*(termsProd S).primeFactors.card) := by
  let A := (termsProd S).primeFactors
  let B := A.filter fun p => p < 2^(8*m)
  let C := A.filter fun p => ¬ p < 2^(8*m)
  have hb : B.card ≤ 2^(8*m) := by
    conv_rhs => rw [← card_range (2^(8*m))]
    exact card_le_card fun p hp => mem_range.mpr (mem_filter.mp hp).2
  have hc : C.card ≤ A.card := card_le_card (filter_subset _ _)
  let f (p : ℕ) := p^(termsProd S).factorization p
  have ha : termsProd S = ∏ p ∈ A, f p := Nat.prod_primeFactors_pow_factorization (termsProd_pos _).ne'
  have h1 : ∏ p ∈ B, f p ≤ 2^(81*4^(8*m)*2^(8*m)) := by
    calc
      _ ≤ ∏ _p ∈ B, 2^(81*4^(8*m)) := prod_le_prod' fun p hp =>
        prime_contribution (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1) hx ho
      _ = 2^(81*4^(8*m)*B.card) := by rw [prod_const,← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hb)
  have h2 : ∏ p ∈ C, f p ≤ 2^(((256*m+18)*2^(14*m))*A.card) := by
    calc
      _ ≤ ∏ _p ∈ C, 2^((256*m+18)*2^(14*m)) := by
        apply prod_le_prod'
        intro p hp
        have hp' := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
        exact trimmed_mass hp' (le_of_not_gt (mem_filter.mp hp).2) hx ho
          (fun x h => lt_of_not_ge fun h' => hw x h ⟨_,hp',h'⟩)
      _ = 2^(((256*m+18)*2^(14*m))*C.card) := by rw [prod_const,← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hc)
  rw [pow_add]
  apply le_trans _ (Nat.mul_le_mul h1 h2)
  exact le_of_eq (ha.trans (prod_filter_mul_prod_filter_not (s := A) (fun p => p < 2^(8*m)) f).symm)


theorem nonpeak_count {m X : ℕ} (hX : X ≤ 2^(16*m)) {S : Finset ℕ}
    (hx : ∀ x ∈ S, 2^(15*m)+1 ≤ x ∧ x < X)
    (ho : Separated S) (hw : ∀ x ∈ S, ¬Peak m x) :
    2^m*S.card ≤ 81*2^(10*m) + (256*m+18)*(supportBefore X).card := by
  have hsub : S ⊆ Ico 1 X := by
    intro x h
    have := hx x h
    exact mem_Ico.mpr ⟨le_trans (Nat.le_add_left 1 _) this.1,this.2⟩
  have hcard := card_le_card (within_support hsub)
  have he : 4^(8*m) = (2:ℕ)^(16*m) := by rw [four_as_two]; ring
  have hx' : ∀ x ∈ S, x < 4^(8*m) := fun x h => by rw [he]; exact (hx x h).2.trans_le hX
  have hl := (product_lower (b := 2^(15*m)) (fun x h => (hx x h).1)).trans
    (nonpeak_sum hx' ho hw)
  have hb := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hl
  rw [he] at hb
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(14*m))
  calc
    _ = 2^(15*m)*S.card := by rw [← mul_assoc,← pow_add,show 14*m+m=15*m by ring]
    _ ≤ _ := hb
    _ ≤ 81*2^(16*m)*2^(8*m) +
        (256*m+18)*2^(14*m)*(supportBefore X).card :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hcard) _
    _ = _ := by
      rw [mul_add (2^(14*m)), mul_assoc 81, ← pow_add,
        mul_left_comm (2^(14*m)) 81, ← pow_add, show 16*m+8*m=14*m+10*m by ring]
      ring

theorem nonpeak_cover {m X : ℕ} (hX : X ≤ 2^(16*m)) {S : Finset ℕ}
    (hx : ∀ x ∈ S, 2^(15*m)+1 ≤ x ∧ x < X)
    (hw : ∀ x ∈ S, ¬Peak m x) :
    2^m*S.card ≤ 16*m * (81*2^(10*m) + (256*m+18)*(supportBefore X).card) := by
  let f (x : ℕ) := Nat.log 2 x
  have hmap : ∀ x ∈ S, f x ∈ range (16*m) := by
    intro x h
    have := hx x h
    exact mem_range.mpr (Nat.log_lt_of_lt_pow (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_succ_le this.1))) (this.2.trans_le hX))
  have hsub : S ⊆ (range (16*m)).biUnion fun j => S.filter (fun x => f x = j) :=
    fun x h => mem_biUnion.mpr ⟨f x,hmap x h,mem_filter.mpr ⟨h,rfl⟩⟩
  apply (Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)).trans
  rw [mul_sum]
  apply le_trans _ (le_of_eq (show (∑ _j ∈ range (16*m), (81*2^(10*m) + (256*m+18)*(supportBefore X).card)) = _ by rw [sum_const,smul_eq_mul,card_range]))
  apply sum_le_sum
  intro j _
  apply nonpeak_count hX (fun x h => hx x (mem_filter.mp h).1) _
    (fun x h => hw x (mem_filter.mp h).1)
  intro x _ u hu v hv
  right
  have hu' := hx u (mem_filter.mp hu).1
  have h1 := Nat.pow_log_le_self 2 (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_succ_le hu'.1)) : u ≠ 0)
  have h2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) v
  change 2^f u ≤ u at h1
  change v < 2^(f v+1) at h2
  rw [(mem_filter.mp hu).2] at h1
  rw [(mem_filter.mp hv).2,pow_succ] at h2
  omega



theorem peak_cut {m : ℕ} (hm : 2 ≤ m) :
    2^(10*m)+16*m*2^(6*m) < (4:ℕ)^(6*m) := by
  have hu : 16*m ≤ 2^(4*m) := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [Nat.mul_succ 4, pow_add]
      omega
  calc
    _ ≤ 2^(10*m)+2^(4*m)*2^(6*m) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) _
    _ = 2^(10*m+1) := by rw [← pow_add, show 4*m+6*m=10*m by ring,pow_succ]; omega
    _ < _ := by rw [four_as_two]; exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem index_of_peak {p m x : ℕ}
    (hw : 4^(6*m) ≤ wt p x) : p ∣ 2^x-x := by
  by_contra hd
  simp [wt,Nat.factorization_eq_zero_of_not_dvd hd] at hw


theorem high_modulus {m n k M : ℕ} (hm : 2 ≤ m)
    (hk : 0 < k) (hkn : k < n) (hn : n < 2^(16*m))
    (hpk : M ∣ 2^k-k) (hpn : M ∣ 2^n-n) (hb : 2^(4^(6*m)) ≤ M) :
    n ∈ allExceptional (16*m) := by
  classical
  have hN : n ≤ 2^(6*m)*2^(10*m) := by
    rw [← pow_add,show 6*m+10*m=16*m by ring]
    exact hn.le
  have hD : 3 ≤ 2^(10*m) :=
    le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) (by omega))
  have hB : 2^(2^(10*m))*n^(2^(6*m)) < M := by
    calc
      _ ≤ 2^(2^(10*m))*(2^(16*m))^(2^(6*m)) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn.le _)
      _ = 2^(2^(10*m)+16*m*2^(6*m)) := by rw [← pow_mul,← pow_add]
      _ < _ := (Nat.pow_lt_pow_right (by decide : 1 < 2) (peak_cut hm)).trans_le hb
  obtain ⟨hpow,hr⟩ := modulus_structure hk hkn hpk hpn hN hD hB
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hk.trans hkn,hn⟩,hpow,k,hr⟩

theorem peak_exclusion {m n k p : ℕ} (hm : 2 ≤ m)
    (hk : 0 < k) (hkn : k < n) (hn : n < 2^(16*m))
    (hp : p.Prime) (hk' : 4^(6*m) ≤ wt p k) (hn' : 4^(6*m) ≤ wt p n) :
    n ∈ allExceptional (16*m) := by
  obtain ⟨M,hM,hd⟩ := common_power (S := {k,n}) hp (b := 4^(6*m)) (by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption)
  exact high_modulus hm hk hkn hn (hd k (by simp)) (hd n (by simp)) hM

theorem peak_count {m X : ℕ} (hX : X ≤ 2^(16*m)) {S : Finset ℕ} (hm : 2 ≤ m)
    (hx : ∀ x ∈ S, 0 < x ∧ x < X)
    (he : ∀ x ∈ S, x ∉ allExceptional (16*m))
    (h : ∀ x ∈ S, Peak m x) :
    S.card ≤ (supportBefore X).card := by
  classical
  unfold Peak at h
  choose! f hf using h
  have hmap : Set.MapsTo f S (supportBefore X) := by
    intro x h
    have hd := index_of_peak (hf x h).2
    have hmem : x ∈ Ico 1 X := mem_Ico.mpr (hx x h)
    exact Nat.mem_primeFactors.mpr ⟨(hf x h).1,hd.trans (dvd_prod_of_mem
      (fun u => 2^u-u) hmem),(termsProd_pos _).ne'⟩
  have hinj : Set.InjOn f S := by
    intro x ha y hb heq
    rcases lt_trichotomy x y with hlt|he'|hgt
    · exact (he y hb (peak_exclusion hm (hx x ha).1 hlt ((hx y hb).2.trans_le hX)
        (hf x ha).1 (hf x ha).2 (heq.symm ▸ (hf y hb).2))).elim
    · exact he'
    · exact (he x ha (peak_exclusion hm (hx y hb).1 hgt ((hx x ha).2.trans_le hX)
        (hf y hb).1 (hf y hb).2 (heq ▸ (hf x ha).2))).elim
  exact card_le_card_of_injOn f hmap hinj


theorem nonpeak_few {m X : ℕ} (hX : X ≤ 2^(16*m)) {S : Finset ℕ}
    (hx : ∀ x ∈ S, 2^(15*m)+1 ≤ x ∧ x < X)
    (hw : ∀ x ∈ S, ¬Peak m x)
    (hP : (supportBefore X).card ≤ 2^(16*m)) :
    S.card ≤ 16*m*(256*m+99)*2^(15*m) := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^m)
  apply (nonpeak_cover hX hx hw).trans
  have hb : 2^(10*m) ≤ (2:ℕ)^(16*m) := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 16*m * (81*2^(16*m) + (256*m+18)*2^(16*m)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hb) (Nat.mul_le_mul_left _ hP))
    _ = 16*m*(256*m+99)*(2^m*2^(15*m)) := by
      rw [← pow_add, show m+15*m=16*m by ring]
      ring
    _ = _ := by ring

theorem near_linear_any (hc : okRelations = true) {m X : ℕ} (hX : X ≤ 2^(16*m)) (hm : 2 ≤ m) :
    X ≤ (supportBefore X).card +
      (16*m+1)*(16*m)^2 + (2^(15*m)+1) + 16*m*(256*m+99)*2^(15*m) := by
  classical
  by_cases hP : (supportBefore X).card ≤ X
  · let U := Ico (2^(15*m)+1) X
    let E := allExceptional (16*m)
    let S := U.filter (fun x => ¬Peak m x)
    let R := (U \ E).filter (Peak m)
    have hsub : range X ⊆ R ∪ E ∪ range (2^(15*m)+1) ∪ S := by
      intro x hx
      have hx' := mem_range.mp hx
      by_cases hsmall : x < 2^(15*m)+1
      · exact mem_union_left _ (mem_union_right _ (mem_range.mpr hsmall))
      have hxU : x ∈ U := mem_Ico.mpr ⟨le_of_not_gt hsmall,hx'⟩
      by_cases hpeak : Peak m x
      · by_cases he : x ∈ E
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ he))
        · have hr : x ∈ R := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxU,he⟩,hpeak⟩
          exact mem_union_left _ (mem_union_left _ (mem_union_left _ hr))
      · exact mem_union_right _ (mem_filter.mpr ⟨hxU,hpeak⟩)
    have hr : R.card ≤ (supportBefore X).card := by
      apply peak_count hX hm
      · intro x hx
        obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_sdiff.mp (mem_filter.mp hx).1).1
        exact ⟨lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_succ_le h1),h2⟩
      · exact fun x hx => (mem_sdiff.mp (mem_filter.mp hx).1).2
      · exact fun x hx => (mem_filter.mp hx).2
    have he := allExceptional_sparse hc (16*m)
    have hs := nonpeak_few (S := S) hX (fun x h => mem_Ico.mp (mem_filter.mp h).1)
      (fun x h => (mem_filter.mp h).2) (hP.trans hX)
    have h1 := card_le_card hsub
    rw [card_range] at h1
    exact ((h1.trans (card_union_le _ _)).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add hr he)) (card_range _).le)) hs))
  · exact (lt_of_not_ge hP).le.trans (le_trans (Nat.le_add_right _ _) (le_trans
      (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
theorem near_linear (hc : okRelations = true) {m : ℕ} (hm : 2 ≤ m) :
    2^(16*m) ≤ (supportBefore (2^(16*m))).card +
      (16*m+1)*(16*m)^2 + (2^(15*m)+1) + 16*m*(256*m+99)*2^(15*m) :=
  near_linear_any hc le_rfl hm


theorem big_exponent {m x p : ℕ} (hm : 3 ≤ m)
    (hx : 0 < x) (hx' : x < 2^(16*m)) (he : x ∉ allExceptional (16*m))
    (h : ¬∃ p, Prim x p) (hp : p.Prime) (hw : 4^(6*m) ≤ wt p x) :
    2^(3*m-1) ≤ (2^x-x).factorization p ∧
    ∀ k : ℕ, 0 < k → k < x → ¬ p^(2^x-x).factorization p ∣ 2^k-k := by
  let v := (2^x-x).factorization p
  have hv : 2^(4^(6*m)) ≤ p^v := (Nat.pow_le_pow_right (by decide : 0 < 2) hw).trans
    (Nat.pow_log_le_self _ (pow_ne_zero _ hp.ne_zero))
  constructor
  · have hN : x ≤ 2^(7*m)*2^(9*m) := by
      rw [← pow_add,show 7*m+9*m=16*m by ring]
      exact hx'.le
    have hD : 3 ≤ 2^(9*m) := (by decide : 3 ≤ 2^2).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    have hpB : p ≤ 2^(2^(9*m))*x^(2^(7*m)) := le_of_not_gt fun hgt =>
      h ⟨p,outside_allExceptional hx hx' he hN hD hp (index_of_peak hw) hgt⟩
    have hu : 16*m ≤ 2^(2*m) := by
      clear * - m hm
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ m hm ih =>
        rw [Nat.mul_succ 2, pow_add]
        omega
    have hpb : p ≤ 2^(2^(9*m+1)) := by
      calc
        _ ≤ 2^(2^(9*m))*(2^(16*m))^(2^(7*m)) :=
          hpB.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx'.le _))
        _ = 2^(2^(9*m)+16*m*2^(7*m)) := by rw [← pow_mul,← pow_add]
        _ ≤ _ := by
          apply Nat.pow_le_pow_right (by decide)
          have ht := Nat.mul_le_mul_right (2^(7*m)) hu
          rw [← pow_add,show 2*m+7*m=9*m by ring] at ht
          rw [pow_succ]
          omega
    have h1 := hv.trans (Nat.pow_le_pow_left hpb v)
    rw [← pow_mul, four_as_two, show 2*(6*m)=9*m+1+(3*m-1) by omega,
      pow_add 2 (9*m+1)] at h1
    exact Nat.le_of_mul_le_mul_left ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h1)
      (by positivity)
  · intro k hk hkx hd
    exact he (high_modulus (by omega) hk hkx hx' hd (Nat.ordProj_dvd _ _) hv)


theorem support_from_first (m : ℕ) :
    16*m*(supportBefore (2^(16*m))).card ≤
      (16*m+(good (2^(16*m))).card)*2^(16*m) := by
  let N := 2^(16*m)
  have h := support_from_good (S := Ico 1 N) (N := N) (16*m) (fun x h => mem_Ico.mp h)
  apply h.trans
  rw [add_mul]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _k ∈ good N, N := sum_le_sum fun k h => (mem_good.mp h).1.le
    _ = _ := by rw [sum_const,smul_eq_mul]

theorem bad_count (hc : okRelations = true) {m : ℕ} {S : Finset ℕ} (hm : 3 ≤ m)
    (hx : ∀ x ∈ S, 2^(15*m)+1 ≤ x ∧ x < 2^(16*m))
    (hbad : ∀ x ∈ S, ¬∃ p, Prim x p)
    (hval : ∀ x ∈ S, ∀ p : ℕ, p.Prime → (2^x-x).factorization p < 2^(3*m-1)) :
    S.card ≤ (16*m+1)*(16*m)^2 + (16*m*81*2^(9*m) +
      (256*m+18)*(16*m+(good (2^(16*m))).card)*2^(15*m)) := by
  let E := allExceptional (16*m)
  let T := S \ E
  have ht : T ⊆ S := sdiff_subset
  have hnp : ∀ x ∈ T, ¬Peak m x := by
    intro x h
    have hxs := ht h
    obtain ⟨hl,hu⟩ := hx x hxs
    rintro ⟨p,hp,hw⟩
    have hx0 := lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_succ_le hl)
    exact (hval x hxs p hp).not_ge
      (big_exponent hm hx0 hu (mem_sdiff.mp h).2 (hbad x hxs) hp hw).1
  have hsub : S ⊆ E ∪ T := by
    intro x h
    by_cases he : x ∈ E
    · exact mem_union_left _ he
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h,he⟩)
  apply ((card_le_card hsub).trans (card_union_le _ _)).trans
  apply Nat.add_le_add (allExceptional_sparse hc _)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^m)
  apply (nonpeak_cover (m := m) le_rfl (S := T) (fun x h => hx x (ht h)) hnp).trans
  rw [mul_add, mul_left_comm (16*m) (256*m+18)]
  apply (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left _ (support_from_first m))).trans
  apply le_of_eq
  rw [mul_add (2^m),mul_left_comm (2^m) (16*m*81),← pow_add,
    mul_left_comm (2^m) ((256*m+18)*(16*m+(good (2^(16*m))).card)), ← pow_add,
    show m+9*m=10*m by ring, show m+15*m=16*m by ring]
  ring

