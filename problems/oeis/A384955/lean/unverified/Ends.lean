import Near

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

theorem commonValue_dvd (k : ℕ) : commonValue k ∣ (45*k+9).factorial := by
  obtain ⟨m,_,_,hs,hm⟩ := all_suffixes k 0 0 (by positivity)
  have hf := Nat.div_mul_cancel (denominator_dvd (Nat.digits 10 m))
  change a m * factorialProduct (Nat.digits 10 m) = (decimalSum m).factorial at hf
  rw [hs,hm] at hf
  exact ⟨_,hf.symm⟩

theorem large_balanced (k : ℕ) (hk : 100 ≤ k) :
    20*k+2 < (Nat.digits 10 (stripped (commonValue (2*k)))).length := by
  let N := commonValue (2*k)
  let s := 45*(2*k)+9
  let t := padicValNat 10 N
  let u := stripped N
  have he : 10^t*u = N := Nat.pow_padicValNat_mul_divMaxPow _ _
  have ht : t ≤ s/4 := by
    have hd : 5^t ∣ s.factorial :=
      (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) t).trans ((pow_padicValNat_dvd).trans (commonValue_dvd _))
    exact ((Nat.prime_five.pow_dvd_iff_le_factorization s.factorial_ne_zero).mp hd).trans
      (Nat.factorization_factorial_le_div_pred Nat.prime_five s)
  have hl : 10^(135*k) ≤ s.factorial := by
    calc
      10^(135*k) = (10^3)^(45*k) := by rw [← pow_mul]; congr 1; omega
      _ ≤ (45*k+1)^(45*k) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (45*k+1).ascFactorial (45*k) := Nat.pow_succ_le_ascFactorial _ _
      _ ≤ (45*k).factorial*(45*k+1).ascFactorial (45*k) :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      _ = (45*k+45*k).factorial := Nat.factorial_mul_ascFactorial _ _
      _ ≤ _ := Nat.factorial_le (by dsimp [s]; omega)
  have hD : (factorialProduct (List.range 10))^(2*k)*(9 : ℕ).factorial ≤ 10^(44*k+6) := by
    calc
      _ ≤ (10^22)^(2*k)*10^6 := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide +kernel) _) (by decide)
      _ = _ := by rw [← pow_mul,←pow_add]; congr 1; omega
  have hN : 10^(80*k) ≤ N := by
    apply (Nat.le_div_iff_mul_le (by positivity [denominator_pos (List.range 10)])).mpr
    calc
      _ ≤ 10^(80*k)*10^(44*k+6) := Nat.mul_le_mul_left _ hD
      _ ≤ _ := by rw [←pow_add]; exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hl
  have hmul : 10^t*10^(20*k+2) ≤ 10^t*u := by
    rw [←pow_add,he]
    exact (Nat.pow_le_pow_right (by decide) (by dsimp [s] at ht; omega)).trans hN
  exact (Nat.lt_digits_length_iff (by decide) _).mpr
    (Nat.le_of_mul_le_mul_left hmul (by positivity))

theorem complement_length (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    (complementDigits ds).length = 9*ds.length := by
  induction ds with
  | nil => simp [complementDigits]
  | cons d ds ih =>
    have h := ih fun _ hx => hd _ (List.mem_cons_of_mem _ hx)
    have hh := List.length_erase_of_mem (List.mem_range.mpr (hd d List.mem_cons_self))
    change (((List.range 10).erase d)++complementDigits ds).length = _
    simp only [List.length_append,List.length_cons,List.length_range] at hh ⊢
    omega

def sameEnds (k u m : ℕ) : Prop := ∃ low high mid₁ mid₂ : List ℕ,
  low.length = k ∧ high.length = k ∧ mid₁.length = mid₂.length ∧
  Nat.digits 10 u = low++mid₁++high ∧ Nat.digits 10 m = low++mid₂++high

theorem balanced_middle (k u : ℕ) (hk : 0 < k)
    (hl : 20*k+2 ≤ (Nat.digits 10 u).length) :
    ∃ m, m ≠ u ∧ sameEnds k u m ∧ decimalSum m = 45*(2*k)+9 ∧ a m = commonValue (2*k) := by
  let D := Nat.digits 10 u
  let low := D.take k
  let rest := D.drop k
  let cut := rest.length-k
  let gap := rest.take cut
  let high := rest.drop cut
  have hlD : 20*k+2 ≤ D.length := hl
  have hrest : rest.length = D.length-k := List.length_drop
  have hlo : low.length = k := by simp [low]; omega
  have hhi : high.length = k := by simp only [high,List.length_drop,cut]; omega
  have hgap : gap.length = D.length-2*k := by simp only [gap,List.length_take,cut]; omega
  have splitD : low++gap++high = D := by
    rw [List.append_assoc, List.take_append_drop cut rest, List.take_append_drop k D]
  have hv : ∀ d ∈ low++high, d < 10 := by
    intro d hh
    rcases List.mem_append.mp hh with hh|hh
    · exact Nat.digits_lt_base (by decide) (List.mem_of_mem_take hh)
    · exact Nat.digits_lt_base (by decide) (List.mem_of_mem_drop (List.mem_of_mem_drop hh))
  let F := complementDigits (low++high)
  have hf : F.length = 18*k := by
    rw [show F.length = 9*(low++high).length from complement_length _ hv,
      List.length_append,hlo,hhi]
    omega
  have hF : ∀ d ∈ F, d < 10 := by
    intro d hh
    obtain ⟨_,_,he⟩ := List.mem_flatMap.mp hh
    exact List.mem_range.mp (List.mem_of_mem_erase he)
  have hu : u ≠ 0 := by intro hz; simp [D,hz] at hlD
  have hne : high ≠ [] := List.length_pos_iff.mp (hhi ▸ hk)
  have hlast : high.getLast hne ≠ 0 := by
    have he := List.getLast_congr (l₁ := low++gap++high) (l₂ := D) (by simp [hne])
      (Nat.digits_ne_nil_iff_ne_zero.mpr hu) splitD
    rw [List.getLast_append_of_ne_nil _ hne] at he
    exact he ▸ Nat.getLast_digit_ne_zero 10 hu
  let z := gap.length-(18*k+2)
  let tag (b : Bool) : List ℕ := if b then [0,9] else [9,0]
  let middle (b : Bool) := tag b ++ F ++ List.replicate z 0
  let full (b : Bool) := low++middle b++high
  have hg (b : Bool) : (middle b).length = gap.length := by
    cases b <;> simp [middle,tag,hf,z] <;> omega
  have hfull (b : Bool) : ∀ d ∈ full b, d < 10 := by
    intro d hh
    simp only [full,middle,List.mem_append,List.mem_replicate] at hh
    rcases hh with (hlo'|((ht|hf')|⟨_,rfl⟩))|hhi'
    · exact hv _ (List.mem_append_left _ hlo')
    · cases b <;> simp [tag] at ht <;> omega
    · exact hF _ hf'
    · decide
    · exact hv _ (List.mem_append_right _ hhi')
  let val (b : Bool) := Nat.ofDigits 10 (full b)
  have he (b : Bool) : Nat.digits 10 (val b) = full b := by
    apply Nat.digits_ofDigits _ (by decide) _ (hfull b)
    intro hh
    rw [List.getLast_append_of_ne_nil _ hne]
    exact hlast
  have distinct : val true ≠ val false := by
    intro hvv
    have hh := congrArg (Nat.digits 10) hvv
    rw [he,he] at hh
    change (low++middle true)++high = (low++middle false)++high at hh
    have hh' := List.append_cancel_left (List.append_cancel_right hh)
    simp [middle,tag] at hh'
  obtain ⟨b,hb⟩ : ∃ b, val b ≠ u := by
    by_cases h : val true = u
    · exact ⟨false,fun h' => distinct (h.trans h'.symm)⟩
    · exact ⟨true,h⟩
  obtain ⟨hs,hq⟩ := complement_stats _ hv
  change (low++high).sum+F.sum = _ at hs
  change factorialProduct (low++high)*factorialProduct F = _ at hq
  rw [List.length_append,hlo,hhi,← Nat.two_mul] at hs hq
  have hs' : (full b).sum = 45*(2*k)+9 := by
    rw [List.sum_append] at hs
    cases b <;> simp [full,middle,tag] <;> omega
  have hq' : factorialProduct (full b) = (factorialProduct (List.range 10))^(2*k)*(9 : ℕ).factorial := by
    have hap (a b : List ℕ) : factorialProduct (a++b) = factorialProduct a*factorialProduct b := by
      simp [factorialProduct]
    rw [hap] at hq
    have htag : factorialProduct (tag b) = (9 : ℕ).factorial := by cases b <;> decide
    have hz : factorialProduct (List.replicate z 0) = 1 := by simp [factorialProduct]
    simp only [full,middle,hap,htag,hz,mul_one,←hq]
    ring
  refine ⟨val b,hb,⟨low,high,gap,middle b,hlo,hhi,(hg b).symm,splitD.symm,he b⟩,?_,?_⟩
  · simpa [decimalSum,he] using hs'
  · change (Nat.digits 10 (val b)).sum.factorial/factorialProduct (Nat.digits 10 (val b)) = _
    rw [he,hs',hq']
    rfl

theorem nonfixed_matching_ends (k : ℕ) (hk : 100 ≤ k) :
    ∃ m, let u := stripped (a m)
         m ≠ u ∧ sameEnds k u m ∧ decimalSum m = 90*k+9 := by
  let u := stripped (commonValue (2*k))
  have hh := large_balanced k hk
  obtain ⟨m,hne,hm,hs,ha⟩ := balanced_middle k u (by omega) (Nat.le_of_lt hh)
  refine ⟨m,?_⟩
  dsimp only
  rw [ha]
  exact ⟨hne,hm,by omega⟩

end OMA.DecimalMultinomial
#print axioms OMA.DecimalMultinomial.nonfixed_matching_ends
