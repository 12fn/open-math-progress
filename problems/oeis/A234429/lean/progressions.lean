import balanced

open OMA.S_oeis_a234429
namespace A234429

lemma balanced_mod_ten (k : ℕ) (hk : 0<k) :
    balancedPoly (10^k) ≡ 9 [MOD 10] := by
  have hB : (10:ℕ)^k%10=0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))
  have he := balanced_polynomial_add (10^k)
    (show 2≤(10:ℕ)^k from (by decide : 2≤10).trans
      (le_self_pow₀ (by decide) (by omega)))
  have h4 : ((10:ℕ)^k)^4%10=0 := by rw [Nat.pow_mod,hB]
  have h2 : ((10:ℕ)^k)^2%10=0 := by rw [Nat.pow_mod,hB]
  change balancedPoly (10^k)%10=9
  omega

lemma progression_reduced (A k : ℕ) (hk : 0<k) (hA : A ∣ 10^40) :
    (A*(10^k)^9+balancedPoly (10^k)).Coprime (10*balancedPoly (10^k)) := by
  let P := balancedPoly (10^k)
  let B := 10^k
  have hP : P.Coprime 10 := by
    change P.gcd 10=1
    exact (balanced_mod_ten k hk).gcd_eq.trans (by decide)
  have hA' : A.Coprime P := (hP.symm.pow_left 40).of_dvd_left hA
  have hB : (B^9).Coprime P := (hP.symm.pow_left k).pow_left 9
  have hd : 10 ∣ A*B^9 := dvd_mul_of_dvd_right
    ((dvd_pow_self 10 (by omega : k≠0)).trans (dvd_pow_self _ (by decide : 9≠0))) _
  have he : A*B^9+P ≡ P [MOD 10] := by
    simpa using (Nat.modEq_zero_iff_dvd.mpr hd).add_right P
  exact Nat.coprime_mul_iff_right.mpr ⟨he.gcd_eq.trans hP,
    Nat.coprime_add_self_left.mpr (Nat.coprime_mul_iff_left.mpr ⟨hA',hB⟩)⟩

lemma progression_offsets (s : ℕ) (hs : 1600<s) (hm : s%3=1) :
    ∃ A k : ℕ, 0<A ∧ A≤10^12 ∧ A ∣ 10^40 ∧ 27≤k ∧
      digitSum (A^2)≤106 ∧ digitSum (A^2)+54*k=s := by
  by_cases h1 : s%54=1
  · refine ⟨1,(s-1)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (1^2)=1 by decide]
    omega
  by_cases h4 : s%54=4
  · refine ⟨2,(s-4)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (2^2)=4 by decide]
    omega
  by_cases h7 : s%54=7
  · refine ⟨4,(s-7)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (4^2)=7 by decide]
    omega
  by_cases h10 : s%54=10
  · refine ⟨8,(s-10)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (8^2)=10 by decide]
    omega
  by_cases h13 : s%54=13
  · refine ⟨16,(s-13)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (16^2)=13 by decide]
    omega
  by_cases h16 : s%54=16
  · refine ⟨8388608,(s-70)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (8388608^2)=70 by decide]
    omega
  by_cases h19 : s%54=19
  · refine ⟨64,(s-19)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (64^2)=19 by decide]
    omega
  by_cases h22 : s%54=22
  · refine ⟨128,(s-22)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (128^2)=22 by decide]
    omega
  by_cases h25 : s%54=25
  · refine ⟨256,(s-25)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (256^2)=25 by decide]
    omega
  by_cases h28 : s%54=28
  · refine ⟨15625,(s-28)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (15625^2)=28 by decide]
    omega
  by_cases h31 : s%54=31
  · refine ⟨1024,(s-31)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (1024^2)=31 by decide]
    omega
  by_cases h34 : s%54=34
  · refine ⟨78125,(s-34)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (78125^2)=34 by decide]
    omega
  by_cases h37 : s%54=37
  · refine ⟨4096,(s-37)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (4096^2)=37 by decide]
    omega
  by_cases h40 : s%54=40
  · refine ⟨3125,(s-40)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (3125^2)=40 by decide]
    omega
  by_cases h43 : s%54=43
  · refine ⟨16384,(s-43)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (16384^2)=43 by decide]
    omega
  by_cases h46 : s%54=46
  · refine ⟨2097152,(s-46)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (2097152^2)=46 by decide]
    omega
  by_cases h49 : s%54=49
  · refine ⟨17179869184,(s-103)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (17179869184^2)=103 by decide]
    omega
  by_cases h52 : s%54=52
  · refine ⟨152587890625,(s-106)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (152587890625^2)=106 by decide]
    omega
  omega

lemma room_for_progression (k : ℕ) (hk : 27≤k) :
    10^11≤(10:ℕ)^((k-4)/2) ∧ 1000*((10:ℕ)^((k-4)/2))^2 ≤ 10^k := by
  constructor
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [← pow_mul,show 1000=(10:ℕ)^3 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem same_sum_progression (s : ℕ) (hs : 1600<s) (hm : s%3=1) :
    ∃ a d k : ℕ, 27≤k ∧ 54*k ≤ s ∧ s≤54*k+106 ∧ a.Coprime d ∧ 0<d ∧
      ∀ i : ℕ, i<10^((k-4)/2) → a+d*i<(10^k)^10 ∧ digitSum ((a+d*i)^2)=s := by
  obtain ⟨A,k,hA,hAs,hD,hk,hMax,he⟩ := progression_offsets s hs hm
  let B := 10^k
  let P := balancedPoly B
  have hP : 0<P := by
    have hx := balanced_mod_ten k (by omega)
    change P%10=9 at hx
    omega
  refine ⟨A*B^9+P,10*P,k,hk,by omega,by omega,progression_reduced A k (by omega) hD,
    by positivity,?_⟩
  intro i hi
  let L := 10^((k-4)/2)
  obtain ⟨hL,hbig⟩ := room_for_progression k hk
  change 10^11≤L at hL
  change 1000*L^2≤B at hbig
  have ht : 10*i+1 < 10*L := by omega
  have ht2 : 2*(10*i+1)^2 < B := by nlinarith [Nat.pow_lt_pow_left ht (by decide : 2≠0)]
  have hA10 : A≤10*L := by omega
  have hmt : 2*A*(10*i+1) < B := by
    have hmul := Nat.mul_le_mul hA10 ht.le
    nlinarith [show 0<L by omega]
  rw [show A*B^9+P+10*P*i=A*B^9+(10*i+1)*P by ring]
  constructor
  · have hB : 10^13<B := lt_of_lt_of_le (by decide : (10:ℕ)^13<10^14)
        (Nat.pow_le_pow_right (by decide) (by omega))
    have hPbound : P<B^5 := by
      have he := balanced_polynomial_add B (by omega)
      change P+(B+1)=_ at he
      have h24 : B^2≤B^4 := Nat.pow_le_pow_right (by omega) (by decide)
      rw [pow_succ]
      nlinarith [Nat.mul_le_mul_left (B^4) (show 2+1≤B by omega),pow_pos (show 0<B by omega) 4]
    have htB : 10*i+1<B := by nlinarith [sq_nonneg (10*i:ℤ)]
    have hlow : (10*i+1)*P<B^9 := calc
      _ < B*B^5 := Nat.mul_lt_mul_of_lt_of_le htB hPbound.le (by omega)
      _ = B^6 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
    calc
      _ < (A+1)*B^9 := by nlinarith
      _ ≤ B*B^9 := Nat.mul_le_mul_right _ (by omega)
      _ = B^10 := by ring
  · exact (progression_digit_sum A (10*i+1) k hA (by omega) ht2 hmt).trans he
end A234429
