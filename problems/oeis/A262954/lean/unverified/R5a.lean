import salvage
open OMA.S_oeis_a262954
namespace A262954
namespace LiveSum
open Finset Sift SplitSieve
open Straight hiding pool scale
open RedLog (mu pool mem_pool pool_sub factors negRate rate)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M D : ℕ} {A B S T d e : Finset ℕ}

theorem four (h : ∀ p : ℕ, p.Prime → p ∣ b → p%4=1) : b%4=1 := by
  induction b using Nat.recOnMul with
  | zero => exact absurd (h 2 Nat.prime_two (dvd_zero _)) (by decide)
  | one => rfl
  | prime p hp => exact h p hp dvd_rfl
  | mul a b ha hb =>
    rw [Nat.mul_mod,ha (fun p hp hd => h p hp (hd.trans (dvd_mul_right ..))),
      hb (fun p hp hd => h p hp (hd.trans (dvd_mul_left ..)))]

theorem small_factor (hn : (2*H)^4 ≤ n) (hi : i ∈ live n Z H)
    (hb : b ∣ Sift.residual n i) (hl : b ≤ Z) : b%4 = 1 := by
  apply four
  intro p hp hd
  have he := hd.trans hb
  have h₂ : p ≠ 2 := by
    rintro rfl
    unfold Sift.residual at he
    omega
  have h₃ : p%4 ≠ 3 := fun h =>
    (clean_spec.mp (live_clean hn hi)).2 p (mem_primes.mpr ⟨hp,h,
      (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hb (res_pos n i)) hd).trans hl⟩) he
  have ho := hp.eq_two_or_odd.resolve_left h₂
  omega

theorem omitted_sign (hn : (2*H)^4 ≤ n) (hi : i ∈ live n Z H)
    (hz : 1 < Z) (hd : d ⊆ factors n Z i)
    (hx : 8*n+1 < modulus d*(X+1)) (hu : X+1 ≤ Z+1) :
    w mu d = 1 := by
  have hs := hd.trans (show factors n Z i ⊆ pool Z (8*n+1) from filter_subset ..)
  have hv := mod_val (hs.trans (pool_sub ..))
  have hm : modulus d ∣ Sift.residual n i :=
    (PairCut.prod_dvd_iff hs).mpr fun p hp => (mem_filter.mp (hd hp)).2
  have ht : Sift.residual n i / modulus d ≤ Z := by
    have he := (Nat.div_lt_iff_lt_mul hv).mpr
      ((RedLog.residual_le n i).trans_lt (hx.trans_eq (Nat.mul_comm ..)))
    omega
  have he := small_factor hn hi (Nat.div_dvd_of_dvd hm) ht
  have hχ : DivSum.valid 1 (Sift.residual n i / modulus d) := by
    simp only [DivSum.valid,if_true]
    omega
  rw [PairCut.mu_chi hz hs,← complement_chi
    (by unfold Sift.residual; omega : Sift.residual n i%8=1) hm,DivSum.chi,if_pos hχ,Int.cast_one]


def sectionAt (S : Finset ℕ) (X : ℕ) := S.powerset.filter (fun d => modulus d ≤ X)

theorem sec_mem : d ∈ sectionAt S X ↔ d ⊆ S ∧ modulus d ≤ X := by
  simp only [sectionAt,mem_filter,mem_powerset]

def actual (n X i : ℕ) (S : Finset ℕ) :=
  ∑ d ∈ sectionAt (RedCut.hits n i S) X, w mu d

theorem actual_le (hn : (2*H)^4 ≤ n) (hi : i ∈ live n Z H)
    (hz : 1 < Z) (hs : S ⊆ pool Z (8*n+1)) (hx : (8*n+1)/(Z+1) ≤ X) :
    actual n X i S ≤ ∑ d ∈ (RedCut.hits n i S).powerset, w mu d := by
  apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
  intro d hd he
  have ha : X < modulus d := lt_of_not_ge fun hu => he (mem_filter.mpr ⟨hd,hu⟩)
  have h : d ⊆ factors n Z i := by
    intro p hp
    obtain ⟨hp,hb⟩ := mem_filter.mp (mem_powerset.mp hd hp)
    exact mem_filter.mpr ⟨hs hp,hb⟩
  rw [omitted_sign hn hi hz h ((Nat.div_lt_iff_lt_mul (Nat.succ_pos Z)).mp
    (hx.trans_lt ha)) le_rfl]
  norm_num

theorem actual_miss (hn : (2*H)^4 ≤ n) (hi : i ∈ live n Z H)
    (hz : 1 < Z) (hs : RedCut.Covers n Z S) (hx : (8*n+1)/(Z+1) ≤ X)
    (hf : ¬∃ y, P n (point n i) y) : actual n X i S ≤ 0 :=
  (actual_le hn hi hz hs.2 hx).trans_eq (RedLog.sign_zero (RedCut.miss_hit hs hn hi hf))

theorem actual_unit (hn : (2*H)^4 ≤ n) (hi : i ∈ live n Z H)
    (hz : 1 < Z) (hs : S ⊆ pool Z (8*n+1)) (hx : (8*n+1)/(Z+1) ≤ X) :
    actual n X i S ≤ 1 := by
  apply (actual_le hn hi hz hs hx).trans
  rcases (RedCut.hits n i S).eq_empty_or_nonempty with h|h
  · simp [h,w]
  rw [RedLog.sign_zero h]
  norm_num


theorem actual_total (hn : (2*H)^4 ≤ n) (hz : 1 < Z) (hs : RedCut.Covers n Z S)
    (hx : (8*n+1)/(Z+1) ≤ X) (hf : ¬GoalAt n) :
    ∑ i ∈ live n Z H, actual n X i S ≤ 1 := by
  obtain ⟨t,ht,hl,hm⟩ := misses_subset (live n Z H) hf
  rw [← sum_sdiff ht]
  have he : ∑ i ∈ t, actual n X i S ≤ 0 :=
    sum_nonpos fun i hi => actual_miss hn (ht hi) hz hs hx (hm i hi)
  apply le_trans (add_le_of_nonpos_right he)
  apply le_trans (sum_le_sum (fun i hi => actual_unit hn (mem_sdiff.mp hi).1 hz hs.2 hx))
  rw [sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset ht]
  exact_mod_cast (show (live n Z H).card - t.card ≤ 1 by omega)

def model (n X : ℕ) (S : Finset ℕ) :=
  ∑ d ∈ sectionAt S X, w (negRate n) d

theorem model_eq (hs : S ⊆ pool Z M) (hx : 0 < X) (n : ℕ) :
    model n X S = part S (negRate n) (Real.log X) := by
  rw [model,sectionAt,sum_filter,part]
  refine sum_congr rfl fun d hd => ?_
  have he := ((mem_powerset.mp hd).trans hs).trans (pool_sub ..)
  have hv := mod_val he
  simp [cut,mod_height he,Real.log_le_log_iff (by positivity : (0:ℝ) < modulus d)
    (by positivity : (0:ℝ) < X)]

theorem model_floor (hk : 0 < K) (hg : MainWeight.Fine K Z) (hy : M ≤ Z^K)
    (hs : S ⊆ pool Z M) (hx : 0 < X) (hu : X ≤ M) (n : ℕ) :
    RedCut.floorWeight K ≤ model n X S := by
  rw [model_eq hs hx]
  exact RedCut.part_floor hk hg (hx.trans_le hu) hy hs (Real.log_nonneg (by exact_mod_cast hx))
    (Real.log_le_log (by positivity) (by exact_mod_cast hu)) n

end
end LiveSum


end A262954
