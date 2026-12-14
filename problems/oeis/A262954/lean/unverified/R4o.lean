import R4n
open OMA.S_oeis_a262954
namespace A262954
namespace RedLog
open Finset Sift SplitSieve Straight
open scoped Classical
noncomputable section
variable {n N H m i r p q K X Y Z M b : ℕ} {S T d e : Finset ℕ} {u v t : ℝ} {a : ℕ → ℝ}

def mu : ℕ → ℝ := fun _ => -1

def test (S : Finset ℕ) (u : ℝ) := area S mu u

theorem sign_zero (hs : S.Nonempty) :
    ∑ d ∈ S.powerset, w mu d = 0 := by
  have he : ∏ p ∈ S, (1+mu p) = 0 := by
    obtain ⟨p,hp⟩ := hs
    exact prod_eq_zero hp (by simp [mu])
  rw [prod_one_add] at he
  exact he

theorem height_le (hs : ∀ p ∈ S, 0 < p) (hd : d ⊆ S) : height d ≤ height S :=
  sum_le_sum_of_subset_of_nonneg hd fun p hp _ => Real.log_nonneg (by exact_mod_cast hs p hp)

theorem test_remove (hs : ∀ p ∈ S, 0 < p) (hu : height S ≤ u) (hp : p ∈ S) :
    test S u = (∑ d ∈ (S.erase p).powerset, w mu d) * Real.log p := by
  rw [test,area,remove hp,sum_mul]
  refine sum_congr rfl fun d hd => ?_
  have he := mem_powerset.mp hd
  have h₁ := he.trans (erase_subset ..)
  have h₂ := insert_subset hp h₁
  have h₃ : p ∉ d := fun h => (notMem_erase p S) (he h)
  rw [ramp,ramp,max_eq_left (sub_nonneg.mpr ((height_le hs h₁).trans hu)),
    max_eq_left (sub_nonneg.mpr ((height_le hs h₂).trans hu)),height,height,sum_insert h₃,mu]
  ring

theorem test_empty (hu : 0 ≤ u) : test ∅ u = u := by
  simp [test,area,w,ramp,height,hu]

theorem test_zero (hs : ∀ p ∈ S, 0 < p) (hu : height S ≤ u) (hc : 2 ≤ S.card) :
    test S u = 0 := by
  obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < S.card)
  rw [test_remove hs hu hp,sign_zero (card_pos.mp (by rw [card_erase_of_mem hp]; omega)),zero_mul]


theorem test_bounds (hs : ∀ p ∈ S, 0 < p) (hu : height S ≤ u) :
    0 ≤ test S u ∧ test S u ≤ u := by
  have h₀ := (height_nn hs (mem_powerset.mpr (Subset.refl _))).trans hu
  rcases S.eq_empty_or_nonempty with h|⟨p,hp⟩
  · rw [h,test_empty h₀]; exact ⟨h₀,le_rfl⟩
  rw [test_remove hs hu hp]
  rcases (S.erase p).eq_empty_or_nonempty with he|he
  · have h₁ : Real.log p ≤ height S :=
      single_le_sum (fun q h => Real.log_nonneg (by exact_mod_cast hs q h)) hp
    simp only [he,powerset_empty,sum_singleton,w,prod_empty,one_mul]
    exact ⟨Real.log_nonneg (by exact_mod_cast hs p hp),h₁.trans hu⟩
  rw [sign_zero he,zero_mul]
  exact ⟨le_rfl,h₀⟩

def pool (Z M : ℕ) := (primes M).filter fun p => Z < p
def factors (n Z i : ℕ) := (pool Z (8*n+1)).filter fun p => p ∣ Sift.residual n i
def scale (n : ℕ) := Real.log ((8*n+1:ℕ):ℝ)
def score (n Z i : ℕ) := test (factors n Z i) (scale n)

theorem mem_pool : p ∈ pool Z M ↔ p.Prime ∧ p%4=3 ∧ p ≤ M ∧ Z < p := by
  simp only [pool,mem_filter,mem_primes,and_assoc]

theorem factors_pos (n Z i p : ℕ) (hp : p ∈ factors n Z i) : 0 < p :=
  (mem_pool.mp (mem_filter.mp hp).1).1.pos

theorem residual_le (n i : ℕ) : Sift.residual n i ≤ 8*n+1 := by
  unfold Sift.residual; omega

theorem factors_le (n Z i : ℕ) : height (factors n Z i) ≤ scale n := by
  have hs : factors n Z i ⊆ reds (Sift.residual n i) := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨ht,hr,_⟩ := mem_pool.mp hp
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨ht,hd,(res_pos n i).ne'⟩,hr⟩
  exact (height_le (fun p h => (Nat.mem_primeFactors.mp (mem_filter.mp h).1).1.pos) hs).trans
    ((reds_log (res_pos n i)).trans (Real.log_le_log (by exact_mod_cast res_pos n i)
      (by exact_mod_cast residual_le n i)))

theorem score_bounds (n Z i : ℕ) : 0 ≤ score n Z i ∧ score n Z i ≤ scale n :=
  test_bounds (factors_pos n Z i) (factors_le n Z i)


theorem factors_many (hn : (2*H)^4 ≤ n) (hi : i ∈ live n Z H)
    (hf : ¬∃ y, P n (point n i) y) : 2 ≤ (factors n Z i).card := by
  let R := Sift.residual n i
  have hr : 0 < R := res_pos n i
  obtain ⟨k,he,hb⟩ := sf_spec hr
  have h₁ := card_pos.mpr (reds_nonempty hn (live_spec.mp hi).1 he hb hf)
  have h₂ := reds_even hb (squarefree_residue he).2
  have hs : reds (sf R) ⊆ factors n Z i := by
    intro p hp
    obtain ⟨ht,hm⟩ := mem_filter.mp hp
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp ht
    have h := hd.trans (sf_dvd hr)
    exact mem_filter.mpr ⟨mem_pool.mpr ⟨hpr,hm,(Nat.le_of_dvd hr h).trans (residual_le n i),
      (red_hit hn hi (sf_dvd hr) hp).1⟩,h⟩
  exact le_trans (by omega : 2 ≤ (reds (sf R)).card) (card_le_card hs)

theorem score_miss (hn : (2*H)^4 ≤ n) (hi : i ∈ live n Z H)
    (hf : ¬∃ y, P n (point n i) y) : score n Z i = 0 :=
  test_zero (factors_pos n Z i) (factors_le n Z i) (factors_many hn hi hf)

theorem mask_score (hn : (2*H)^4 ≤ n) (hi : i < H)
    (hf : ¬∃ y, P n (point n i) y) : mask n Z i * score n Z i ≤ 0 := by
  by_cases h : i ∈ live n Z H
  · rw [score_miss hn h hf,mul_zero]
  rw [live_spec,not_and] at h
  specialize h hi
  push Not at h
  obtain ⟨p,hp,hb⟩ := h
  apply mul_nonpos_of_nonpos_of_nonneg _ (score_bounds ..).1
  apply sub_nonpos.mpr
  apply le_trans _ (single_le_sum (s:=primes Z) (f:=fun q => I n q (point n i))
    (fun q _ => I_nn ..) hp)
  rw [I,if_pos hb]

end
end RedLog


end A262954
