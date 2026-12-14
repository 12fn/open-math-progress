import R5e
open OMA.S_oeis_a262954
namespace A262954
namespace LiveSum
open Finset Sift SplitSieve
open Straight hiding pool scale
open RedLog (mu pool mem_pool pool_sub factors negRate rate)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M D : ℕ} {A B S T d e : Finset ℕ}
open Moments (ordered initials initials_mem separate)
variable {R : Finset (Finset ℕ)} {L : ℝ}

theorem factor_limit (hz : 1 < Z) (hu : M ≤ Z^K) (hh : 0 < M)
    (hs : S ⊆ pool Z M) (hd : ∀ p ∈ S, p ∣ M) : S.card ≤ K :=
  card_bound hz hu hs (d:=S) (sec_mem.mpr ⟨Subset.refl _,
    Nat.le_of_dvd hh ((PairCut.prod_dvd_iff hs).mpr hd)⟩)

theorem few (hz : 1 < Z) (hu : 8*n+1 ≤ Z^K) (i : ℕ) :
    (factors n Z i).card ≤ K := by
  have hs : factors n Z i ⊆ pool Z (8*n+1) := filter_subset ..
  have he : modulus (factors n Z i) ∣ Sift.residual n i :=
    (PairCut.prod_dvd_iff hs).mpr (fun _ h => (mem_filter.mp h).2)
  exact card_bound hz hu hs (sec_mem.mpr ⟨Subset.refl _,
    (Nat.le_of_dvd (res_pos n i) he).trans (RedLog.residual_le ..)⟩)

theorem count_few (hz : 1 < Z) (hu : 8*n+1 ≤ Z^K) (hs : S ⊆ pool Z (8*n+1))
    (X m p i : ℕ) :
    #{d ∈ prev S X m p | modulus d ∣ Sift.residual n i} ≤ 2^K := by
  apply le_trans (b:=(factors n Z i).powerset.card)
  · apply card_le_card
    intro d hd
    obtain ⟨hd,he⟩ := mem_filter.mp hd
    have ht := (row_mem.mp hd).1.trans ((filter_subset ..).trans hs)
    exact mem_powerset.mpr (fun q hq => mem_filter.mpr
      ⟨ht hq,(PairCut.prod_dvd_iff ht).mp he q hq⟩)
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) (few hz hu i)

theorem count_seen (hn : (2*H)^4 ≤ n) (hp : p ∈ pool Z M) :
    ∑ i ∈ range H, Moments.seen n i p ≤ (H:ℝ)*rate n p + 2 := by
  obtain ⟨h₁,h₂,_,_⟩ := mem_pool.mp hp
  have he := (Rat.cast_le (K:=ℝ)).mpr (Centered.count_block (n:=n) (H:=H) (a:=phase n)
    (by omega : p%2 = 1))
  push_cast at he
  have hh : (∑ i ∈ range H, Moments.seen n i p) =
      (#{i ∈ range H | (phase n+2*i)%p ∈ blocked n p}:ℝ) := by
    rw [← sum_boole]
    refine sum_congr rfl fun i hi => ?_
    simp only [Moments.seen,← block_iff h₁.pos (phase_spec hn (mem_range.mp hi)).1,point]
  rw [hh,rate,← mul_div_assoc,mul_comm (H:ℝ),mul_div_assoc]
  linarith only [(abs_le.mp he).2,
    show ((blocked n p).card:ℝ) ≤ 2 by exact_mod_cast bad_roots h₁ h₂ n]


theorem single_cost (hn : (2*H)^4 ≤ n) (hp : p ∈ pool Z M) :
    ∑ i ∈ live n Z H, |rate n p - Moments.seen n i p| ≤ 4*((H:ℝ)/p)+2 := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg
    (show live n Z H ⊆ range H from filter_subset ..) (fun _ _ _ => abs_nonneg _))
  apply le_trans (b:=∑ i ∈ range H, (rate n p + Moments.seen n i p))
  · refine sum_le_sum fun i _ => (abs_sub ..).trans ?_
    have hh : 0 ≤ Moments.seen n i p := by unfold Moments.seen; split <;> norm_num
    rw [abs_of_nonneg hh,abs_of_nonneg (Moments.rate_pos ..)]
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  obtain ⟨ha,hb,_,_⟩ := mem_pool.mp hp
  have ht : ((blocked n p).card:ℝ) ≤ 2 := by exact_mod_cast bad_roots ha hb n
  have hu : (H:ℝ)*rate n p ≤ 2*((H:ℝ)/p) := by
    rw [rate,← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by rw [mul_comm]; gcongr) (by positivity)
  linarith only [count_seen hn hp,hu]

theorem column_cost (g : Setup n H Z K) (hs : S ⊆ pool Z (8*n+1)) (hp : p ∈ S)
    (X m : ℕ) :
    |column n X m p S (live n Z H)| ≤ (2:ℝ)^K * (4*((H:ℝ)/p)+2) := by
  rw [cond_formula]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans _ (mul_le_mul_of_nonneg_left (single_cost g.fits (hs hp)) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count_few g.fine.1 g.upper hs X m p i)
    (abs_nonneg _)

theorem sparse_cost (g : Setup n H Z K) (hs : S ⊆ pool Z (8*n+1)) (ht : T ⊆ S)
    (hh : Z ≤ H) (X m : ℕ) :
    |∑ p ∈ T, column n X m p S (live n Z H)| ≤ T.card * ((2:ℝ)^K * (6*(H:ℝ)/Z)) := by
  apply le_trans (abs_sum_le_sum_abs ..)
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => (column_cost g hs (ht hp) X m).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hz : 0 < Z := by have := g.fine.1; omega
  have hl : (Z:ℝ) ≤ p := by exact_mod_cast (mem_pool.mp (hs (ht hp))).2.2.2.le
  have h₁ : (H:ℝ)/p ≤ (H:ℝ)/Z := by gcongr
  have h₂ := (one_le_div (by positivity : (0:ℝ)<Z)).mpr (by exact_mod_cast hh : (Z:ℝ) ≤ H)
  rw [mul_div_assoc]
  linarith


def good (n : ℕ) (S : Finset ℕ) := S.filter fun p => ¬p ∣ 8*n+1

theorem sing_card (hs : S ⊆ pool Z (8*n+1)) (hz : 1 < Z)
    (hu : 8*n+1 ≤ Z^K) : (S \ good n S).card ≤ K := by
  apply factor_limit hz hu (by omega) (sdiff_subset.trans hs)
  intro p hp
  obtain ⟨hp,he⟩ := mem_sdiff.mp hp
  by_contra hh
  exact he (mem_filter.mpr ⟨hp,hh⟩)

def singularBound (Z H K : ℕ) : ℝ := (K:ℝ) * (2^K * (6*(H:ℝ)/Z))

theorem regular_error (g : Setup n H Z K) (hs : S ⊆ pool Z (8*n+1))
    (hh : Z ≤ H) (X m k : ℕ) :
    (-1:ℝ)^k * ∑ p ∈ S, column n X m p S (live n Z H) ≤
      (-1:ℝ)^k * ∑ p ∈ good n S, column n X m p S (live n Z H) + singularBound Z H K := by
  rw [← sub_le_iff_le_add',← mul_sub,← sum_sdiff_eq_sub (show good n S ⊆ S from filter_subset ..)]
  apply le_trans (le_abs_self _)
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact (sparse_cost g hs sdiff_subset hh X m).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast sing_card hs g.fine.1 g.upper) (by positivity))

def saving (K : ℕ) := RedCut.floorWeight K / (4*reserve K)

theorem saving_pos (hk : 0 < K) : 0 < saving K :=
  div_pos (RedCut.floor_pos hk) (mul_pos (by norm_num) (reserve_pos hk))

theorem regular_gap (g : Setup n H Z K) (hz : 3 ≤ Z) (hh : Z ≤ H)
    (hl : singularBound Z H K ≤ (live n Z H).card * saving K)
    (hs : RedCut.Covers n Z S) (hx : 0 < X) (hu : X ≤ 8*n+1)
    (he : (8*n+1)/(Z+1) ≤ X) (hf : ¬GoalAt n) :
    ∃ k ∈ Icc 1 K, ∃ B ⊆ S, ∃ m < k, m+1+B.card=k ∧
      (live n Z H).card * saving K ≤
        (-1:ℝ)^k * ∑ p ∈ good n (heads S B), column n (X/modulus B) m p
          (heads S B) (live n Z H) := by
  obtain ⟨k,hk,B,hB,m,hm,hc,ht⟩ := column_gap g hz hs hx hu he hf
  have hb : heads S B ⊆ pool Z (8*n+1) := (filter_subset ..).trans hs.2
  have hr := reserve_pos g.pos
  rw [mul_comm (reserve K),← div_le_iff₀ hr] at ht
  have hq := ht
  have h₂ : due H Z K n / reserve K = 2*((live n Z H).card * saving K) := by
    rw [due,saving]; ring
  rw [h₂] at hq
  exact ⟨k,hk,B,hB,m,hm,hc,by
    linarith only [hq.trans (regular_error g hb hh (X/modulus B) m k),hl]⟩

end
end LiveSum


end A262954
