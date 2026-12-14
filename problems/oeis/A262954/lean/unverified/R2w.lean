import R2v
open OMA.S_oeis_a262954
namespace A262954

namespace Moment
open Finset
noncomputable section
open scoped Classical

def levels := Icc 512 400000000
def pile (K : ℕ) (S : Finset ℕ) (i : ℕ) := {q ∈ S | Nat.log K (height q)=i}

theorem level_mem {K q : ℕ} (hk : 2 ≤ K) (hl : K^2048 ≤ q) (hu : q ≤ K^400000000) :
    Nat.log K (height q) ∈ levels := by
  have hq : 0 < q := lt_of_lt_of_le (by positivity) hl
  have hd := Nat.le_of_dvd (pow_pos (height_spec hq).1 4) (height_spec hq).2
  have he : K^512 ≤ height q := by
    by_contra! h
    have h' := Nat.pow_lt_pow_left h (by decide : 4 ≠ 0)
    rw [← pow_mul] at h'
    exact h'.not_ge (hl.trans hd)
  have hh : height q ≤ q := height_le hq hq (dvd_pow_self _ (by decide))
  exact mem_Icc.mpr ⟨Nat.le_log_of_pow_le hk he,(Nat.log_mono_right (hh.trans hu)).trans_eq
    (Nat.log_pow hk _)⟩

theorem pile_bounds {K i q : ℕ} {S : Finset ℕ} (hk : 2 ≤ K)
    (hs : ∀ q ∈ S, K^2048 ≤ q ∧ q ≤ K^400000000) (hq : q ∈ pile K S i) :
    q ∈ Icc 1 (K^tier i) ∧ K^i ≤ height q ∧ height q ≤ K^(i+1) := by
  obtain ⟨h,h'⟩ := mem_filter.mp hq
  have hp : 0 < q := lt_of_lt_of_le (by positivity) (hs _ h).1
  have h₀ := height_spec hp
  subst i
  have hh := (Nat.lt_pow_succ_log_self hk (height q)).le
  refine ⟨mem_Icc.mpr ⟨hp,?_⟩,Nat.pow_log_le_self _ h₀.1.ne',hh⟩
  have he := (Nat.le_of_dvd (pow_pos h₀.1 4) h₀.2).trans (Nat.pow_le_pow_left hh 4)
  rw [← pow_mul,mul_comm _ 4] at he
  unfold tier
  rcases le_total (4*(Nat.log K (height q)+1)) 400000000 with h₁|h₁
  · rwa [min_eq_left h₁]
  · rw [min_eq_right h₁]
    exact (hs _ h).2

theorem levels_card {K : ℕ} (hk : 400000001 ≤ K) : levels.card ≤ K := by
  rw [levels,Nat.card_Icc]
  omega

theorem multi_rare {K H N : ℕ} {S : Finset ℕ}
    (hk : 400000001 ≤ K) (hx : taxOK K) (hn : K^4400000000 ≤ N)
    (hh : K^400000000 ≤ H)
    (hs : ∀ q ∈ S, K^2048 ≤ q ∧ q ≤ K^400000000) :
    ∃ W : Finset ℕ, K^379999999*W.card ≤ N ∧
      ∀ n ∈ range N, n ∉ W → |band H S n| ≤ (H:ℝ)/K^4 := by
  let W (i : ℕ) := {n ∈ range N | (H:ℝ)/K^5 ≤ |band H (pile K S i) n|}
  have hk' : 2 ≤ K := by omega
  have hp : 0 < H := lt_of_lt_of_le (by positivity) hh
  have hb (i : ℕ) (hi : i ∈ levels) : K^380000000*(W i).card ≤ N := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
    apply band_rare (S:=pile K S i) hk' hx hn hp h₁ h₂
    · exact fun _ h => (pile_bounds hk' hs h).1
    · exact fun _ h => (hs _ (mem_filter.mp h).1).2.trans hh
    · exact fun _ h => (pile_bounds hk' hs h).2
    · exact filter_subset ..
    · exact fun _ h => (mem_filter.mp h).2
  refine ⟨levels.biUnion W,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < K)
    rw [← mul_assoc,← pow_succ']
    apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
    rw [mul_sum]
    apply (sum_le_sum hb).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (levels_card hk)
  intro n hn he
  rw [mem_biUnion] at he
  have hb' (i : ℕ) (hi : i ∈ levels) : |band H (pile K S i) n| ≤ (H:ℝ)/K^5 :=
    le_of_not_ge fun h => he ⟨i,hi,mem_filter.mpr ⟨hn,h⟩⟩
  have hsum : ∑ i ∈ levels, band H (pile K S i) n = band H S n :=
    sum_fiberwise_of_maps_to (g:=fun q => Nat.log K (height q))
      (fun q h => level_mem hk' (hs q h).1 (hs q h).2) (fun q => mass H q n)
  rw [← hsum]
  apply ((abs_sum_le_sum_abs ..).trans (sum_le_sum hb')).trans
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right
    (show (levels.card:ℝ) ≤ K by exact_mod_cast levels_card hk) (by positivity))
  apply le_of_eq
  field_simp


theorem unweight_one {n H q : ℕ} (hn : 2*H^4 ≤ n) (hh : 0 < H) (hq : 0 < q) :
    |(∑ x ∈ range H, Arc.segment n q x)-mass H q n * Arc.series (8*n).sqrt|
      ≤ 2*(q:ℝ)/H := by
  rw [mass,sum_mul,← sum_sub_distrib]
  apply le_trans (b := (H:ℝ) * (2*(q:ℝ)/H^2))
  · apply Local.abs_range
    intro i hi
    rw [Arc.segment,← mul_sub,abs_mul,abs_sub_comm]
    have hd : H^2 ≤ Arc.cut n i := by
      have := Nat.pow_le_pow_left hi.le 4
      rw [Arc.cut,Nat.le_sqrt',← pow_mul,show 2*2=4 by decide]
      omega
    have hd' : Arc.cut n i / q ≤ (8*n).sqrt := (Nat.div_le_self ..).trans
      (Nat.sqrt_le_sqrt (by omega : 8*(n-i^4) ≤ 8*n))
    apply le_trans (mul_le_mul (Arc.trace_abs _ _ _) (Arc.series_diff hd') (abs_nonneg _) zero_le_one)
    rw [one_mul,div_le_div_iff₀ (by positivity) (by positivity)]
    have h : (H:ℝ)^2 < q * (↑(Arc.cut n i / q:ℕ) + (1:ℝ)) := by
      exact_mod_cast hd.trans_lt (Nat.lt_mul_div_succ _ hq)
    linarith
  · exact le_of_eq (by field_simp)

theorem unweight {n H R : ℕ} {S : Finset ℕ} (hn : 2*H^4 ≤ n) (hh : 0 < H)
    (hs : S ⊆ Icc 1 R) :
    |Arc.part H n S - band H S n * Arc.series (8*n).sqrt| ≤ 2*(R:ℝ)^2/H := by
  rw [Arc.part,band,sum_mul,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans (b:=∑ _q ∈ S, 2*(R:ℝ)/H)
  · apply sum_le_sum
    intro q hq
    obtain ⟨hl,hu⟩ := mem_Icc.mp (hs hq)
    apply (unweight_one hn hh hl).trans
    gcongr
  rw [sum_const,nsmul_eq_mul,show 2*(R:ℝ)^2/H = R*(2*(R:ℝ)/H) by ring]
  have hc : S.card ≤ R := by simpa using card_le_card hs
  gcongr

theorem unweight_small {n H K : ℕ} {S : Finset ℕ} (hk : 2 ≤ K) (hh : H=K^1000000000)
    (hn : 2*H^4 ≤ n) (hs : S ⊆ Icc 1 (K^400000000)) (hb : |band H S n| ≤ (H:ℝ)/K^4) :
    |Arc.part H n S| ≤ 3*(H:ℝ)/K^4 := by
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have h₀ : 0 < H := by rw [hh]; positivity
  have h₁ := unweight hn h₀ hs
  have h₂ := mul_le_mul hb (Arc.series_abs (8*n).sqrt) (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h₂
  have h₃ : 2*(↑(K^400000000):ℝ)^2/H ≤ (H:ℝ)/K^4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),hh]
    push_cast
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ K by exact_mod_cast hk)
       (sq_nonneg _)) (by positivity))
    rw [← pow_mul,← pow_succ',← pow_add,← pow_add]
    exact pow_le_pow_right₀ hk' (by decide)
  rw [abs_le] at h₁ h₂ ⊢
  rw [mul_div_assoc]
  constructor <;> linarith

end
end Moment
end A262954
