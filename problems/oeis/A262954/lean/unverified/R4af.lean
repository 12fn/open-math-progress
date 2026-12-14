import R4ae
open OMA.S_oeis_a262954
namespace A262954
namespace PairCut
open RedCut
open RedLog
open Finset Sift
open SplitSieve hiding scale
open Straight hiding pool scale
open scoped Classical
noncomputable section
variable {n N H m i r p q K X Y Z M b : ℕ} {S T d b' : Finset ℕ} {u v t : ℝ} {a : ℕ → ℝ}
open Local Bilinear LowFreq
open scoped ComplexConjugate
variable {x y b₁ b₂ c l h j W A L : ℕ}

theorem rate_sum (g : RedLog.Range n Z H 17) :
    ∑ p ∈ pool Z (8*n+1), rate n p ≤ 96 := by
  let M := 8*n+1
  have hl := g.fine.2.1
  have hw := log_first (by unfold M; omega : 0 < M)
    (red_valid (Subset.refl (pool Z M)) n)
  have hz := g.fine.1
  have hp : 0 < (Z:ℝ) := by exact_mod_cast (show 0 < Z by omega)
  have ht : (∑ p ∈ pool Z M, rate n p)*Real.log Z ≤ 4*(Real.log M+7) := by
    rw [sum_mul]
    apply le_trans _ hw
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (pool_sub Z M) (fun p h _ =>
      mul_nonneg (abs_nonneg _) (Real.log_nonneg (by exact_mod_cast ps_pos p h))))
    refine sum_le_sum fun p h => ?_
    have hr : 0 ≤ rate n p := by unfold rate; positivity
    rw [RedLog.restrict,if_pos h,negRate,abs_neg,abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log hp (by exact_mod_cast (mem_pool.mp h).2.2.2.le)) hr
  have he := log_bound (by omega) g.upper
  norm_num only [Nat.cast_ofNat] at he
  apply le_of_mul_le_mul_right _ (show 0 < Real.log Z by linarith)
  unfold M at ht
  linarith only [ht,he,hl]

theorem predicted_upper (g : RedLog.Range n Z H 17) : predicted n Z ≤ 97 := by
  have hh : (∑ p ∈ pool Z (8*n+1), negRate n p *
      part ((pool Z (8*n+1)).erase p) (negRate n) (scale n-Real.log p)) ≥
      -(∑ p ∈ pool Z (8*n+1), rate n p) := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun p hp => ?_
    have ht := Real.log_nonneg (by exact_mod_cast (mem_pool.mp hp).1.pos : (1:ℝ) ≤ p)
    rw [negRate,neg_mul]
    exact neg_le_neg (mul_le_of_le_one_right (by unfold rate; positivity)
      (part_upper g.pos g.fine (by omega) g.upper (erase_subset ..) (sub_le_self _ ht) n))
  have hu := part_upper g.pos g.fine (by omega) g.upper (Subset.refl _) (le_refl (scale n)) n
  rw [predicted,marked_eq]
  linarith only [hu,hh,rate_sum g]

theorem delta_abs (g : RedLog.Range n Z H 17) (i : ℕ) : |delta n Z i| ≤ 97 := by
  have hu := (floor_pos g.pos).trans_le (predicted_lower g)
  rw [delta,abs_le,checkCount]
  split <;> constructor <;> linarith only [hu,predicted_upper g]


theorem pair_card (g : RedLog.Range n Z H K) (hd : d ∈ pairSet n Z) :
    d.card ≤ K := by
  obtain ⟨hs,hu,_⟩ := pair_mem.mp hd
  have he : Z^d.card ≤ modulus d := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun p h => (mem_pool.mp (hs h)).2.2.2.le
  exact (Nat.pow_le_pow_iff_right g.fine.1).mp (he.trans (hu.trans g.upper))

def raw (n m r Z i : ℕ) :=
  ∑ d ∈ pairSet n Z, ((1-(d.card:ℝ)):ℂ)*packet n m r (modulus d) i

theorem raw_eq (g : RedLog.Range n Z H K) (hm : smooth Z m) (hi : r+m*i < H) :
    raw n m r Z i = (delta n Z (r+m*i):ℂ) := by
  rw [delta_eq g.fine.1,Complex.ofReal_sum,raw]
  refine sum_congr rfl fun d hd => ?_
  have hs := support_ps (mem_filter.mp hd).1
  rw [packet_eq g.fine.1 hm (mod_rough hs) (mod_val hs),term,Complex.ofReal_mul]
  simp only [block_iff (mod_val hs) (phase_spec g.fits hi).1,atDiv,gauss]
  split <;> simp

def waveSum (U : ℕ → Finset ℕ) (n Z m r W A q : ℕ) : ℂ :=
  ∑ d ∈ pairSet n Z, ((1-(d.card:ℝ)):ℂ)*blockSum U n m r W A q (modulus d)

theorem wave_row (g : RedLog.Range n Z H 17) (hm : smooth Z m)
    (hr : r < m) (hw : 0 < W) (ha : A+q*W = len m H r) :
    ‖(row H m r (delta n Z):ℂ) - waveSum nonzero n Z m r W A q‖ ≤
      q*(W:ℝ)*97 := by
  have he : ∑ i ∈ range (len m H r), raw n m r Z i = (row H m r (delta n Z):ℂ) := by
    change _ = ((∑ i ∈ line H m r, delta n Z i : ℝ):ℂ)
    rw [← line_sum hr,Complex.ofReal_sum]
    exact sum_congr rfl fun i hi => raw_eq g hm ((len_spec hr).mp (mem_range.mp hi))
  have ht : smear W A q (raw n m r Z) 0 = waveSum nonzero n Z m r W A q := by
    unfold raw waveSum
    rw [smear_sum]
    exact sum_congr rfl fun d _ => by rw [smear_mul,apply_packet]
  rw [← he,← ht,← Nat.cast_mul,show q*W = len m H r - A by omega]
  refine smear_error hw (fun i hi => ?_) (by omega)
  rw [raw_eq g hm ((len_spec hr).mp hi),Complex.norm_real,Real.norm_eq_abs]
  exact delta_abs g _

end
end PairCut


end A262954
