import R4z
open OMA.S_oeis_a262954
namespace A262954
namespace RedCut
open RedLog
open Finset Sift
open SplitSieve hiding scale
open Straight hiding pool scale
open scoped Classical
noncomputable section
variable {n N H m i r p q K X Y Z M b : ℕ} {S T d : Finset ℕ} {u v t : ℝ} {a : ℕ → ℝ}
open Local Bilinear LowFreq
open scoped ComplexConjugate
variable {x y b₁ b₂ c l h j W A L : ℕ}

def series (n m r : ℕ) (S : Finset ℕ) (i : ℕ) : ℂ :=
  ∑ d ∈ terms n S, (coeff n S d:ℂ)*primitiveLine n m r (modulus d) i

theorem series_eq (g : RedLog.Range n Z H K) (hs : Covers n Z S) (hm : smooth Z m)
    (hi : r+m*i < H) :
    series n m r S i = (fluct n S (r+m*i):ℂ) := by
  rw [fluct_eq hs,Complex.ofReal_sum,series]
  refine sum_congr rfl fun d hd => ?_
  rw [Complex.ofReal_mul,prod_line g.fine.1 hm g.fits hi ((terms_mem.mp hd).2.1.trans hs.2),
    mul_comm]

theorem fluct_bound (g : RedLog.Range n Z H K) (hs : Covers n Z S) (i : ℕ) :
    |fluct n S i| ≤ 1 := by
  obtain ⟨ha,hb⟩ := mean_bounds g hs
  obtain ⟨hc,hd⟩ := sieve_bounds hs i
  rw [fluct,abs_le]
  constructor <;> linarith only [ha,hb,hc,hd,floor_pos g.pos]

def sumOver (U : ℕ → Finset ℕ) (n m r W A q : ℕ) (S : Finset ℕ) : ℂ :=
  ∑ d ∈ terms n S, (coeff n S d:ℂ)*blockSum U n m r W A q (modulus d)

theorem reduce_row (g : RedLog.Range n Z H K) (hs : Covers n Z S) (hm : smooth Z m)
    (hr : r < m) (hw : 0 < W) (ha : A+q*W = len m H r) :
    ‖(row H m r (fluct n S):ℂ) - sumOver red n m r W A q S‖ ≤ q*(W:ℝ) := by
  have he : ∑ i ∈ range (len m H r), series n m r S i = (row H m r (fluct n S):ℂ) := by
    change _ = ((∑ i ∈ line H m r, fluct n S i : ℝ):ℂ)
    rw [← line_sum hr,Complex.ofReal_sum]
    exact sum_congr rfl fun i hi => series_eq g hs hm ((len_spec hr).mp (mem_range.mp hi))
  have ht : smear W A q (series n m r S) 0 = sumOver red n m r W A q S := by
    unfold series sumOver
    rw [smear_sum]
    exact sum_congr rfl fun d _ => by rw [smear_mul,smear_primitive]
  rw [← he,← ht,← Nat.cast_mul,show q*W = len m H r - A by omega,← mul_one (↑(len m H r-A):ℝ)]
  refine smear_error hw (fun i hi => ?_) (by omega)
  rw [series_eq g hs hm ((len_spec hr).mp hi),Complex.norm_real,Real.norm_eq_abs]
  exact fluct_bound g hs _


theorem sum_split (n m r W A q : ℕ) (S : Finset ℕ) :
    sumOver red n m r W A q S - sumOver (thin W) n m r W A q S =
      sumOver (tailSet W) n m r W A q S := by
  rw [sumOver,sumOver,sumOver,← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [← mul_sub,blockSum,blockSum,blockSum,← mul_sub,← sum_sub_distrib]
  congr 2
  exact sum_congr rfl fun y _ => (sum_sdiff_eq_sub (inter_subset_left :
    thin W (modulus d) ⊆ red (modulus d))).symm

theorem coeff_abs (g : RedLog.Range n Z H K) (hs : Covers n Z S) (hd : d ∈ terms n S) :
    ‖(coeff n S d:ℂ)‖ ≤ 1 := by
  obtain ⟨hl,hu⟩ := coeff_bounds g hs hd
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ((floor_pos g.pos).le.trans hl)]
  exact hu

theorem tail_bound (g : RedLog.Range n Z H K) (hs : Covers n Z S) (hw : 0 < W) (m r A q : ℕ) :
    ‖sumOver (tailSet W) n m r W A q S‖ ≤ ((8*n+1:ℕ):ℝ)^2 * (A*(1/2)^q) := by
  let M := 8*n+1
  have he (d : Finset ℕ) (hd : d ∈ terms n S) :
      ‖(coeff n S d:ℂ)*blockSum (tailSet W) n m r W A q (modulus d)‖ ≤
        M * (A*(1/2:ℝ)^q) := by
    have hv := support_sub hs hd
    have hl := g.fine.1.trans (support_lt hv)
    have hc : (blocked n (modulus d)).card ≤ M :=
      (card_le_card (filter_subset ..)).trans ((card_range _).le.trans (support_le hv))
    rw [_root_.norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (coeff_abs g hs hd)).trans
      ((tail_block hw hl n m r A q).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
        (by positivity)))
  apply le_trans ((norm_sum_le ..).trans (sum_le_sum he))
  have hm : (terms n S).card ≤ M := (card_le_card (support_sub hs)).trans (support_size ..)
  rw [sum_const,nsmul_eq_mul,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)

theorem sum_error (g : RedLog.Range n Z H K) (hs : Covers n Z S) (hm : smooth Z m)
    (hr : r < m) (hw : 0 < W) (ha : A+q*W = len m H r) :
    |row H m r (fluct n S) - (sumOver (thin W) n m r W A q S).re| ≤
      q*(W:ℝ) + ((8*n+1:ℕ):ℝ)^2*(A*(1/2)^q) := by
  have he := norm_sub_le_norm_sub_add_norm_sub (row H m r (fluct n S):ℂ)
    (sumOver red n m r W A q S) (sumOver (thin W) n m r W A q S)
  have ht := (Complex.abs_re_le_norm _).trans he
  rw [Complex.sub_re,Complex.ofReal_re,sum_split] at ht
  exact ht.trans (add_le_add (reduce_row g hs hm hr hw ha) (tail_bound g hs hw m r A q))

end
end RedCut


end A262954
