import Transfer
namespace A262954.LongLine
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l w : ℝ} {a f : ℕ → ℝ} {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open Divide (Test fieldP inP log_root prime_or top)

open Divide (works quotient survivorsP member qgap q_le qdiv measured Room observe masked
    model_le obs_bound masked_bound mask_sum off on mainOff alg seen seen_eq skip skip_le
    sumD as_terms term_small small_sumD interval Big large_H adjusted deep big_width scale_shift)
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)
set_option exponentiation.threshold 2500
set_option maxRecDepth 8000
theorem lower_line (h : Room n H p j K s) (f : branch c n (cutoff j) p) (g : works n H p r) :
    H/(↑(p^2:ℕ):ℚ)*density (blocked n) (primesTo (cutoff j)) ≤
    4*(survivorsP n H (cutoff j) p r).card :=
  Refine.lower (Subset.refl _) f.free g.1 h.long n

theorem enough (h : Room n H p j K s) (f : branch c n (cutoff j) p) (g : works n H p r) :
    32 ≤ (survivorsP n H (cutoff j) p r).card*tol s := by
  have hu : 4*2^(120*j)*(32*2^s) ≤ cutoff j^498 := by
    have hw := h.wide
    rw [fan,cutoff] at hw
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hw
    rw [cutoff,← pow_mul,show (32:ℕ)=2^5 by decide,show (4:ℕ)=2^2 by decide,← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have := Nat.lt_two_pow_self (n:=j);omega)
  have hp := f.pos
  have ht : (4:ℚ)*2^(120*j)*(32*2^s) ≤ H/(↑(p^2:ℕ):ℚ) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast (Nat.mul_le_mul_left (p^2) hu).trans h.long
  have hd := density_lower j (Straight.sieve_primes n (cutoff j))
  have he := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ H/(↑(p^2:ℕ):ℚ))
  have hl := mul_le_mul_of_nonneg_left (lower_line h f g) (by positivity : (0:ℚ) ≤ 2^(120*j))
  have hh : (32:ℚ)*2^s ≤ (survivorsP n H (cutoff j) p r).card := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ)<4*2^(120*j))
    linarith only [ht,he,hl]
  rw [tol,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact_mod_cast hh

open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)

theorem small_sum (h : Room n H p j K s) (f : branch c n (cutoff j) p)
    (g : works n H p r) (hx : X ≤ cutoff j^K)
    (hg : Flat H (cutoff j) (p^2) (4*s) (masked c n (cutoff j) X p r s) (Bands.small j)) :
    |((∑ i ∈ survivorsP n H (cutoff j) p r, masked c n (cutoff j) X p r s i:ℚ):ℝ)| ≤
      ((survivorsP n H (cutoff j) p r).card:ℝ)/8 := by
  have h₁ := Refine.flat_line (by unfold Bands.small; positivity)
    (by positivity : (0:ℚ) ≤ 2^(s+(8*(K+7)+2))) (fun i _ => masked_bound h.ready h.roof
      hx c p r s i) hg h.length h.moment n f.free g.1
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (Flex.amount_flat n h.budget) (by positivity))
  rw [← mul_assoc] at h₂
  have hv := h₂.trans (mul_le_mul_of_nonneg_right (lower_line h f g) (by positivity))
  have he := (Rat.cast_le (K:=ℝ)).mpr hv
  rw [Rat.cast_abs] at he
  apply he.trans
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℝ) (survivorsP n H (cutoff j) p r).card]

open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)
theorem panel_low' (f : branch c n Z p) (hw : works n H p r) (hc : c=1 ∨ c=2) (hn : (4*(Z*H))^4 ≤ n)
    (hu : 8*n+1 ≤ Z^K) (hz : 1 < Z) (hp : Test c n Z R (top n p) h) (hh : tol s ≤ h)
    (ha : fan K s ≤ Z) (hs : 32 ≤ (survivorsP n H Z p r).card*tol s) (hf : ¬ GoalAt n) :
    ∃ X ≤ 4*root n, 
      measured c n Z H p r X < (survivorsP n H Z p r).card*(pred c n Z X - tol s/4) := by
  by_contra! h₀
  let A := fan K s
  have h₁ := upper hc hn hu hz hp.pos (fan_pos K s) ha f hw hf
  have h₂ (k) (hk : k ∈ range A) :
      (survivorsP n H Z p r).card*(tol s/2) ≤ measured c n Z H p r (leftEnd R A k) +
        measured c n Z H p r (rightEnd (top n p) R A k) := by
    obtain ⟨_,h₃,_,h₄,h₅⟩ := hp.spec A k (mem_range.mp hk)
    apply le_trans _ (add_le_add (h₀ _ h₃) (h₀ _ h₄))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [hh,h₅]) (by positivity)
  have hh' := (sum_le_sum h₂).trans h₁
  rw [sum_const,card_range,nsmul_eq_mul] at hh'
  exact (gap_numeric hs K).not_ge hh'

theorem force (f : branch c n (cutoff j) p) (hw : works n H p r) (hn : 2 ≤ n)
    (g : Room n H p j K s) (hc : c=1 ∨ c=2)
    (hp : Test c n (cutoff j) R (top n p) h) (hh : tol s ≤ h) (hf : ¬GoalAt n) :
    ∃ X ≤ 4*root n,  ∃ m ≤ p^2*cutoff j^(4*s), Refine.extendsBy (cutoff j) (p^2) m ∧
      ∃ k < m, H/(m:ℚ)*Bands.small j <
        |∑ i ∈ line H m k, masked c n (cutoff j) X p r s i| := by
  obtain ⟨X,hx,hl⟩ := panel_low' f hw hc g.space g.roof (cutoff_le j) hp hh g.wide (enough g f hw) hf
  refine ⟨X,hx,?_⟩
  by_contra! hg
  have hv := small_sum g f hw (hx.trans ((MainWeight.root_bound hn).trans g.roof)) hg
  rw [mask_sum (MainWeight.size_of_gap (cutoff_le j) g.space) hw] at hv
  have ht : 0 < ((survivorsP n H (cutoff j) p r).card:ℝ) := by
    have := (enough g f hw)
    have h : 0 < (survivorsP n H (cutoff j) p r).card*tol s := by linarith
    exact pos_of_mul_pos_left h (tol_pos s).le
  have he := mul_lt_mul_of_pos_left hl (by positivity : (0:ℝ) < 2^s)
  have hu : (2:ℝ)^s*((survivorsP n H (cutoff j) p r).card*(tol s/4)) =
      ((survivorsP n H (cutoff j) p r).card:ℝ)/4 := by unfold tol; field_simp
  linarith only [he,hu,(abs_le.mp hv).1,ht]


open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)

theorem transfer (h : Room n H p j K s) (f : branch c n (cutoff j) p) (g : works n H p r)
    (hn : 2 ≤ n) (hc : c=1 ∨ c=2) (hp : Test c n (cutoff j) R (top n p) b)
    (hh : tol s ≤ b) (hf : ¬ GoalAt n) :
    ∃ X ≤ 4*root n, ∃ m ≤ p^2*cutoff j^(4*s), Refine.extendsBy (cutoff j) (p^2) m ∧
      ∃ k < m, works n H p r ∧ line H m k ⊆ line H (p^2) r ∧
      H/(m:ℚ)/2^(240*j+124+s) <
        |∑ i ∈ line H m k, (observe c n (cutoff j) X p i-modelQ c n (cutoff j) X)| := by
  obtain ⟨X,hx,m,hm,hs,k,hk,hv⟩ := force f g hn h hc hp hh hf
  have hl : 0 < |∑ i ∈ line H m k, masked c n (cutoff j) X p r s i| :=
    lt_of_le_of_lt (by unfold Bands.small;positivity) hv
  obtain ⟨i,hi,he⟩ := exists_ne_zero_of_sum_ne_zero (abs_pos.mp hl)
  have ha : i%p^2=r := by
    by_contra hn
    rw [masked,if_neg hn] at he
    contradiction
  have hd : p^2 ∣ m := by obtain ⟨a,_,h⟩ := hs;exact ⟨a,h⟩
  have ht : line H m k ⊆ line H (p^2) r := by
    intro l hl
    obtain ⟨hl,hq⟩ := mem_filter.mp hl
    refine mem_filter.mpr ⟨hl,?_⟩
    rw [← Nat.mod_mod_of_dvd l hd,hq,← (mem_filter.mp hi).2,Nat.mod_mod_of_dvd _ hd,ha]
  refine ⟨X,hx,m,hm,hs,k,hk,g,ht,?_⟩
  have hw (i) (hi : i ∈ line H m k) :
      masked c n (cutoff j) X p r s i =
        2^s * (observe c n (cutoff j) X p i-modelQ c n (cutoff j) X) :=
    if_pos (mem_filter.mp (ht hi)).2
  rw [sum_congr rfl hw,← mul_sum,abs_mul,abs_of_pos (by positivity : (0:ℚ)<2^s)] at hv
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℚ) ≤ 2^s)
  apply lt_of_eq_of_lt _ hv
  rw [Bands.small,pow_add]
  field_simp


end
end A262954.LongLine
