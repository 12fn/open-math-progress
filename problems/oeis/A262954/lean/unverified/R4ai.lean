import R4ah
open OMA.S_oeis_a262954
namespace A262954
namespace PairCut
open RedCut
open RedLog
open Finset Sift
open SplitSieve hiding scale size price
open Straight hiding pool scale
open scoped Classical
noncomputable section
variable {n N H m i r p q K X Y Z M b : ℕ} {S T d b' : Finset ℕ} {u v t : ℝ} {a : ℕ → ℝ}
open Local Bilinear LowFreq
open scoped ComplexConjugate
variable {x y b₁ b₂ c l h j W A L : ℕ}

variable {u' : Couple} {v' : Tag}

def piece (n m r W A q b : ℕ) :=
  blockSum (fun k => band k W) n m r W A q b

theorem piece_zero (hb : 2*b ≤ W) (n m r A q : ℕ) : piece n m r W A q b = 0 := by
  simp [piece,blockSum,band_empty hb]

theorem unfold_low (n Z m r W A q : ℕ) :
    lowSum n Z m r W A q = - ∑ u ∈ couples n Z W,
      (u.2.primeFactors.card:ℂ)*piece n m r W A q (u.1*u.2) := by
  rw [lowSum,waveSum,pair_sum,couples_sum,← sum_neg_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun b hb => ?_
  rw [prod_id hb,card_insert_of_notMem (right_ne hb)]
  change _ * piece n m r W A q (p*b) = _
  split
  · push_cast; ring
  next h => rw [piece_zero (le_of_not_gt h),mul_zero,neg_zero]

def slice (n Z m r W A q : ℕ) (v : Tag) :=
  ∑ u ∈ group n Z W v, piece n m r W A q (u.1*u.2)

theorem tag_sum (g : RedLog.Range n (size j) H 17) (m r W A q : ℕ) :
    lowSum n (size j) m r W A q =
      -∑ v ∈ tags j, (v.2.2:ℂ)*slice n (size j) m r W A q v := by
  rw [unfold_low,← sum_fiberwise_of_maps_to (g:=tag) (fun _ hu => tag_mem g hu)]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  rw [slice,mul_sum]
  exact sum_congr rfl fun u hu => by rw [(tag_info hu).2.2]


def demand (j m : ℕ) : ℝ := (span j:ℝ)/m/(1000000000*(j:ℝ)^17)

theorem tag_card (j : ℕ) : (tags j).card = (17*j+1)^2*16 := by
  rw [tags,card_product,card_product,card_range,Nat.card_Icc,sq,mul_assoc]

theorem demand_le (hj : Setup j) (m : ℕ) :
    (tags j).card*(16*demand j m) ≤ 5*price j m := by
  have hp : (1:ℝ) ≤ j := by exact_mod_cast (by have := hj.ready.big; omega : 1 ≤ j)
  have hh : 0 < (j:ℝ) := by linarith
  have he := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 17*j+1)
    (by linarith : 17*(j:ℝ)+1 ≤ 18*j) 2
  have hd : 0 ≤ demand j m := by unfold demand; positivity
  rw [tag_card]
  push_cast
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (by norm_num : (0:ℝ) ≤ 16)) (by positivity : (0:ℝ) ≤ 16*demand j m))
  rw [demand,price]
  generalize h : (span j:ℝ)/m = L
  have hl : 0 ≤ L := h ▸ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  field_simp
  linarith

theorem large_slice (hj : Setup j) (g : RedLog.Range n (size j) H 17)
    (h : 5*price j m < |(lowSum n (size j) m r W A q).re|) :
    ∃ v ∈ tags j, demand j m < |(slice n (size j) m r W A q v).re| := by
  by_contra! hc
  rw [tag_sum g,Complex.neg_re,abs_neg,Complex.re_sum] at h
  apply h.not_ge
  apply le_trans _ (demand_le hj m)
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans (abs_sum_le_sum_abs ..)
  refine sum_le_sum fun v hv => ?_
  rw [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]
  have ht : v.2.2 ≤ 16 := (mem_Icc.mp (mem_product.mp (mem_product.mp hv).2).2).2
  exact mul_le_mul (by exact_mod_cast ht) (hc v hv) (abs_nonneg _) (by norm_num)


def plain (n m r W A q b : ℕ) := (1/(b:ℂ))*∑ y ∈ blocked n b,
  ∑ h ∈ band b W, component n m r W A q b y h

def plainSum (n Z m r W A q : ℕ) (v : Tag) :=
  ∑ u ∈ group n Z W v, plain n m r W A q (u.1*u.2)

theorem group_sign (hz : 1 < Z) (hu : u' ∈ group n Z W v') :
    (DivSum.chi 1 (u'.1*u'.2):ℂ) = (-1:ℂ)^(v'.2.2+1) := by
  obtain ⟨hp,hb,_⟩ := mem_couples.mp (mem_filter.mp hu).1
  have he := mu_chi hz (pair_mem.mp (pair_insert hp hb)).1
  simp only [prod_id hb,w,RedLog.mu,prod_const,card_insert_of_notMem (right_ne hb),
    (tag_info hu).2.2] at he
  exact_mod_cast he.symm

theorem plain_eq (hz : 1 < Z) (n m r W A q : ℕ) (v : Tag) :
    slice n Z m r W A q v = (-1:ℂ)^(v.2.2+1)*plainSum n Z m r W A q v := by
  rw [plainSum,mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [piece,blockSum,group_sign hz hu,plain,← mul_assoc,mul_one_div]

theorem plain_abs (hz : 1 < Z) (n m r W A q : ℕ) (v : Tag) :
    |(slice n Z m r W A q v).re| = |(plainSum n Z m r W A q v).re| := by
  rw [plain_eq hz]
  rcases Nat.even_or_odd (v.2.2+1) with he|he
  · rw [he.neg_one_pow,one_mul]
  rw [he.neg_one_pow,neg_one_mul,Complex.neg_re,abs_neg]

def FailsBound (n j : ℕ) :=
  ∃ s ⊆ primes (size j), modulus s ≤ size j^3 ∧ ∃ r < modulus s,
    ∃ v ∈ tags j, demand j (modulus s) <
      |(plainSum n (size j) (modulus s) r (box j (modulus s)) (room j (modulus s) r)
        (iter j) v).re|

theorem forced_plain (hj : Setup j) (g : RedLog.Range n (size j) (span j) 17)
    (hf : ¬GoalAt n) : FailsBound n j := by
  obtain ⟨s,hs,hm,r,hr,he⟩ := pair_peak hj g hf
  obtain ⟨v,hv,ht⟩ := large_slice hj g he
  rw [plain_abs g.fine.1] at ht
  exact ⟨s,hs,hm,r,hr,v,hv,ht⟩

end
end PairCut


end A262954
