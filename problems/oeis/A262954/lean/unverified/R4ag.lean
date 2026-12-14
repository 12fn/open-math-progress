import R4af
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

def lowSum (n Z m r W A q : ℕ) := waveSum (fun b => band b W) n Z m r W A q

theorem wave_split (n Z m r W A q : ℕ) :
    waveSum nonzero n Z m r W A q - lowSum n Z m r W A q =
      waveSum (highBand W) n Z m r W A q := by
  rw [lowSum,waveSum,waveSum,waveSum,← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [← mul_sub,blockSum,blockSum,blockSum,← mul_sub,← sum_sub_distrib]
  congr 2
  exact sum_congr rfl fun y _ => (sum_sdiff_eq_sub (show band (modulus d) W ⊆ nonzero (modulus d)
    from filter_subset ..)).symm

theorem tail_wave (g : RedLog.Range n Z H 17) (hw : 0 < W) (m r A q : ℕ) :
    ‖waveSum (highBand W) n Z m r W A q‖ ≤
      ((8*n+1:ℕ):ℝ)^2 * scale n * (A*(1/2)^q) := by
  let M := 8*n+1
  have hn : (17:ℝ) ≤ scale n := by
    have ht : Real.log Z ≤ scale n := Real.log_le_log
      (by exact_mod_cast (show 0 < Z from lt_trans Nat.zero_lt_one g.fine.1))
      (by exact_mod_cast g.lower)
    linarith only [D_ge,g.large,ht]
  have hp := RedLog.scale_nn n
  have he (d : Finset ℕ) (hd : d ∈ pairSet n Z) :
      ‖((1-(d.card:ℝ)):ℂ)*blockSum (highBand W) n m r W A q (modulus d)‖ ≤
        scale n * (M * (A*(1/2:ℝ)^q)) := by
    have hv := (mem_filter.mp hd).1
    have hl := mod_val (support_ps hv)
    have hc : (blocked n (modulus d)).card ≤ M :=
      (card_le_card (filter_subset ..)).trans ((card_range _).le.trans (support_le hv))
    have hh : |1-(d.card:ℝ)| ≤ scale n := abs_le.mpr (by
      have h : (d.card:ℝ) ≤ 17 := by exact_mod_cast pair_card g hd
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) d.card])
    rw [_root_.norm_mul]
    apply mul_le_mul _ ((high_block hw hl n m r A q).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))) (norm_nonneg _) hp
    simpa using (show ‖((1-(d.card:ℝ):ℝ):ℂ)‖ ≤ scale n by rw [Complex.norm_real,Real.norm_eq_abs]; exact hh)
  apply le_trans ((norm_sum_le ..).trans (sum_le_sum he))
  have hm := (card_le_card (show pairSet n Z ⊆ RedLog.support n Z from filter_subset ..)).trans
    (support_size ..)
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hm : ((pairSet n Z).card:ℝ) ≤ M) (by positivity))
  unfold M
  ring_nf
  exact le_rfl

theorem pair_decay (hj : Ready j) (g : Range n (size j) H 17) :
    ((8*n+1:ℕ):ℝ)^2 * scale n * (1/2)^iter j ≤ 1/(20000*(j:ℝ)^15) := by
  have hz : 0 < (size j:ℝ) := by unfold size; positivity
  have hj' : 0 < j := by have := hj.big; omega
  have hh : ((8*n+1:ℕ):ℝ)^2 * scale n ≤ (size j:ℝ)^35 := by
    apply (mul_le_mul (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast g.upper : ((8*n+1:ℕ):ℝ) ≤ (size j:ℝ)^17) 2)
      (scale_size hj g) (RedLog.scale_nn n) (by positivity)).trans
    rw [← pow_mul]
    exact (pow_succ _ 34).ge
  apply le_trans (mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ (1/2)^iter j))
  have ht : (2:ℝ)^iter j = (size j:ℝ)^35 * (size j:ℝ)^29 := by
    rw [← pow_add,RedLog.size,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,iter,mul_comm 64]
  rw [div_pow,one_pow,ht,← mul_div_assoc,mul_div_mul_left _ _ (by positivity)]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  have he : 20000*j^15 ≤ size j^2 := by
    rw [pow_succ j 14,← mul_assoc,sq]
    exact Nat.mul_le_mul (index_bound hj) (size_ge j)
  exact_mod_cast he.trans (Nat.pow_le_pow_right (by have := hj.fine.1; omega : 0 < size j) (by decide : 2 ≤ 29))
theorem box_price_pair (hj : Setup j) (hp : 0 < m) : iter j*(box j m:ℝ)*97 ≤ 4*price j m := by
  have ht : (15520000:ℝ) ≤ j := by exact_mod_cast (show 15520000 ≤ j by have := hj.ready.big; omega)
  have hh : (0:ℝ) < j := by linarith
  have hb : (box j m:ℝ)*((m:ℝ)*j^17) ≤ span j := by exact_mod_cast box_upper j m
  rw [price,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity),iter]
  push_cast
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4))
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 4*(box j m:ℝ)*m*j^16) |>.trans_eq
      (by ring))


def pairLow (n j m r : ℕ) :=
  lowSum n (size j) m r (box j m) (room j m r) (iter j)

theorem pair_error (hj : Setup j) (g : RedLog.Range n (size j) (span j) 17)
    (hs : smooth (size j) m) (hr : r < m) (hm : m ≤ size j^3) :
    |row (span j) m r (delta n (size j)) - (pairLow n j m r).re| ≤ 5*price j m := by
  let W := RedLog.box j m
  let A := room j m r
  have hw := box_pos hj.ready hm (by omega)
  have he := norm_sub_le_norm_sub_add_norm_sub (row (span j) m r (delta n (size j)):ℂ)
    (waveSum nonzero n (size j) m r W A (iter j)) (pairLow n j m r)
  have ht := (Complex.abs_re_le_norm _).trans he
  rw [Complex.sub_re,Complex.ofReal_re,pairLow,wave_split] at ht
  rw [show 5*price j m = 4*price j m + price j m by ring]
  apply ht.trans
  refine add_le_add ((wave_row g hs hr hw (room_eq hj.ready hr)).trans
    (box_price_pair hj (by omega))) ((tail_wave g hw m r A (iter j)).trans ?_)
  rw [mul_comm (A:ℝ),← mul_assoc]
  exact (mul_le_mul (pair_decay hj.ready g) (room_le hr hm) (by positivity) (by positivity)).trans_eq
    (by unfold price; ring)

theorem pair_peak (hj : Setup j) (g : RedLog.Range n (size j) (span j) 17) (hf : ¬GoalAt n) :
    ∃ s ⊆ primes (size j), modulus s ≤ size j^3 ∧ ∃ r < modulus s,
      5*price j (modulus s) < |(pairLow n j (modulus s) r).re| := by
  obtain ⟨s,hs,hm,r,hr,he⟩ := pair_row hj g hf
  refine ⟨s,hs,hm,r,hr,?_⟩
  have ht := (abs_sub_abs_le_abs_sub ..).trans (pair_error hj g (smooth_modulus hs) hr hm)
  linarith only [ht,he]

end
end PairCut


end A262954
