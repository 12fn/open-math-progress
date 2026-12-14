import R4u
open OMA.S_oeis_a262954
namespace A262954
namespace RedLog
open Finset Sift SplitSieve Straight
open scoped Classical
noncomputable section
variable {n N H m i r p q K X Y Z M b : ℕ} {S T d : Finset ℕ} {u v t : ℝ} {a : ℕ → ℝ}
open Local Wave Bilinear LowFreq
open scoped ComplexConjugate
variable {x y b₁ b₂ c l h j W A L : ℕ}

def size (j : ℕ) := 2^j
def span (j : ℕ) := size j ^ 4
def bottom (j : ℕ) := (2*span j)^4

structure Ready (j : ℕ) : Prop where
  big : 20000000 ≤ j
  pow : j^17 ≤ size j
  fine : MainWeight.Fine 17 (size j)
  large : 2000000*D ≤ Real.log (size j)
  mass : B (size j) ≤ (j:ℝ)^2

theorem size_ge (j : ℕ) : j ≤ size j := (Nat.lt_two_pow_self (n:=j)).le

theorem bottom_ge (j : ℕ) : j ≤ bottom j := by
  have h : size j ≤ span j := Nat.le_self_pow (by decide : 4 ≠ 0) _
  exact (size_ge j).trans (h.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
    (Nat.le_self_pow (by decide : 4 ≠ 0) _)))

theorem size_log (j : ℕ) : Real.log (size j) ≤ (j:ℝ) := by
  rw [size,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
  exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])

theorem ready_eventually : ∃ J, ∀ j ≥ J, Ready j := by
  obtain ⟨b,hb⟩ := MainWeight.fine_eventually (by decide : 0 < 17)
  have hz : Filter.Tendsto (fun j => (size j:ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (f:=fun j : ℕ => (j:ℝ))
      (fun j => by exact_mod_cast size_ge j) tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hz
  have he := (tendsto_pow_const_div_const_pow_of_one_lt 17 (by norm_num : (1:ℝ)<2)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  apply Filter.eventually_atTop.mp
  filter_upwards [Filter.eventually_ge_atTop 20000000,Filter.eventually_ge_atTop b,he,
    hl.eventually (Filter.eventually_ge_atTop (2000000*D)),
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (Real.exp (9*C)))]
    with j hj h₁ h₂ h₃ h₄
  have hf := hb _ (h₁.trans (size_ge j))
  refine ⟨hj,?_,hf,h₃,?_⟩
  · have h : (j:ℝ)^17 / 2^j < 1 := h₂
    unfold size
    exact_mod_cast ((div_lt_one (by positivity : 0 < (2:ℝ)^j)).mp h).le
  · rw [sq]
    exact (B_logarithmic hf.1).trans
      (mul_le_mul h₄ (size_log j) ((by norm_num : (0:ℝ) ≤ 1).trans hf.2.1) (by positivity))


theorem next_bottom (j : ℕ) : bottom (j+1) = 1048576 * size j ^ 16 := by
  rw [bottom,span,size,size,pow_succ (2:ℕ) j]
  ring

theorem upper_bound (hj : Ready j) (hn : n < bottom (j+1)) : 8*n+1 ≤ size j^17 := by
  have hz : 8388608 ≤ size j := le_trans (by have := hj.big; omega) (size_ge j)
  rw [next_bottom] at hn
  rw [pow_succ']
  exact le_trans (by omega : 8*n+1 ≤ 8388608 * size j^16) (Nat.mul_le_mul_right _ hz)

theorem good_range (hj : Ready j) (hn : bottom j ≤ n) (hu : n < bottom (j+1)) :
    Range n (size j) (span j) 17 := by
  have h := hj.big
  have hz := size_ge j
  have hp : 0 < size j := by omega
  refine ⟨by decide,hj.fine,hj.large,by omega,?_,upper_bound hj hu,hn,?_⟩
  · have he : size j ≤ n := le_trans (Nat.le_self_pow (by decide : 4 ≠ 0) (size j))
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
        ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans hn))
    omega
  · rw [span,Nat.cast_pow,← Real.log_le_log_iff (by positivity) (by positivity),Real.log_exp,Real.log_pow,Nat.cast_ofNat]
    linarith only [hj.fine.2.1]

theorem scale_le (g : Range n (size j) H 17) : scale n ≤ 17*(j:ℝ) := by
  apply (log_bound (by omega) g.upper).trans
  push_cast
  exact mul_le_mul_of_nonneg_left (size_log j) (by norm_num)

theorem index_bound (hj : Ready j) : 20000*j^14 ≤ size j := by
  have hp : 20000 ≤ j^3 := le_trans (by have := hj.big; omega)
    (Nat.le_self_pow (by decide : 3 ≠ 0) j)
  exact (Nat.mul_le_mul_right (j^14) hp).trans (by rw [← pow_add]; exact hj.pow)

theorem scale_size (hj : Ready j) (g : Range n (size j) H 17) : scale n ≤ size j := by
  apply (scale_le g).trans
  have hu := (Nat.mul_le_mul (by decide : 17 ≤ 20000)
    (Nat.le_self_pow (by decide : 14 ≠ 0) j)).trans (index_bound hj)
  exact_mod_cast hu


theorem smooth_modulus (hs : S ⊆ primes Z) : smooth Z (modulus S) := by
  intro p hp hd
  have ht : p ∈ S := by
    have he : (modulus S).primeFactors = S :=
      Nat.primeFactors_prod fun _ h => (mem_primes.mp (hs h)).1
    rw [← he]
    exact Nat.mem_primeFactors.mpr ⟨hp,hd,(mod_pos hs).ne'⟩
  obtain ⟨_,hr,hl⟩ := mem_primes.mp (hs ht)
  exact ⟨hl,by omega⟩

end
end RedLog


end A262954
