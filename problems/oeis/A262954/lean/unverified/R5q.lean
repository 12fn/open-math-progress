import R5p
open OMA.S_oeis_a262954
namespace A262954
namespace Linear
open Finset Sift SplitSieve
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N : ℕ} {A S T d e : Finset ℕ}
variable {x y z u v w t c W : ℝ} {h : Bool}
open RedLog (pool mem_pool factors rate)
open Moments (seen)

set_option exponentiation.threshold 1024
def base (r : ℕ) := (2*r^209)^4
def step (r : ℕ) := r^100
def limit (r : ℕ) := r^737

theorem base_ge (r : ℕ) : r ≤ base r :=
  (Nat.le_self_pow (by decide : 209 ≠ 0) r).trans
    ((by omega : r^209 ≤ 2*r^209).trans (Nat.le_self_pow (by decide) _))

theorem base_lower (hn : base r ≤ n) : limit r ≤ 8*n+1 := by
  have he : limit r ≤ r^836 := by
    rcases Nat.eq_zero_or_pos r with hr|hr
    · subst r; norm_num [limit]
    exact Nat.pow_le_pow_right hr (by decide : 737 ≤ 836)
  rw [base,mul_pow,← pow_mul] at hn
  norm_num at hn
  omega

theorem base_upper (hr : 2^843 ≤ r) (hn : n < base (r+1)) :
    8*n+1 ≤ step r*limit r := by
  have hp : 0 < r := lt_of_lt_of_le (by positivity) hr
  have ht : base (r+1) ≤ 16*(2*r)^836 := by
    apply le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2
      (Nat.pow_le_pow_left (show r+1 ≤ 2*r by omega) 209)) 4)
    rw [mul_pow,← pow_mul]; norm_num
  calc
    _ ≤ 128*(2*r)^836 :=
      (show ∀ w : ℕ, n < 16*w → 8*n+1 ≤ 128*w by intros; omega) _ (hn.trans_le ht)
    _ = 2^843 * r^836 := by rw [mul_pow,← mul_assoc,show (128:ℕ) = 2^7 by decide,← pow_add]
    _ ≤ r * r^836 := Nat.mul_le_mul_right _ hr
    _ = _ := by rw [step,limit,← pow_add,← pow_succ']

theorem base_log (r : ℕ) : Real.log (limit r) = 7.37 * Real.log (step r) := by
  rw [limit,step,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow]
  push_cast; ring

theorem base_exp (hr : 0 < r) : Real.exp (2.09*Real.log (step r)) = ↑(r^209:ℕ) := by
  rw [step,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,
    show (2.09:ℝ)*(100*Real.log r) = ((209:ℕ):ℝ)*Real.log r by push_cast; ring,
    Real.exp_nat_mul,Real.exp_log (by exact_mod_cast hr)]

theorem base_ninth (hr : 0 < r) (hn : 8*n+1 ≤ step r * limit r) :
    8*n+1 ≤ step r ^ 9 := by
  rw [step,limit,← pow_add] at hn
  rw [step,← pow_mul]
  exact hn.trans (Nat.pow_le_pow_right hr (by decide))

structure Located (Y r n : ℕ) : Prop where
  ready : Ready Y (step r)
  big : 2^843 ≤ r
  fits : base r ≤ n
  below : n < base (r+1)

theorem locate : ∃ Y J, ∀ n ≥ J, ∃ r, Located Y r n := by
  obtain ⟨Y,Z,hZ⟩ := eventual
  refine ⟨Y,base (2^843+Z),fun n hn => ?_⟩
  obtain ⟨r,hr,hl,hu⟩ := greedy_step base base_ge hn
  exact ⟨r,hZ _ (le_trans (by omega : Z ≤ r) (Nat.le_self_pow (by decide : 100 ≠ 0) _)),
    by omega,hl,hu⟩


def sample (n r : ℕ) := live n (step r) (r^209)

def active (n r : ℕ) := regular n (step r) (limit r)

theorem Located.pos (h : Located Y r n) : 0 < r := (by positivity : 0 < 2^843).trans_le h.big

theorem Located.many (h : Located Y r n) : 20000 ≤ (sample n r).card :=
  live_mass n h.ready (base_exp h.pos).le

theorem Located.shape (h : Located Y r n) (hp : p ∈ active n r) :
    ∃ x, 0 < x ∧ x < p ∧ x ≠ p-x ∧ blocked n p = {x,p-x} :=
  regular_roots (by have := h.ready.giant; omega) (base_lower h.fits) hp

theorem Located.gap (h : Located Y r n) (hf : ¬GoalAt n) :
    0.0013 * (sample n r).card ≤ ∑ p ∈ active n r, gap n (step r) (r^209) p := by
  have hu := base_upper h.big h.below
  exact regular_gap h.ready hu hf h.fits (base_exp h.pos).le
    (base_log r).le (base_lower h.fits) (base_ninth h.pos hu)

theorem force : ∃ J, ∀ n ≥ J, ¬GoalAt n →
    ∃ r, base r ≤ n ∧ n < base (r+1) ∧ 20000 ≤ (sample n r).card ∧
      (∀ p ∈ active n r, ∃ x, 0 < x ∧ x < p ∧ x ≠ p-x ∧ blocked n p = {x,p-x}) ∧
      0.0013 * (sample n r).card ≤ ∑ p ∈ active n r, gap n (step r) (r^209) p := by
  obtain ⟨Y,J,hJ⟩ := locate
  refine ⟨J,fun n hn hf => ?_⟩
  obtain ⟨r,h⟩ := hJ n hn
  exact ⟨r,h.fits,h.below,h.many,fun _ => h.shape,h.gap hf⟩

end
end Linear



end A262954
