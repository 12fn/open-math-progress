import ScaleBounds
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
structure Envelope (c n T : ℕ) where
  lo : ℕ → ℝ
  hi : ℕ → ℝ
  bounds : ∀ j, 7^j ≤ 2*T →
    within (reducedCoeff c n) (start T (7^j)) (2*T/7^j) (lo j) (hi j)

def Envelope.edge (b : Envelope c n T) (j : ℕ) :=
  if 0 ≤ (-1:ℝ)^j then lowerScale T (7^j) (b.lo j) else upperScale T (7^j) (b.hi j)

def Envelope.floor (b : Envelope c n T) :=
  seven n c 1 (Nat.log 7 (2*T)) b.edge

theorem Envelope.sign (b : Envelope c n T) (ht : 0<T) (hr : R≤T^2)
    (hj : 7^j ≤ 2*T) (m : ℕ) :
    (-1:ℝ)^j*b.edge j ≤ (-1:ℝ)^j*atScale c n T m R j := by
  have h := bound_scale ht hr hj m (b.bounds j hj)
  rw [Envelope.edge]
  split
  · exact mul_le_mul_of_nonneg_left h.1 (by assumption)
  exact mul_le_mul_of_nonpos_left h.2 (by linarith)

theorem Envelope.bound (b : Envelope c n T) (g : Data n H T) (hi : i<H) (m : ℕ) :
    b.floor ≤ (avg c n H T m i).re := by
  have ht := g.pos
  have hr : res n i ≤ T^2 := by unfold res;have := g.upper;omega
  rw [whole_eq_avg g hi,extract (Nat.lt_pow_succ_log_self (by decide : 1<7) (2*T)) c n _
    (weight_stop _ _ _),prime_local]
  change b.floor ≤ seven n c 1 _ (atScale c n T m (res n i))
  rw [Envelope.floor,seven,seven]
  apply sub_le_sub
  · have h := b.sign ht hr (by simp;omega : 7^0≤2*T) m
    rw [pow_zero,one_mul,one_mul] at h
    exact mul_le_mul_of_nonneg_left h ((by norm_num : (0:ℝ)≤1/2).trans (share_bounds ..).1)
  apply sum_le_sum
  intro j hj
  have hh : 7^(j+1) ≤ 2*T := (Nat.pow_le_pow_right (by decide : 0<7)
    (show j+1 ≤ Nat.log 7 (2*T) from mem_range.mp hj)).trans (Nat.pow_log_le_self _ (by omega))
  have h := mul_le_mul_of_nonneg_right (b.sign ht hr hh m) (ratio_pos n (j+1))
  rw [pow_succ,mul_neg_one,neg_mul,neg_mul,neg_mul,neg_mul,neg_le_neg_iff] at h
  rwa [← mul_assoc,← mul_assoc]

theorem from_envelope (hn : 40000000<n) (hf : ¬GoalAt n)
    (a : Envelope 1 n (spanT n)) (b : Envelope 2 n (spanT n)) (hu : 0≤a.floor+b.floor) :
    ∃ r<height n, locked n r ∧ measure n r (oscillatory n) ≤
      8/(↑(8*n+1:ℕ):ℝ)-length n*(a.floor+b.floor)/216 := by
  apply defeat hn hf hu
  intro i hi
  rw [model,Complex.add_re]
  exact add_le_add (a.bound (setup hn) hi _) (b.bound (setup hn) hi _)

end
end A262954.Wide
