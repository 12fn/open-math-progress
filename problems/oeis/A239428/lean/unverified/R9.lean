import R8
namespace A239428.Triple
open OMA.S_oeis_a239428 A239428.Sift
open Filter Finset
open Real (log)

def order (n : ℕ) := Nat.log 2 n
def large (k : ℕ) := 256*k
def depth (k : ℕ) := 2^(k/80)

theorem order_tends : Tendsto order atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [eventually_ge_atTop (2^a)] with n hn
  exact Nat.le_log_of_pow_le (by decide : 1 < 2) hn

theorem large_tends : Tendsto large atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [eventually_ge_atTop a] with n hn
  unfold large
  omega

theorem deep_enough {k : ℕ} (hk : 1600 ≤ k) : large k ≤ depth k := by
  have hh : ∀ t : ℕ, 20 ≤ t → 20480*(t+1) ≤ 2^t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ t _ ih => rw [pow_succ];omega
  unfold large depth
  have := hh (k/80) (by omega)
  omega

theorem depth_log {k : ℕ} (hk : 1600 ≤ k) :
    (k:ℝ) ≤ 320 * log (depth k) := by
  rw [depth,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
  have hx : (k:ℝ) ≤ 160 * ((k/80:ℕ):ℝ) :=
    by exact_mod_cast (show k ≤ 160*(k/80) by omega)
  linarith only [hx,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (Nat.cast_nonneg (α := ℝ) (k/80))]

theorem depth_pow {n : ℕ} (hn : 0 < n) : depth (order n)^80 ≤ n := by
  unfold depth order
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show Nat.log 2 n / 80 * 80 ≤ Nat.log 2 n by omega)).trans
    (Nat.pow_log_le_self 2 hn.ne')

theorem disc_log (n : ℕ) : Nat.log 2 (discriminant (2*(4*n))) ≤ 3*(order n+5) := by
  have hn := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hh : 2*(2*(4*n)) ≤ 2^(order n+5) := by
    rw [show order n+5=(Nat.log 2 n).succ+4 by unfold order;omega,pow_add]
    norm_num
    omega
  have hb : discriminant (2*(4*n)) ≤ 2^(3*(order n+5)) := by
    rw [mul_comm 3, pow_mul,pow_succ,pow_two]
    unfold discriminant
    exact Nat.mul_le_mul (Nat.mul_le_mul hh (by omega)) (by omega)
  exact (Nat.log_mono_right (b := 2) hb).trans_eq (Nat.log_pow (by decide) _)

theorem radius_le {k h : ℕ} (hh : h^4 ≤ k) : h ≤ k :=
  (Nat.le_self_pow (by decide : 4 ≠ 0) h).trans hh

theorem canonical {n h : ℕ} (hk : 1600 ≤ order n) (hh : h^4 ≤ order n) :
    Settings (large (order n)) (depth (order n)) (4*n) h ∧ 2*h ≤ n ∧ n+h < 4*n := by
  have hl := radius_le hh
  have ho : order n ≤ n := Nat.log_le_self _ _
  have hp := depth_pow (by omega : 0 < n)
  have hd := deep_enough hk
  have hm := (Nat.le_self_pow (by decide : 80 ≠ 0) (depth (order n))).trans hp
  have he := disc_log n
  refine ⟨⟨?_,hd,by omega,?_,?_⟩,?_,?_⟩ <;> unfold large at * <;> omega
end A239428.Triple
