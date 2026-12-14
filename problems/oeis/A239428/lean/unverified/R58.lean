import R57
namespace A239428.Grid
open A239428.Sift
open Triple (order depth large base)
open Real (log)
open Finset

noncomputable def err3 (N : ℕ) := Triple.error (large (order N)) (depth (order N)) (4*N)
noncomputable def err4 (N : ℕ) := Four.error (large (order N)) (depth (order N)) (4*N)

theorem overlap {N h : ℕ} {R : Finset ℕ} {c : Color} {i j : Cell}
    (hk : 1600 ≤ order N) (hi : i.1+i.2 ≤ 2*N) (hj : j.1+j.2 ≤ 2*N) :
    let w : ℝ := (cloud N h R c i ∩ cloud N h R c j).card
    (i ≠ j → w ≤ 2*err3 N) ∧ (i.1 ≠ j.1 → i.2 ≠ j.2 → w ≤ 2*err4 N) := by
  intro w
  let K := large (order N)
  let Y := depth (order N)
  let S := cloud N h R c i ∩ cloud N h R c j
  have hn : 0 < N := by have : order N ≤ N := Nat.log_le_self _ _;omega
  have hK : 8 ≤ K := by unfold K large;omega
  have hy : K ≤ Y := Triple.deep_enough hk
  have hx : Y^80 ≤ 8*N := (Triple.depth_pow hn).trans (by omega)
  have hp : allowed N i j ⊆ primes K Y := sdiff_subset
  have hf := few hk hi hj
  have hS : S ⊆ range (8*N) := by
    intro z hz
    have := (label_info hi (mem_inter.mp hz).1).1
    exact mem_range.mpr (by omega)
  have hh (p) (hp : p ∈ allowed N i j) := roots (R := R) (h := h) (c := c) hK hi hj hp
  have hb := Triple.base_pos 8
  have hl := Real.log_pos (by exact_mod_cast (show 1 < Y by omega) : (1:ℝ)<Y)
  have hw : 0 ≤ w := Nat.cast_nonneg _
  constructor
  · intro h
    have ht := Triple.sieve_three hK hy hp hf hx hS (fun p h' => (hh p h').1 h)
    change w * (base 8 * log Y)^3 ≤ 2048 * ↑(8*N:ℕ) * (1+10*log K)^3 at ht
    change w ≤ 2 * (2048 * (↑(4*N:ℕ):ℝ) * (1+10*log K)^3 / (base 8 * log Y)^3)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    push_cast at ht ⊢
    linarith only [ht]
  · intro h₁ h₂
    have hr := Four.reciprocal_bound hK hf (fun _ h => (prime_info.mp (mem_sdiff.mp h).1).2.1.le)
    have ht := sieve4 hK hy hp hr hx hS (fun p h' => (hh p h').2 h₁ h₂)
    have hm := Real.log_natCast_nonneg K
    have hu := pow_le_pow_left₀ (mul_nonneg hb.le hl.le)
      (mul_le_mul_of_nonneg_right (Triple.base_lower hK) hl.le) 4
    rw [← Triple.base_sq] at ht
    change w * ((base K ^ 2)^2 * log Y ^ 4) ≤ 8 * ↑(8*N:ℕ) at ht
    change w ≤ 2 * (2048 * (↑(4*N:ℕ):ℝ) * (1+10*log K)^4 / (base 8 * log Y)^4)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    push_cast at ht ⊢
    linarith only [mul_le_mul_of_nonneg_left hu hw,
      mul_le_mul_of_nonneg_right ht (show 0 ≤ (1+10*log K)^4 by positivity)]
end A239428.Grid
