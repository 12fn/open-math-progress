import J74
namespace A239428.Partial
open OMA.S_oeis_a239428 Finset Sift
open Coarse Spread Frequency Filter
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M : ℕ} {A U : Finset ℕ}

theorem abundance (hh : 2^23 ≤ H) (hl : L ≤ H) (hm : 100*(order H+2)^2*M ≤ L) :
    H ≤ 50*(order H+2)^2*(useful H L M).card := by
  have ht := Explicit.quarter hh
  have he : 4*H*M ≤ (good (H/4) H).card*(L+1) := by
    linarith only [Nat.mul_le_mul_left (4*M) ht,Nat.mul_le_mul_left (good (H/4) H).card hm,
      Nat.zero_le (good (H/4) H).card]
  apply ht.trans
  linarith only [Nat.mul_le_mul_left (25*(order H+2)^2) (useful_count hl he)]

theorem rich_long (hk : 8 ≤ k) (hn : (2^k)^80 ≤ N)
    (ho : order N ≤ 90*k) (hh : k^2 ≤ H) (hd : H ∣ N)
    (hm : N ≤ 16*(order N)^2*(missed N L).card)
    (ht : 2^23 ≤ H) (hl : L ≤ H) (he : 100*(order H+2)^2*M ≤ L) :
    N ≤ 2^131*(order H+2)^2*(rich N M).card := by
  have hu := many_cells hk hn ho hh hd hm
  have hv := abundance ht hl he
  have hp : 0 < N := lt_of_lt_of_le (by positivity) hn
  have hx := from_cells (M:=M) hp (Nat.le_of_dvd hp hd) (by omega) hl
  linarith only [hu,Nat.mul_le_mul_left (2^124*(cells N H L).card) hv,
    Nat.mul_le_mul_left (2^124*50*(order H+2)^2) hx,
    Nat.zero_le ((order H+2)^2*(rich N M).card)]

theorem dichotomy :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ,
      N ≤ 16*(order N)^2*(short N L).card ∨ N ≤ 16*(order N)^2*(missed N L).card := by
  filter_upwards [Short.level_difference (by decide : 0 < 1),eventually_gt_atTop 1,
    Triple.order_tends.eventually (eventually_ge_atTop 1)] with N hm hn hk
  simp only [one_mul,show 1+1=2 by rfl] at hm
  have he := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have hh := Real.log_le_log (by positivity : (0:ℝ)<N)
    (show (N:ℝ) ≤ ↑(2^(order N+1) : ℕ) by exact_mod_cast he.le)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_add_one] at hh
  have h₁ : (1:ℝ) ≤ order N := by exact_mod_cast hk
  have hu : log N ≤ 2*(order N:ℝ) := by
    linarith only [hh,h₁,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (show 0 ≤ (order N:ℝ)+1 by positivity)]
  intro L
  have ht := pow_le_pow_left₀ (Real.log_natCast_nonneg _) hu 2
  have ha := Nat.cast_le (α:=ℝ) |>.mpr (missed_card N L)
  unfold height at ha
  push_cast at ha
  have hs : (N:ℝ) ≤ 8*(order N:ℝ)^2*((short N L).card+(missed N L).card) := by
    linarith only [hm,mul_le_mul_of_nonneg_right ha (sq_nonneg (log N)),
      mul_le_mul_of_nonneg_left ht (show 0 ≤ ((short N L).card:ℝ)+(missed N L).card by positivity)]
  have hr : N ≤ 8*(order N)^2*((short N L).card+(missed N L).card) := by exact_mod_cast hs
  by_contra! h
  linarith

end
end A239428.Partial
