import J75
namespace A239428.Partial
open OMA.S_oeis_a239428 Finset Sift
open Coarse Spread Frequency Filter
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M : ℕ} {A U : Finset ℕ}

theorem weight_upper (hk : 1 ≤ k) :
    Frequency.weight k ≤ 100*((order k:ℝ)+1) := by
  have hx := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
  have hy : Triple.large k ≤ 2^(order k+9) := by
    unfold Triple.large
    rw [show order k+9=8+(order k+1) by omega,pow_add]
    exact Nat.mul_le_mul_left 256 hx.le
  have hh := Real.log_le_log (show (0:ℝ)<Triple.large k by unfold Triple.large;positivity)
    (show (Triple.large k:ℝ) ≤ ↑(2^(order k+9) : ℕ) by exact_mod_cast hy)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_add,Nat.cast_ofNat] at hh
  unfold Frequency.weight
  linarith only [hh,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (show 0 ≤ (order k:ℝ)+9 by positivity),Nat.cast_nonneg (α:=ℝ) (order k)]

theorem coefficient : Frequency.coef * 100^4 ≤ 2^120 := by
  norm_num [Frequency.coef,Coarse.base_eight]

theorem targets_sub (hm : 4096*(order N)^4*M ≤ N) (hk : 0 < order N) :
    targets N ⊆ rich N M := by
  intro t ht
  obtain ⟨ht,hn⟩ := mem_filter.mp ht
  have hh := mem_Ioc.mp ht
  exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),Nat.le_of_mul_le_mul_left (hm.trans hn) (by positivity)⟩

theorem rich_short (hk : 1600 ≤ order N) (hh : L ≤ order N)
    (hm : 4096*(order N)^4*M ≤ N)
    (hc : N ≤ 16*(order N)^2*(short N L).card) :
    N ≤ 2^120*(rich N M).card*L^2*(order (order N)+1)^4 := by
  have hs := Frequency.squeeze hk hh hc
  have hg := Frequency.coef_pos
  have ht := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (targets_sub hm (by omega)))
  have hu := weight_upper (k:=order N) (by omega)
  have hw := Frequency.weight_ge (order N)
  have ha : (N:ℝ) ≤ 2^120*(rich N M).card*L^2*((order (order N):ℝ)+1)^4 := by
    calc
      _ ≤ _ := hs
      _ ≤ Frequency.coef*(rich N M).card*L^2*(100*((order (order N):ℝ)+1))^4 := by
        have : 0 ≤ Frequency.weight (order N) := by linarith
        gcongr
      _ = (Frequency.coef*100^4)*((rich N M).card*L^2*((order (order N):ℝ)+1)^4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right coefficient (by positivity)
      _ = _ := by ring
  exact_mod_cast ha

end
end A239428.Partial
