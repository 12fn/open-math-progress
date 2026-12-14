import J46
namespace A239428.Coarse
open OMA.S_oeis_a239428 Finset
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r L Y H D C : ℕ}

theorem base_eight : Triple.base 8 = 8/35 := by
  rw [Triple.base,show Nat.primesLE 8 = {2,3,5,7} by decide]
  norm_num [Triple.unitFactor]

theorem dyadic_sieve (hk : 3 ≤ k) (hl : (2^k)^40 ≤ L) (b : ℕ) :
    (offsets b L (2^k)).card * k ≤ 5000*L := by
  have hs := shift_sieve ((Nat.pow_le_pow_right (by decide : 0 < 2) hk) : 8 ≤ 2^k) hl b
  have he : log 8 = 3*log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow]
    norm_num
  rw [base_eight,he,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hs
  have ha := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (show 0 ≤ ((offsets b L (2^k)).card:ℝ)*k by positivity)
  have hb := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) L)
  have ht : ((offsets b L (2^k)).card:ℝ) * k ≤ 5000*L := by
    linarith only [ha,hb,hs,Nat.cast_nonneg (α:=ℝ) L]
  exact_mod_cast ht

theorem pi_sub (b L Y : ℕ) :
    primeCounting (b+L) ≤ primeCounting b + (Y+(offsets b L Y).card) := by
  have hs : (b+L).primesLE ⊆ b.primesLE ∪ (Ioc 0 Y ∪
      (offsets b L Y).image (fun x => b+1+x)) := by
    intro p hp
    obtain ⟨hu,hp⟩ := mem_primesLE.mp hp
    rcases le_or_gt p b with h|h
    · exact mem_union_left _ (mem_primesLE.mpr ⟨h,hp⟩)
    apply mem_union_right
    rcases le_or_gt p Y with h'|h'
    · exact mem_union_left _ (mem_Ioc.mpr ⟨hp.pos,h'⟩)
    refine mem_union_right _ (mem_image.mpr ⟨p-(b+1),?_,by omega⟩)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [Nat.add_sub_of_le h],by omega⟩
  rw [← primesLE_card_eq_primeCounting,← primesLE_card_eq_primeCounting]
  refine (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_left ?_ _))
  refine (card_union_le ..).trans (Nat.add_le_add ?_ card_image_le)
  simp

end
end A239428.Coarse
