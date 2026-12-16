import AAwindow
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma window_lower :
    ∀ᶠ Z : ℕ in atTop, (Z:ℝ) ≤ ((holeWindow Z).card:ℝ)*Real.log Z := by
  have ht : Tendsto (fun Z : ℕ => 256*Z) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun _ => Nat.le_mul_of_pos_left _ (by decide)) tendsto_id
  filter_upwards [ht.eventually prime_lower,window_upper,eventually_ge_atTop 256]
    with Z hp hh hz
  have hz0 : (1:ℝ) < Z := by exact_mod_cast (by omega : 1 < Z)
  have hz' : (256:ℝ) ≤ Z := by exact_mod_cast hz
  have hlog : 0 < Real.log (↑(256*Z:ℕ):ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < 256*Z))
  have hsub : Nat.primesLE ⌊(↑(256*Z:ℕ):ℝ)/2⌋₊ ⊆ Nat.primesLE (256*Z) := by
    intro q hq
    obtain ⟨hq1,hq⟩ := Nat.mem_primesLE.mp hq
    refine Nat.mem_primesLE.mpr ⟨hq1.trans ?_,hq⟩
    exact Nat.floor_le_of_le (by linarith [Nat.cast_nonneg (α:=ℝ) (256*Z)])
  have h1 := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 8) hlog)).mp
    (hp.trans (Nat.cast_le.mpr (card_le_card hsub)))
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)] at h1
  have h2 : 16*(Z:ℝ) ≤ ((Nat.primesLE (256*Z)).card:ℝ)*Real.log Z := by
    linarith only [h1,mul_le_mul_of_nonneg_left
      (Real.log_le_log (by norm_num : (0:ℝ)<256) hz')
      (Nat.cast_nonneg (α:=ℝ) (Nat.primesLE (256*Z)).card)]
  have hs : Nat.primesLE Z ⊆ Nat.primesLE (256*Z) := by
    intro q hq
    obtain ⟨ha,hb⟩ := Nat.mem_primesLE.mp hq
    exact Nat.mem_primesLE.mpr ⟨by omega,hb⟩
  rw [holeWindow,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
  linarith only [hh.2,h2,hz0]
#print axioms window_lower
end OMA.A277312
