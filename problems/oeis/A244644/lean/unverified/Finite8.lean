import Block
import Prefix
import Machin
import Dyadic

namespace ArchimedesCount

open OMA.S_oeis_a244644

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 30000

private theorem piScaled8 :
    (75226198950678018807968648392594409528592875920066564:ℝ) ≤ (2:ℝ)^174 * Real.pi ∧
    (2:ℝ)^174 * Real.pi ≤ 75226198950678018807968648392594409528592875920067832 := by
  exact_mod_cast machin_bounds (2^174) 18 6 75226198950678018807968648392594409528592875920066564 75226198950678018807968648392594409528592875920067832 (by decide +kernel)

private theorem alphaBits8 :
    (3*(2:ℝ)^137+56087784502589505681349785601982317881035)/(2*2^137) ≤ α ∧
    α ≤ (3*(2:ℝ)^137+56087784502589505681349785601982317881035+1)/(2*2^137) := by
  have h := logRun_bounds (M := 2^217) (L := 5*2^215) (U := 5*2^215) (k := 137)
    (v := 56087784502589505681349785601982317881035) (x := 5/4) (by positivity) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  exact alpha_dyadic h.1 h.2

private theorem interceptBits8 :
    3*(1317834287840210498227851071:ℝ)/(2*2^94) ≤ c₀ ∧ c₀ ≤ 3*((1317834287840210498227851071:ℝ)+1)/(2*2^94) := by
  have h := logRun_bounds (M := 3*2^174) (L := 75226198950678018807968648392594409528592875920066564) (U := 75226198950678018807968648392594409528592875920067832) (k := 94)
    (v := 1317834287840210498227851071) (x := Real.pi/3) (by positivity) (by positivity)
    (by push_cast; linarith [piScaled8.1])
    (by push_cast; linarith [piScaled8.2])
    (by decide +kernel)
  exact intercept_dyadic h.1 h.2

theorem floor_through_ten_pow_8 (n : ℕ) (hn : n ≤ 10^8) : a n = K n := by
  by_cases hs : n < 1000
  · exact small_prefix n (by omega)
  obtain ⟨al,au⟩ := alphaBits8
  obtain ⟨cl,cu⟩ := interceptBits8
  apply block_of_approx 1000 (10^8) 49586355312 82361153417 4948740233
    (1/(100*10^8)) (1/20) (by positivity) _ _ _ _ n (by omega) hn
  · apply abs_le.mpr
    norm_num only [Int.cast_ofNat, Nat.cast_ofNat]
    constructor
    · have h := mul_le_mul_of_nonneg_left al (by positivity : (0:ℝ) ≤ 49586355312)
      linarith only [h]
    · have h := mul_le_mul_of_nonneg_left au (by positivity : (0:ℝ) ≤ 49586355312)
      linarith only [h]
  · have h := mul_le_mul_of_nonneg_left cl (by positivity : (0:ℝ) ≤ 49586355312)
    norm_num only [Int.cast_ofNat, Nat.cast_ofNat]
    linarith only [h]
  · have h := mul_le_mul_of_nonneg_left cu (by positivity : (0:ℝ) ≤ 49586355312)
    norm_num only [Int.cast_ofNat, Nat.cast_ofNat]
    linarith only [h]
  · norm_num

end ArchimedesCount
