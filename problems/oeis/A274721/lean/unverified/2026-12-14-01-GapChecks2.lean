import GapC
namespace OMA.A274721.Gap
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Interpolation.PrimeFactor
open OMA.A274721.Bands (Rows E Cell index e_inj inj_index group place rows_card integral
  numerator common shared pay numerator_prod)
open OMA.A274721.Rotation (card_col)
variable {K Q p n : ℕ}

#check Nat.add_div_le_add_div
#check Nat.add_div_le_add_div_add_one
#check Nat.div_add_le_add_div
#check Nat.add_div
#check Nat.div_le_div_right
#check Nat.add_div_right
#check Nat.lt_div_iff_mul_lt
#check Nat.le_div_iff_mul_le
#check Finset.card_sigma
#check Finset.sigma
#check Finset.sum_range_succ'
#check Finset.sum_range_add
#check Finset.sum_range_succ
#check Nat.div_lt_iff_lt_mul
#check Nat.mod_add_div
#check Nat.add_mul_div_left
#check Nat.add_mul_mod_self_left
#check Finset.card_biUnion
#check Finset.card_image_of_injective
#check Finset.card_union_of_disjoint

end
end OMA.A274721.Gap
