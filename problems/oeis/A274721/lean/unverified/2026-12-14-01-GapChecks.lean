import Check12
namespace OMA.A274721.Gap
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Interpolation.PrimeFactor
open OMA.A274721.Bands (Rows E Cell index e_inj inj_index group place rows_card integral
  numerator common shared pay numerator_prod)
open OMA.A274721.Rotation (card_col)
variable {K Q p n : ℕ}

#check Matrix.det_apply
#check Matrix.det_apply'
#check Matrix.detRowAlternating
#check MultilinearMap.map_sum
#check Finset.card_filter_add_card_filter_not
#check Finset.card_sub_card_le_card_sdiff
#check Finset.card_sdiff_add_card_inter
#check Finset.prod_dvd_of_coprime
#check Finset.card_le_card_of_injOn
#check Finset.card_le_card_of_surjOn
#check Finset.sum_bool
#check Fintype.sum_bool
#check Fin.prod_univ_succ
#check Matrix.det_eq_zero_of_row_eq
#check Matrix.det_zero_of_row_eq
#check Finset.card_image_of_injOn
#check Finset.prod_dvd_prod_of_subset
#check Finset.filter_congr_decidable
#check Finset.exists_ne_zero_of_sum_ne_zero
#check Fintype.card_le_of_injective
#check Fintype.card_le_of_surjective
#check Fintype.card_congr
#check Function.Embedding.inr
#check Function.Embedding.ofInjective
#check Fintype.sum_sum_type
#check Col
#check Rotation.idx

end
end OMA.A274721.Gap
