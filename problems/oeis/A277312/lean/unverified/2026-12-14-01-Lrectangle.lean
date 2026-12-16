import Llight
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma tag_in {R Y v : ℕ} (hv : 0 < v) (hy : v ≤ Y)
    (hc : 100*R ≤ (carmichael v).primeFactors.card) :
    pairTag v ∈ roomTags R Y ∧ v ∈ membersOf Y (pairTag v) := by
  have hp := Nat.totient_pos.mpr hv
  have hl := lam_pos hv
  have he := Nat.le_of_dvd hp (carmichael_dvd_totient v)
  have ht := (Nat.totient_le v).trans hy
  exact ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,he.trans ht⟩,hc⟩,
    mem_Icc.mpr ⟨Nat.div_pos he hl,(Nat.div_le_self _ _).trans ht⟩⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hv,hy⟩,rfl⟩⟩

theorem rectangle_regular :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p →
      ∀ u v w, k = u*v*w → v.primeFactors.card = parcelN → w.primeFactors.card = parcelN →
      100*R ≤ (carmichael v).primeFactors.card → 100*R ≤ (carmichael w).primeFactors.card →
      Rectangle u v w := by
  classical
  refine ⟨_,isolated_light,?_⟩
  filter_upwards [eventually_ge_atTop 1] with R hr p hp hs Y hY hy hout k hk he
    u v w h hv hw hc hd
  subst k
  have h2 := (level_ge R).trans_lt (scale_prime hs hr)
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hp h2.ne' hk he
  have hlt := two_lam_lt (by omega) ho hsq hn
  have h0 : 0 < u*v*w := by omega
  have hle : u*v*w ≤ Y := by omega
  have ha := Nat.pos_of_dvd_of_pos (dvd_mul_right (u*v) w) h0
  have hu := Nat.pos_of_dvd_of_pos (dvd_mul_right u v) ha
  have hv' := Nat.pos_of_dvd_of_pos (dvd_mul_left v u) ha
  have hw' := Nat.pos_of_dvd_of_pos (dvd_mul_left w (u*v)) h0
  have ha' := (Nat.le_of_dvd h0 (dvd_mul_right (u*v) w)).trans hle
  obtain ⟨hv1,hv2⟩ := tag_in hv' ((Nat.le_of_dvd ha (dvd_mul_left v u)).trans ha') hc
  obtain ⟨hw1,hw2⟩ := tag_in hw' ((Nat.le_of_dvd h0 (dvd_mul_left w (u*v))).trans hle) hd
  by_contra hno
  apply hout
  refine mem_biUnion.mpr ⟨u,mem_Icc.mpr ⟨hu,(Nat.le_of_dvd ha
    (dvd_mul_right u v)).trans ha'⟩,mem_biUnion.mpr ⟨_,hv1,mem_biUnion.mpr
    ⟨_,hw1,mem_biUnion.mpr ⟨v,hv2,mem_image.mpr ⟨w,?_,he⟩⟩⟩⟩⟩
  exact mem_filter.mpr ⟨hw2,hle,⟨hsq,by rwa [gapPrime,he],by rwa [gapPrime,he],hv,hw⟩,hno⟩
#print axioms rectangle_regular
end OMA.A277312
