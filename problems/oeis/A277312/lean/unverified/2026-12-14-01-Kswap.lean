import Kfirst
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma replace_num {R Y u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hy : u*v ≤ Y)
    (hh : AcceptPart u v) (hc : 100*R ≤ (carmichael v).primeFactors.card)
    (hout : gapPrime (u*v) ∉ missedCodes R Y) :
    2^R ≤ (replacements u v).card := by
  classical
  let z := codeParts u v
  have hz : z ∈ tripleRows R Y := code_in hu hv hy hc
  have hmem : v ∈ codeClass Y z :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hv,(Nat.le_mul_of_pos_left _ hu).trans hy⟩,rfl,hh⟩
  have hl : 2^R ≤ ((codeClass Y z).filter (· < v)).card := by
    by_contra! he
    exact hout (mem_biUnion.mpr ⟨z,hz,mem_image.mpr
      ⟨v,mem_filter.mpr ⟨hmem,he⟩,rfl⟩⟩)
  exact hl.trans (card_le_card (fun w hw => replace_member hh.1
    (mem_filter.mp hw).1 (mem_filter.mp hw).2))

lemma replace_regular :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p →
      ∀ u v, k = u*v → v.primeFactors.card = parcelN →
      100*R ≤ (carmichael v).primeFactors.card → 2^R ≤ (replacements u v).card := by
  refine ⟨_,missed_light,?_⟩
  filter_upwards [eventually_ge_atTop 1] with R hr p hp hs Y hY hy hout k hk he u v h hv hc
  subst k
  have h2 := (level_ge R).trans_lt (scale_prime hs hr)
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hp h2.ne' hk he
  have hlt := two_lam_lt (by omega) ho hsq hn
  have h0 : 0 < u*v := by omega
  have hu := Nat.pos_of_dvd_of_pos (dvd_mul_right u v) h0
  have hv' := Nat.pos_of_dvd_of_pos (dvd_mul_left v u) h0
  exact replace_num hu hv' (by omega : u*v ≤ Y)
    ⟨hsq,hv,by rwa [gapPrime,he],by rwa [gapPrime,he]⟩ hc (by rwa [gapPrime,he])

def SwapPool (R k : ℕ) (U : Finset ℕ) := RichPool R k U ∧
    ∀ S ⊆ U, S.card = parcelN →
      2^R ≤ (replacements (k / parcel S) (parcel S)).card

theorem swap_regular :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p → ∃ U, SwapPool R k U := by
  refine (rich_regular.and replace_regular).imp_all ?_
  intro R p _ _ hh k hk he
  obtain ⟨U,hU⟩ := hh.1 k hk he
  refine ⟨U,hU,fun S hs hc => ?_⟩
  have hs' := hs.trans hU.1
  have hv : (parcel S).primeFactors = S :=
    Nat.primeFactors_prod (fun q hq => Nat.prime_of_mem_primeFactors (hs' hq))
  exact hh.2 k hk he _ _ (Nat.div_mul_cancel (parcel_dvd hs')).symm (by rwa [hv])
    (hU.2.2 S hs hc).2
#print axioms swap_regular

end OMA.A277312
