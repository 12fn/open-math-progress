import D36
namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


theorem full_interval {q r b D M : ℕ} (h : ∀ n ∈ Ioc b (b+D), M < a n)
    (hr : r < q) (hd : q ∣ D) :
    D ≤ q * (bucket (hits b D M) q r).card := by
  have hq : 0 < q := by omega
  let z := back q r ((b+1)%q)
  have hz : z < q := Nat.mod_lt _ hq
  have he : (b+1+z)%q = r := by
    rw [← Nat.mod_add_mod]
    exact back_add hr (Nat.mod_lt _ hq)
  obtain ⟨d,hd⟩ := hd
  rw [hd]
  apply Nat.mul_le_mul_left
  conv_lhs => rw [← card_range d]
  apply card_le_card_of_injOn (fun i => b+1+z+i*q)
  · intro i hi
    have hl := Nat.mul_le_mul_left q (mem_range.mp hi)
    rw [Nat.mul_succ,mul_comm q i] at hl
    have hu : b+1+z+i*q ∈ Ioc b (b+D) := mem_Ioc.mpr ⟨by omega,by omega⟩
    have ht := h _ hu
    rw [hd] at hu
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hu,ht⟩,by rw [Nat.add_mul_mod_self_right,he]⟩
  · intro i hi j hj hh
    exact Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel hh)

theorem simultaneous :
    ∃ (B : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ T : Finset ℕ, (∀ q ∈ T, admissible B q) →
      ∀ M D : ℕ, ∃ b > D, ∃ L > D, ∀ q ∈ T, ∀ r < q,
        δ*L ≤ q*((bucket (hits b L M) q r).card:ℝ) := by
  by_cases h : Sift.Runs
  · refine ⟨0,1,one_pos,?_⟩
    intro T ht M D
    let L := (D+1)*(∏ q ∈ T,q)
    have hp : 0 < ∏ q ∈ T,q := prod_pos fun q hq => lt_trans Nat.zero_lt_one (ht q hq).1
    obtain ⟨b,hb,hh⟩ := many_adjacent h D L M
    refine ⟨b,hb,L,(Nat.le_mul_of_pos_right (D+1) hp),?_⟩
    intro q hq r hr
    rw [one_mul]
    exact_mod_cast full_interval hh hr (dvd_mul_of_dvd_right (dvd_prod_of_mem id hq) _)
  obtain ⟨B,δ,η,hδ,hη,he⟩ := class_density h
  refine ⟨B,δ/2,by positivity,?_⟩
  intro T ht M D
  have hs := (eventually_all_finset T).mpr (fun q hq => he _ (ht q hq))
  obtain ⟨Y,hy,hm,hD⟩ := (hs.and ((fixed_level hη M).and
    ((eventually_gt_atTop D).filter_mono scales_le))).exists
  have hv := Nat.le_self_pow (by decide : 100 ≠ 0) Y
  refine ⟨2*Y^100,by omega,2*Y^100,by omega,?_⟩
  intro q hq r hr
  have hh : hits (2*Y^100) (2*Y^100) M = high (Y^100) M := by
    unfold hits high
    rw [show 2*Y^100+2*Y^100=4*Y^100 by omega]
  rw [hh,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hy q hq M hm r hr]

end A239428.Classes
