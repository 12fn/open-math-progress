import TC
namespace OMA.A274721.Interpolation.Combination
noncomputable section
open Polynomial
variable {n d h s r k l D : ℕ} {c : GaussianInt} {P Q : ℂ[X]}

theorem minor_mem (f : Col l ↪ Row k D)
    (h : normalized s r f ∈ relations n) : minorPoly s f ∈ relations n := by
  let a := (ι (star J)^(l-1) * ι J^r)^(selected f).card
  have ha : a ≠ 0 := pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ pibar_ne) (pow_ne_zero _ pi_ne))
  have hb := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (denom_ne s r f)
  have hg := Ideal.mul_mem_left (relations n) (C (ι (denom s r f))) h
  rw [normalized,← mul_assoc,← map_mul,mul_inv_cancel₀ hb,map_one,one_mul] at hg
  have hh := Ideal.mul_mem_left (relations n) (C a⁻¹) hg
  change C a⁻¹ * (C a * minorPoly s f) ∈ _ at hh
  rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul] at hh

open Prefix (choices pick)

def Covers (n s r l k D : ℕ) : Prop :=
  s+r=n ∧ l ≤ s ∧ 0 < k ∧ 0 < D ∧ ∃ he : 2*k+D+2=2*l,
    ∀ t, ∀ ht : t ∈ choices, normalized s r (pick he ht) ∈ relations n

theorem not_covered (hc : Short n c) (hn : 1 < n) (h : Covers n s r l k D) : False := by
  obtain ⟨rfl,hls,hk,hd,he,h⟩ := h
  have ne := mul_ne_zero (pow_ne_zero r (by decide : J ≠ 0)) (c_ne hc)
  obtain ⟨f,hs,hf⟩ := Prefix.nonzero_minor ne hk hd hls he
  obtain ⟨t,ht,eq⟩ := Prefix.classify hs he
  have hm := minor_mem _ (h t ht)
  have hh : minorPoly s f ∈ relations (s+r) := by
    rcases Prefix.signed (eq.trans (Prefix.pick_range he ht).symm) s with e|e
    · rwa [e]
    · rw [e]
      exact (relations _).neg_mem hm
  have hv := vanishing hc hn hh
  apply hf
  apply GaussianInt.toComplex_injective
  change ι _ = ι 0
  rw [minor_scale s f ne,shifted_delta,hv,mul_zero,map_zero]

open OMA.S_oeis_a274721

theorem from_ideal (cover : ∀ n : ℕ, 105000000 < n →
    (∃ h : ℕ, (X:ℂ[X])^h ∈ relations n) ∨ ∃ s r l k D, Covers n s r l k D) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  obtain ⟨c,hc⟩ := (criterion hn).mp e
  rcases cover n (exception_large e) with ⟨h,hh⟩|⟨_,_,_,_,_,h⟩
  · exact excludes_power hc hn h hh
  · exact not_covered hc hn h

end
end OMA.A274721.Interpolation.Combination
