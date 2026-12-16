import TestG
namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

theorem collision {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {Q : K[X]} {x : K} {s r : ℕ} (hx : x ≠ 0) (hv : (X - C x)^(p^s) ∣ Q)
    (hr : Q.coeff r ≠ 0) : ∃ j ≠ r, j ≡ r [MOD p^s] ∧ Q.coeff j ≠ 0 := by
  rw [sub_pow_char_pow (p := p),← map_pow] at hv
  have h := residue_sum hv r
  by_contra! hn
  have hmem : r ∈ Finset.range (Q.natDegree+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero hr))
  rw [Finset.sum_eq_single_of_mem r hmem,if_pos rfl] at h
  · exact mul_ne_zero hr (pow_ne_zero _ hx) h
  · intro i _ hi
    split
    next e => rw [hn i hi ((ZMod.natCast_eq_natCast_iff _ _ _).mp e),zero_mul]
    next => rfl

def Isolated (P : GaussianInt[X]) (s r : ℕ) : Prop :=
  mod17 (P.coeff r) ≠ 0 ∧ ∀ j ≠ r, j ≡ r [MOD 17^s] → mod17 (P.coeff j) = 0

theorem no_isolated (hc : Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d)
    {s r : ℕ} (hm : 17^s ≤ d+1) (hs : ∀ h < 17^s, SmallAt n d P h) :
    ¬ Isolated P s r := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  obtain ⟨h₁,h₂⟩ := char17 (K := ZMod 17) mod17 hc
  have hv := multiplicity_mod (K := ZMod 17) mod17 hc hn hd hm hs h₁
  rintro ⟨hr,hi⟩
  have hr' : (P.map mod17).coeff r ≠ 0 := by rwa [coeff_map]
  obtain ⟨j,hj,he,hne⟩ := collision (div_ne_zero h₂ h₁) hv hr'
  exact hne (by rw [coeff_map,hi j hj he])

open OMA.S_oeis_a274721

theorem from_isolated (cover : ∀ n : ℕ, 105000000 < n →
    ∃ d P s r, P.natDegree ≤ d ∧ 17^s ≤ d+1 ∧ (∀ h < 17^s, SmallAt n d P h) ∧
      Isolated P s r) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  obtain ⟨c,hc⟩ := (criterion hn).mp e
  obtain ⟨d,P,s,r,hd,hm,hs,hi⟩ := cover n (exception_large e)
  exact no_isolated hc hn hd hm hs hi

end
end OMA.A274721.Interpolation.SmallPoly
