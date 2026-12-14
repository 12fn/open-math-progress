import ChainTest
open Finset OMA.S_oeis_a268298
namespace A268298

lemma chain_prime_small {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hl : 24*p ≤ 2^r) (hs : 3*(p*2^r) < 524288) : a (p*2^r) ≠ 1 := by
  have hp' : p < 86 := by nlinarith [Nat.mul_le_mul_left p hl]
  have hr' : r < 16 := by
    by_contra! h
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have h2 := Nat.mul_le_mul hp5 h1
    omega
  have hr : 0 < r := by
    cases r with
    | zero => simp at hl;omega
    | succ => omega
  have ho := hp.odd_of_ne_two (by omega)
  have ht := prime_dyad_test ⟨p,hp'⟩ ⟨r,hr'⟩
  dsimp only [primeDyadTest] at ht
  rw [if_pos ⟨hp5,Nat.odd_iff.mp ho,hl,hs⟩] at ht
  simp only [fastPart,fastSum_eq,fastMag_eq,bne_iff_ne] at ht
  have hh := chain_prime hp (by omega) (by omega) 0 r
  simp only [pow_zero,one_mul,Nat.zero_add,pow_one] at hh
  rw [chain_value (by decide) ((by decide : Odd 3).mul ho) hr
      (show 3*(p*2^r) = 1*(3*p)*2^r by ring),
    chain_value ho (by decide) hr (show 3*(p*2^r) = p*3*2^r by ring)] at hh
  unfold chainPart at hh
  exact fun he => ht (by simpa only [he,sub_self] using hh.symm)

theorem prime_dyad {p r : ℕ} (hp : p.Prime) (hl : 24*p ≤ 2^r) : a (p*2^r) ≠ 1 := by
  by_cases h2 : p=2
  · rw [h2,← pow_succ'];exact power_two _ (by omega)
  by_cases h3 : p=3
  · have hr : 0 < r := by
      cases r with
      | zero => simp [h3] at hl
      | succ => omega
    cases r with
    | zero => omega
    | succ r => simpa [h3] using cofactor_power_two 1 r
  have hp5 : 5 ≤ p := by
    obtain ⟨i,hi⟩ := hp.odd_of_ne_two h2
    have := hp.two_le
    omega
  rcases lt_or_ge (3*(p*2^r)) 524288 with h|h
  · exact chain_prime_small hp hp5 hl h
  exact chain_prime_large hp h2 h3 hl h
#print axioms prime_dyad
