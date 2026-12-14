import Advanced
open OMA.S_oeis_a261302
namespace Investigation
theorem jump_chain_bad_seed_bound_sharp {p j x C : ℕ} (hc : JumpChain p j x C)
    (hp : 10000 < p) (hcomp : ¬ (3*x+C).Prime) (hbad : x < (3*x+C).minFac) :
    p ≤ 128*(2^j)^2 := by
  let R := (3*p+2).sqrt+1
  have hD : 3*p+2 ≤ R^2 := by
    have := Nat.lt_succ_sqrt' (3*p+2)
    simpa only [Nat.succ_eq_add_one] using le_of_lt this
  have hroot := Nat.sqrt_le' (3*p+2)
  have hlinear : 8*(3*p+2).sqrt+12 ≤ p := by
    by_contra h
    have ht : 100 ≤ (3*p+2).sqrt := by omega
    have hsq := sq_nonneg ((3*p+2).sqrt-50 : ℤ)
    nlinarith
  have hRbound : 4*R^2 ≤ 13*p := by dsimp [R]; nlinarith
  have hRlarge : 16 ≤ R := by nlinarith
  obtain ⟨hC,hcand,hpsum⟩ := jump_chain_basic hc
  have hxR : x ≤ R := by
    have hs := Nat.minFac_sq_le_self (by omega : 0 < 3*x+C) hcomp
    nlinarith
  have hCb := jump_chain_C_bound hc R hD
  have hmul := Nat.mul_le_mul_left (2^j) (by omega : 4*(6*R+4) ≤ 25*R)
  have hpbound : 4*p ≤ 25*(2^j)*R := by nlinarith
  have hsquare : 16*p^2 ≤ 625*(2^j)^2*R^2 := by nlinarith
  have hmulR := Nat.mul_le_mul_left (625*(2^j)^2) hRbound
  have hfinal : p*p ≤ (128*(2^j)^2)*p := by nlinarith
  exact Nat.le_of_mul_le_mul_right hfinal (by omega)

theorem jump_chain_safe_of_prefix_sharp (s j x C N : ℕ) (hs : 1 ≤ s) (hz : a s = 0)
    (hc : JumpChain (2*s+1) j x C) (hN0 : 15001 ≤ N)
    (hN : 192*(2^j)^2 ≤ N) (hprefix : Prefix N) :
    ¬ (3*x+C).Prime → (3*x+C).minFac ≤ x := by
  intro hcomp
  by_contra hbad
  have hbad' : x < (3*x+C).minFac := by omega
  have hpbound : 2*s+1 ≤ 10000 ∨ 2*s+1 ≤ 128*(2^j)^2 := by
    by_cases h : 2*s+1 ≤ 10000
    · exact Or.inl h
    · exact Or.inr (jump_chain_bad_seed_bound_sharp hc (by omega) hcomp hbad')
  obtain ⟨n,hn,hx,hnC⟩ := jump_chain_follows_sequence s j x C hs hz hc
  obtain ⟨_,hcand,_⟩ := jump_chain_basic hc
  have hsum : n+a n ≤ N := by rcases hpbound with h | h <;> omega
  have hD : 2*a n+2*n+1 = 3*x+C := by omega
  have hb := factor_bound_of_prefix n N hn hsum hprefix
  rw [hD,hx] at hb
  exact hbad (hb hcomp)
end Investigation
#print axioms Investigation.jump_chain_bad_seed_bound_sharp
#print axioms Investigation.jump_chain_safe_of_prefix_sharp
