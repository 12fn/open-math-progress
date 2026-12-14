import DyDenOne
open Finset OMA.S_oeis_a268298
namespace A268298

lemma dy_eleven_calc : dyFew 11 6 ∧ dyFew 11 8 := by
  unfold dyFew
  decide +kernel

def dyEvenClass (p s : ℕ) : Prop :=
  let K := 2^(2*s)
  let J := (3*p+1)/K
  3 ≤ s ∧ K < 24*p ∧ p+1 < 3*K ∧
  ((p%8=1 ∧ exactTwo ((p:ℤ)-1) (s + if (p-2)/K=1 then 1 else 0)) ∨
   (p%8=3 ∧ 3*p ≤ K ∧ exactTwo (3*(p:ℤ)-1) (s-1)) ∨
   (p%8=5 ∧ 1 ≤ J ∧ J ≤ 8 ∧ exactTwo (3*(p:ℤ)+1) (s+smallTwo J)))

theorem dy_den_class {p s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : a (p*2^(2*s))=1) : dyEvenClass p s := by
  have hp3 : p≠3 := by omega
  have h3 : ¬3 ∣ p*2^(2*s) := by
    rw [Nat.prime_three.dvd_mul]
    exact not_or.mpr ⟨fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm,
      fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)⟩
  have hs : 3 ≤ s := by
    by_contra! h
    exact dy_first_two hp hp3 (by omega) he
  have hl : 2^(2*s) < 24*p := lt_of_not_ge fun h => prime_dyad hp h he
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  refine ⟨hs,hl,dy_den_upper hp hp5 hs h3 he,?_⟩
  rcases (show p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 by omega) with h|h|h|h
  · exact .inl ⟨h,dy_den_one hp h hs h3 he⟩
  · have hp13 : 12<p := by
      by_contra! hh
      have hs' : s≤4 := by
        by_contra! h'
        have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 10≤2*s)
        omega
      rw [show p=11 by omega] at he
      interval_cases s
      · exact dy_few (by decide) (by decide) (by decide) dy_eleven_calc.1 he
      exact dy_few (by decide) (by decide) (by decide) dy_eleven_calc.2 he
    exact .inr (.inl ⟨h,dy_den_three hp h hp13 hs h3 he⟩)
  · exact .inr (.inr ⟨h,dy_den_five hp h hs h3 he⟩)
  exact (dy_seven hp h s he).elim
