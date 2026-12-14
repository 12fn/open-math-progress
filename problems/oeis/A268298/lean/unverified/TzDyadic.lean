import TzKey
open Finset OMA.S_oeis_a268298
namespace A268298

theorem dyadic_uniform : ∃ A : ℝ, 0<A ∧ ∀ r : ℕ, ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ a (p*2^r)=1) → (S.card:ℝ) ≤ A := by
  obtain ⟨A,hA,hh⟩ := tz_uniform (by decide : 0<72) (by decide : 1<3)
  refine ⟨A,hA,?_⟩
  intro r S hs
  have h3 : ¬3 ∣ 2^r := fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have h0 (p : ℕ) (hp : p ∈ S) :
      p.Prime ∧ 3^(0+1)*2^r ≤ 72*p ∧ a (3^0*(2^r*p))=1 := by
    obtain ⟨h1,h2⟩ := hs p hp
    have h := lt_of_not_ge (fun h => prime_dyad h1 h h2)
    exact ⟨h1,by norm_num;omega,by simpa [mul_comm] using h2⟩
  exact hh 0 _ h3 (.inl rfl) S h0
