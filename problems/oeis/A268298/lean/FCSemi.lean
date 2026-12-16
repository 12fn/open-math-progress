import FCTop
open Finset OMA.S_oeis_a268298
namespace A268298

theorem semiprime_level :
    ∃ A : ℝ, 0 < A ∧ ∀ (T : ℕ), 0<T → ∀ S : Finset ℕ,
      (∀ n ∈ S, 3*n ≤ T^2 ∧ a n=1 ∧ ∃ k p q : ℕ,
        p.Prime ∧ q.Prime ∧ p<q ∧ ¬3 ∣ p*q ∧ n=3^k*(p*q)) →
      (S.card:ℝ) ≤ 2*T+1 + A*T*(1+Real.log (32*T))^2 := by
  obtain ⟨A,hA,ha⟩ := large_prime_level (by decide : 0<1024)
  refine ⟨A*32,by positivity,?_⟩
  intro T ht S hs
  apply count_split (fcTop T) (fun n => 0<n ∧ a n=1 ∧ 3*1024*n ≤ (32*T)^2 ∧
    ∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧ p ∣ n ∧ 3*n ≤ 1024*p^2)
  · intro n hn
    obtain ⟨hu,he,k,p,q,hp,hq,hpq,h3,rfl⟩ := hs n hn
    have hp0 := hp.pos
    have hq0 := hq.pos
    have hq3 : q ≠ 3 := fun h => h3 (by rw [h];exact dvd_mul_left _ _)
    exact (fc_top_or_large hp hq hpq h3 he hu).imp_right (fun h =>
      ⟨by positivity,he,by nlinarith,q,hq,hq3,dvd_mul_of_dvd_right (dvd_mul_left _ _) _,h⟩)
  · exact fun _ h => fc_top_card h
  intro V hv
  have h := ha (32*T) (by positivity) V hv
  push_cast at h
  exact h.trans (le_of_eq (by ring))
