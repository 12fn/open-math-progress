import model

open OMA.S_oeis_a234429 PowerSeries
namespace A234429

lemma series_criterion (f : ℕ → ℤ) :
    ((X-1)^2*PowerSeries.mk f=X*(2*X^4-X^3-X^2-X+4)) ↔
      ∀ n : ℕ, f n - (if 1≤n then f (n-1) else 0) -
        (if 1≤n then f (n-1) else 0) + (if 2≤n then f (n-2) else 0) =
        (if n=5 then 1 else 0)+(if n=5 then 1 else 0) -
        (if n=4 then 1 else 0)-(if n=3 then 1 else 0)-(if n=2 then 1 else 0) +
        ((if n=1 then 1 else 0)+(if n=1 then 1 else 0)+
          (if n=1 then 1 else 0)+(if n=1 then 1 else 0)) := by
  let x : PowerSeries ℤ := X
  let F := PowerSeries.mk f
  have el : (x-1)^2*F = F - x^1*F - x^1*F + x^2*F := by ring
  have er : x*(2*x^4-x^3-x^2-x+4) = x^5+x^5-x^4-x^3-x^2+(x^1+x^1+x^1+x^1) := by ring
  change ((x-1)^2*F=x*(2*x^4-x^3-x^2-x+4)) ↔ _
  rw [el,er]
  constructor
  · intro e n
    simpa only [x,F,map_add,map_sub,coeff_X_pow_mul',coeff_mk,coeff_X_pow] using
      congrArg (coeff (R := ℤ) n) e
  · intro h
    ext n
    simpa only [x,F,map_add,map_sub,coeff_X_pow_mul',coeff_mk,coeff_X_pow] using h n

lemma first_five : a 1=4 ∧ a 2=7 ∧ a 3=9 ∧ a 4=10 ∧ a 5=13 := by
  have hc : ∀ s : ℕ, 10 ≤ s → s ≤ 13 → s%3=1 → IsTerm s := by
    intro s h1 h2 hm
    have : s=10 ∨ s=13 := by omega
    rcases this with rfl | rfl
    · exact ⟨19,by decide,by decide⟩
    · exact ⟨7,by decide,by decide⟩
  obtain ⟨h1,h2,h3,h⟩ := prefix_values 13 hc (by decide)
  exact ⟨h1,h2,h3,h 0 (by decide),h 1 (by decide)⟩

lemma of_recurrence (hr : ∀ n : ℕ, 5<n → (a n : ℤ)=2*(a (n-1) : ℤ)-(a (n-2) : ℤ)) :
    type_of% @OMA.S_oeis_a234429.main := by
  refine ⟨hr,(series_criterion _).2 ?_⟩
  obtain ⟨h1,h2,h3,h4,h5⟩ := first_five
  intro n
  by_cases hsmall : n≤5
  · interval_cases n <;> norm_num [h1,h2,h3,h4,h5]
  · have he := hr n (by omega)
    split_ifs <;> omega

lemma main_of_coverage (hc : ∀ s : ℕ, 10 ≤ s → s%3=1 → IsTerm s) :
    type_of% @OMA.S_oeis_a234429.main := by
  have tail (k : ℕ) : a (k+4)=10+3*k := by
    exact (prefix_values (10+3*k) (fun s h _ hm => hc s h hm) (by omega)).2.2.2 k le_rfl
  apply of_recurrence
  intro n hn
  let k := n-6
  have h0 := tail (k+2)
  have h1 := tail (k+1)
  have h2 := tail k
  rw [show n=k+2+4 by dsimp [k]; omega, show k+2+4-1=k+1+4 by omega,
    show k+2+4-2=k+4 by omega,h0,h1,h2]
  omega

end A234429
