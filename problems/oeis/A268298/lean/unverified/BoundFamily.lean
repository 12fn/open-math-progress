import BoundPrime
open Finset OMA.S_oeis_a268298
namespace A268298

theorem factor_limits {p L k r : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (h3 : ¬3 ∣ L)
    (hr : 0 < r) (h : a (3^k*(L*p^r))=1) :
    p < primeLimit (3^(k+1)) L ∧ r < exponentLimit p (3^(k+1)) L :=
  ⟨lt_of_not_ge fun hl => prime_bound_large hp hp3 h3 hr hl h,
   lt_of_not_ge fun hl => exponent_large hp hp3 h3 hl h⟩

theorem finite_prime_powers {L : ℕ} (h3 : ¬3 ∣ L) (k : ℕ) :
    Set.Finite {z : ℕ × ℕ | z.1.Prime ∧ z.1 ≠ 3 ∧ 0 < z.2 ∧ a (3^k*(L*z.1^z.2)) = 1} := by
  let S := (range (primeLimit (3^(k+1)) L)).biUnion
    (fun p => (range (exponentLimit p (3^(k+1)) L)).image (fun r => (p,r)))
  apply S.finite_toSet.subset
  rintro ⟨p,r⟩ ⟨hp,hp3,hr,h⟩
  obtain ⟨h1,h2⟩ := factor_limits hp hp3 h3 hr h
  exact mem_biUnion.mpr ⟨p,mem_range.mpr h1,mem_image.mpr ⟨r,mem_range.mpr h2,rfl⟩⟩
#print axioms finite_prime_powers
