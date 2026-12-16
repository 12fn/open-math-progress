import D20
namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


def quotient (A : Finset ℕ) (m r : ℕ) := (bucket A m r).image (· / m)

theorem quotient_info {A : Finset ℕ} {m N : ℕ} (ha : A ⊆ range (3*N)) (r : ℕ) :
    quotient A m r ⊆ range (3*N/m+1) ∧
    (quotient A m r).card = (bucket A m r).card ∧
    ∀ x ∈ quotient A m r, r+m*x ∈ A := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_range.mp (ha (mem_filter.mp hz).1)).le))
  · apply Finset.card_image_of_injOn
    intro x hx y hy hh
    have h₁ : x%m = r := (mem_filter.mp hx).2
    have h₂ : y%m = r := (mem_filter.mp hy).2
    change x/m=y/m at hh
    exact (Nat.mod_add_div x m).symm.trans (by rw [hh,h₁,← h₂,Nat.mod_add_div])
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨hz,h'⟩ := mem_filter.mp hz
    rw [← h',Nat.mod_add_div]
    exact hz

structure Setup (A : Finset ℕ) (N K Y : ℕ) : Prop where
  hk : 8 ≤ K
  hy : K ≤ Y
  hn : Y^80 ≤ N
  ha : A ⊆ range (3*N)
  hs : ∀ p ∈ primes K Y, (support A p).card+2 ≤ p

variable {A : Finset ℕ} {N K Y m r : ℕ}

theorem quotient_bound (s : Setup A N K Y) (hm : 0 < m) (hv : Y^40*m ≤ N)
    {D : Finset ℕ} (hd : D ⊆ quotient A m r)
    (he : ∀ p ∈ m.primeFactors, (support D p).card+2 ≤ p) :
    (D.card:ℝ)*m*(factor K*log Y^2) ≤ 16*N := by
  obtain ⟨h₁,_,h₂⟩ := quotient_info (m := m) s.ha r
  have hh : Y^40 ≤ 3*N/m+1 := by
    apply le_trans _ (Nat.le_succ _)
    rw [Nat.le_div_iff_mul_le hm]
    omega
  have hs := sieve2 s.hk s.hy hh (hd.trans h₁) (by
    intro p hp
    have hp' := (prime_info.mp hp).1
    by_cases hb : p ∣ m
    · exact he _ (Nat.mem_primeFactors.mpr ⟨hp',hb,hm.ne'⟩)
    have hc := hp'.coprime_iff_not_dvd.mpr hb
    exact (Nat.add_le_add_right (divide_support hc (fun x hx => h₂ x (hd hx))) 2).trans
      (s.hs p hp))
  have hY : 0 < Y := by have := s.hk;have := s.hy;omega
  have hm' : m ≤ N := (Nat.le_mul_of_pos_left m (by positivity : 0 < Y^40)).trans hv
  rw [mul_right_comm]
  apply (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg m)).trans
  exact_mod_cast (show 4*(3*N/m+1)*m ≤ 16*N by linarith [Nat.div_mul_le_self (3*N) m])

end A239428.Classes
