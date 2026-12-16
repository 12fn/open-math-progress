import Pshared
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma two_or_middle {k : ℕ} (hk : 1 < k) (hs : Squarefree k) (hn : ¬ k.Prime) :
    (∃ g v : ℕ, g.Prime ∧ v.Prime ∧ g*v ∣ k ∧ k^2 ≤ (g*v)^5) ∨
      (∃ d : ℕ, d ∣ k ∧ k^2 ≤ d^5 ∧ d^5 ≤ k^3) := by
  have hk0 := Nat.zero_lt_of_lt hk
  let g := k.primeFactors.max' (Nat.nonempty_primeFactors.mpr hk)
  have hg : g ∈ k.primeFactors := max'_mem _ _
  have hp := Nat.prime_of_mem_primeFactors hg
  have hgd := Nat.dvd_of_mem_primeFactors hg
  have factor (d : ℕ) (hd : d ∣ k) (hd' : d ≠ k) : ∃ q : ℕ, q.Prime ∧ d*q ∣ k := by
    obtain ⟨u,hu⟩ := hd
    have h1 : u ≠ 1 := by intro he; rw [he,mul_one] at hu; exact hd' hu.symm
    obtain ⟨q,hq,h⟩ := Nat.exists_prime_and_dvd h1
    exact ⟨q,hq,(Nat.mul_dvd_mul_left _ h).trans (dvd_of_eq hu.symm)⟩
  by_cases hc : k^2 ≤ g^5
  · obtain ⟨q,hq,hd⟩ := factor g hgd (by rintro h; exact hn (h ▸ hp))
    exact Or.inl ⟨g,q,hp,hq,hd,hc.trans
      (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right g hq.pos) _)⟩
  let S := k.divisors.filter fun d => g ∣ d ∧ d^5 < k^2
  have hm : g ∈ S := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hgd,hk0.ne'⟩,dvd_refl _,lt_of_not_ge hc⟩
  obtain ⟨d,hd,hmax⟩ := exists_max_image S id ⟨g,hm⟩
  obtain ⟨hd',hdg,hdl⟩ := mem_filter.mp hd
  have hd0 := Nat.pos_of_mem_divisors hd'
  have hne : d ≠ k := by
    rintro rfl
    exact hdl.not_ge (Nat.pow_le_pow_right hk0 (by decide))
  obtain ⟨q,hq,hdq⟩ := factor d (Nat.dvd_of_mem_divisors hd') hne
  have hlow : k^2 ≤ (d*q)^5 := by
    by_contra! hh
    have h := hmax (d*q) (mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hdq,hk0.ne'⟩,hdg.trans (dvd_mul_right ..),hh⟩)
    simp only [id] at h
    nlinarith [hq.two_le]
  by_cases hb : q^5 ≤ k
  · right
    refine ⟨d*q,hdq,hlow,?_⟩
    rw [mul_pow,pow_succ k 2]
    exact Nat.mul_le_mul hdl.le hb
  left
  have hqg : q ≤ g := le_max' _ _ (Nat.mem_primeFactors.mpr
    ⟨hq,(dvd_mul_left q d).trans hdq,hk0.ne'⟩)
  refine ⟨g,q,hp,hq,(Nat.mul_dvd_mul_right hdg q).trans hdq,?_⟩
  rw [sq,mul_pow]
  exact Nat.mul_le_mul ((le_of_not_ge hb).trans (Nat.pow_le_pow_left hqg _)) (le_of_not_ge hb)
#print axioms two_or_middle
end OMA.A277312
