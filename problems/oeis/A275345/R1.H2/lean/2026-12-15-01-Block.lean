import Period
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s : Multiset ℕ} {p : ℕ} [Fact p.Prime]

lemma counts_no_zero {j : ℕ} (h : ∀ e ∈ s, e+j < p) : (counts s j : ZMod p) ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [counts,sigPolyVal]
  | cons e s ih =>
    rw [counts_cons, Int.cast_mul, Int.cast_natCast]
    refine mul_ne_zero ?_ (ih (fun a ha => h a (Multiset.mem_cons_of_mem ha)))
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have h' := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd e.factorial) j.factorial
    rw [Nat.choose_symm_add, Nat.add_choose_mul_factorial_mul_factorial] at h'
    exact (h e (Multiset.mem_cons_self _ _)).not_ge
      ((Fact.out : p.Prime).dvd_factorial.mp h')

lemma chunk_coeff (s : Multiset ℕ) (p i : ℕ) : (red p (chunk s p)).coeff i =
    if i < p then (counts s i : ZMod p) else 0 := by
  by_cases h : i < p <;> simp [red, chunk, coeff_map, finsetSum_coeff, h]

lemma chunk_degree {a : ℕ} (ha : a ∈ s) (hm : ∀ e ∈ s, e ≤ a) (hp : a < p) :
    (red p (chunk s p)).natDegree = p - 1 - a := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [chunk_coeff]
    split_ifs with h
    · obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem ha
      rw [counts_cons, Int.cast_mul, Int.cast_natCast]
      have hd := (Fact.out : p.Prime).dvd_choose_add hp h (by omega)
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_mul]
    · rfl
  · apply le_natDegree_of_ne_zero
    rw [chunk_coeff, if_pos (by omega)]
    exact counts_no_zero (fun e he => by have := hm e he; omega)

lemma large_prime_once {d : ℕ} (hd : d < 2*p) : ¬ p^2 ∣ d.factorial := by
  have hp := (Fact.out : p.Prime)
  have hh : d < p^2 := hd.trans_le (by have := hp.two_le; nlinarith)
  rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _),
    Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow' (by decide : 2 ≠ 0) hh)]
  rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, pow_one]
  exact not_le.mpr ((Nat.div_lt_iff_lt_mul hp.pos).mpr hd)

lemma once_radix (hd : 0 < s.sum) (h : s.sum < 2*p) : ¬ (p : ℤ)^2 ∣ (radix s).eval 1 := by
  intro hv
  have hh := dvd_mul_of_dvd_left hv (denominator s : ℤ)
  rw [radix_at_one hd, Int.dvd_neg] at hh
  apply large_prime_once h
  exact_mod_cast hh

end
end Granvik
