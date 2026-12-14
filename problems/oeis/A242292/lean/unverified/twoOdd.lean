import dominant
namespace PrimeCollision
open OMA.S_oeis_a242292 Finset PairGrid

theorem primitive_of_two_odd (hc : okRelations = true) {n : ℕ}
    (hn : 2^1024 ≤ n) (h : ((2^n-n).primeFactors.erase 2).card ≤ 2) :
    ∃ p : ℕ, Prim n p := by
  by_cases h1 : ((2^n-n).primeFactors.erase 2).card ≤ 1
  · exact primitive_of_one_odd hc ((Nat.pow_le_pow_right (by decide) (by decide)).trans hn) h1
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hz : 0 < 2^n-n := Nat.sub_pos_of_lt Nat.lt_two_pow_self
  let L := Nat.log 2 n+1
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hL : Large n L := ⟨by unfold L; omega,
    (log_sixtyfour hl).trans (Nat.pow_log_le_self 2 hn'.ne'),
    (Nat.lt_pow_succ_log_self (by decide) _).le⟩
  obtain ⟨p,q,hpq,he⟩ := card_eq_two.mp
    (show ((2^n-n).primeFactors.erase 2).card = 2 by omega)
  have hx (r : ℕ) (hr : r ∈ ({p,q} : Finset ℕ)) :
      r ≠ 2 ∧ r.Prime ∧ 0 < (2^n-n).factorization r := by
    rw [← he] at hr
    obtain ⟨hr2,hr'⟩ := mem_erase.mp hr
    obtain ⟨hrp,hrd,_⟩ := Nat.mem_primeFactors.mp hr'
    exact ⟨hr2,hrp,(hrp.dvd_iff_one_le_factorization hz.ne').mp hrd⟩
  obtain ⟨hp2,hp,hv⟩ := hx p (by simp)
  obtain ⟨hq2,hq,hw⟩ := hx q (by simp)
  have heq := odd_split hz hpq he
  rw [sub_factor_two hn'] at heq
  have e := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^n.factorization 2)
    ((split_sub hn').symm.trans heq)
  by_contra hbad
  rcases le_total (q^(2^n-n).factorization q) (p^(2^n-n).factorization p) with hle|hle
  · exact both_impossible hL hbad hp hq hp2 hq2 hpq hv hw e hle
  · rw [mul_comm] at e
    exact both_impossible hL hbad hq hp hq2 hp2 hpq.symm hw hv e hle

#print axioms primitive_of_two_odd
end PrimeCollision
