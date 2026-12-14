import progressions

open OMA.S_oeis_a234429 Finset
namespace A234429

lemma residue_rough_index (a d z : ℕ) (hc : a.Coprime d) :
    ∃ i : ℕ, i ≤ primorial z ∧ ∀ p : ℕ, p.Prime → p≤z → ¬p∣a+d*i := by
  let S := (Nat.primesLE z).filter (fun p => ¬p∣a)
  let i := ∏ p∈S, p
  have hdiv : i∣primorial z := by
    rw [primorial_eq_prod_primesLE]
    exact Finset.prod_dvd_prod_of_subset S (Nat.primesLE z) id (filter_subset ..)
  refine ⟨i,Nat.le_of_dvd (primorial_pos _) hdiv,?_⟩
  intro p hp hpz he
  have hmem := Nat.mem_primesLE.mpr ⟨hpz,hp⟩
  by_cases hpa : p ∣ a
  · have hpd : ¬p ∣ d := by
      intro h
      have h1 := Nat.dvd_gcd hpa h
      rw [hc.gcd_eq_one] at h1
      exact hp.not_dvd_one h1
    have hpi : ¬p ∣ i := by
      intro h
      obtain ⟨q,hq,hd⟩ := (hp.prime.dvd_finsetProd_iff id).mp h
      obtain ⟨hQ,hqa⟩ := mem_filter.mp hq
      have heq := (Nat.prime_dvd_prime_iff_eq hp (Nat.mem_primesLE.mp hQ).2).mp hd
      exact hqa (heq ▸ hpa)
    exact (hp.dvd_mul.mp ((Nat.dvd_add_right hpa).mp he)).elim hpd hpi
  · have hi : p∣i := Finset.dvd_prod_of_mem id (mem_filter.mpr ⟨hmem,hpa⟩)
    exact hpa ((Nat.dvd_add_left (dvd_mul_of_dvd_right hi d)).mp he)

theorem bounded_rough_witness (s : ℕ) (hs : 1600<s) (hm : s%3=1) :
    ∃ x : ℕ, x<10^(s/5) ∧ digitSum (x^2)=s ∧ ∀ p : ℕ, p.Prime → p∣x → s≤108*p+376 := by
  obtain ⟨a,d,k,hk,hlo,hhi,hc,_,hterms⟩ := same_sum_progression s hs hm
  let z := (k-4)/2
  obtain ⟨i,hi,havoid⟩ := residue_rough_index a d z hc
  have h4 : 4^z<(10:ℕ)^z := Nat.pow_lt_pow_left (by decide) (by dsimp [z]; omega)
  have hl := (hi.trans (primorial_le_four_pow z)).trans_lt h4
  obtain ⟨hsize,hval⟩ := hterms i hl
  refine ⟨_,hsize.trans_le ?_,hval,?_⟩
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro p hp hd
    have hgt : z<p := by
      by_contra! h
      exact havoid p hp h hd
    dsimp [z] at hgt
    omega
end A234429
