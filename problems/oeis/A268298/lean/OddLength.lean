import MiddleWide
open Finset OMA.S_oeis_a268298
namespace A268298

lemma list_product_bounds {A B : ℕ} (l : List ℕ) (h : ∀ x ∈ l, A ≤ x ∧ x ≤ B) :
    A^l.length ≤ l.prod ∧ l.prod ≤ B^l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hb⟩ := h a (List.mem_cons_self)
    obtain ⟨hu,hv⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.length_cons,List.prod_cons,pow_succ',pow_succ' B]
    exact ⟨Nat.mul_le_mul ha hu,Nat.mul_le_mul hb hv⟩

theorem odd_length_bound {M k s A B : ℕ} (hM : 1 < M) (ho : Odd M) (h3 : ¬3 ∣ M)
    (hA : 0 < A) (hB : 0 < B) (h : ∀ x : ℕ, x.Prime → x ∣ M → A ≤ x ∧ x ≤ B)
    (hlen : M.primeFactorsList.length = 2*s+1) (he : a (3^k*M)=1) :
    (k=0 ∧ A^(s+1) < 8*B^s) ∨ (1 ≤ k ∧ 2*A^(s+1) < 3*(3^(k+1)*B^s)) := by
  have hn : ¬M.Prime := by
    intro h'
    exact prime_cofactor h' (fun e => h3 (by rw [e])) k he
  obtain ⟨p,q,hpq,hp,hle,hadj⟩ := central_factors hM hn
  have hv {x : ℕ} (hx : 0 < x) (hd : x ∣ M) :
      A^x.primeFactorsList.length ≤ x ∧ x ≤ B^x.primeFactorsList.length := by
    have hh := list_product_bounds x.primeFactorsList (fun y hy =>
      h y (Nat.prime_of_mem_primeFactorsList hy) ((Nat.dvd_of_mem_primeFactorsList hy).trans hd))
    rwa [Nat.prod_primeFactorsList hx.ne'] at hh
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hl := (Nat.perm_primeFactorsList_mul hp0.ne' hq0.ne').length_eq
  rw [hpq,List.length_append,hlen] at hl
  have hvp := hv hp0 ⟨q,hpq.symm⟩
  have hvq := hv hq0 ⟨p,hpq.symm.trans (mul_comm _ _)⟩
  have h1 : A^(s+1) ≤ q := by
    by_cases h'' : p.primeFactorsList.length ≤ s
    · exact (Nat.pow_le_pow_right hA (by omega)).trans hvq.1
    exact (Nat.pow_le_pow_right hA (by omega)).trans (hvp.1.trans hle)
  have h2 : p ≤ B^s := by
    by_cases h' : p.primeFactorsList.length ≤ s
    · exact hvp.2.trans (Nat.pow_le_pow_right hB h')
    exact hle.trans (hvq.2.trans (Nat.pow_le_pow_right hB (by omega)))
  rw [← hpq] at ho h3 he hadj
  rcases central_wide ho h3 hp hadj he with ⟨hk,hk'⟩|⟨hk,hk'⟩
  · exact Or.inl ⟨hk,by omega⟩
  exact Or.inr ⟨hk,(Nat.mul_le_mul_left _ h1).trans_lt
    (hk'.trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)))⟩
#print axioms odd_length_bound
