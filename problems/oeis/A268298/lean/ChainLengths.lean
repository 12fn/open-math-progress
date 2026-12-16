import ChainMain
open Finset OMA.S_oeis_a268298
namespace A268298

lemma half_split {L A B s : ℕ} (hl : 0 < L)
    (h : ∀ q : ℕ, q.Prime → q ∣ L → A ≤ q ∧ q ≤ B)
    (hn : L.primeFactorsList.length=2*s) :
    ∃ f g : ℕ, f*g=L ∧ A^s ≤ f ∧ A^s ≤ g := by
  let l := L.primeFactorsList
  have h0 : l.length = 2*s := hn
  refine ⟨(l.take s).prod,(l.drop s).prod,?_,?_,?_⟩
  · rw [← List.prod_append,List.take_append_drop]
    exact Nat.prod_primeFactorsList hl.ne'
  · have hh := list_product_bounds (A:=A) (B:=B) (l.take s) (fun x hx =>
      h x (Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_take hx))
        (Nat.dvd_of_mem_primeFactorsList (List.mem_of_mem_take hx)))
    rw [List.length_take,h0,min_eq_left (by omega : s ≤ 2*s)] at hh
    exact hh.1
  · have hh := list_product_bounds (A:=A) (B:=B) (l.drop s) (fun x hx =>
      h x (Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_drop hx))
        (Nat.dvd_of_mem_primeFactorsList (List.mem_of_mem_drop hx)))
    rw [List.length_drop,h0,show 2*s-s=s by omega] at hh
    exact hh.1

lemma length_blocks {L A B s r t f g : ℕ} (hl : 0 < L) (ht : 0 < t) (hb : 0 < B)
    (h : ∀ q : ℕ, q.Prime → q ∣ L → A ≤ q ∧ q ≤ B)
    (hn : L.primeFactorsList.length=2*(s+1)) (he : f*g=L) :
    2^r*min (t*g) f ≤ 2^r*(t*B^s) ∨
      (A^(s+1) ≤ f ∧ f ≤ B^(s+1) ∧ A^(s+1) ≤ g ∧ g ≤ B^(s+1)) := by
  have hf := Nat.pos_of_mul_pos_right (he.symm ▸ hl : 0 < f*g)
  have hg := Nat.pos_of_mul_pos_left (he.symm ▸ hl : 0 < f*g)
  obtain ⟨h0,h1,h2,h3,h4⟩ := factor_lengths hf hg he h
  rw [hn] at h0
  by_cases hu : f.primeFactorsList.length ≤ s
  · exact .inl (Nat.mul_le_mul_left _ ((min_le_right _ _).trans
      ((h2.trans (Nat.pow_le_pow_right hb hu)).trans (Nat.le_mul_of_pos_left _ ht))))
  by_cases hv : g.primeFactorsList.length ≤ s
  · exact .inl (Nat.mul_le_mul_left _ ((min_le_left _ _).trans
      (Nat.mul_le_mul_left _ (h4.trans (Nat.pow_le_pow_right hb hv)))))
  rw [show f.primeFactorsList.length=s+1 by omega] at h1 h2
  rw [show g.primeFactorsList.length=s+1 by omega] at h3 h4
  exact .inr ⟨h1,h2,h3,h4⟩
