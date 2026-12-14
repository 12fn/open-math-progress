import RateStart
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v : ℕ} {l : List ℕ}

theorem prime_cube_word {c M : ℕ} (h : Word c l) (hm : 0 < M)
    (ha : ∀ x ∈ l, Nat.Prime x ∧ M < x^3 ∧ x ∣ M) :
    l.length ≤ 3 := by
  have hs : ∀ x ∈ l.toFinset, Nat.Prime x ∧ M < x^3 ∧ x ∣ M := by simpa using ha
  have he : l.toFinset.card ≤ 2 := by
    by_contra! hh
    obtain ⟨S,hS,hc⟩ := exists_subset_card_eq (show 3 ≤ l.toFinset.card by omega)
    have hn : S.Nonempty := card_pos.mp (by omega)
    have hd : ∏ x ∈ S, x ∣ M := by
      apply Finset.prod_primes_dvd
      · exact fun x hx => (hs _ (hS hx)).1.prime
      exact fun x hx => (hs _ (hS hx)).2.2
    have hv : ∏ _x ∈ S, S.min' hn ≤ ∏ x ∈ S, x :=
      prod_le_prod' (fun x hx => min'_le S x hx)
    rw [prod_const,hc] at hv
    exact (hs _ (hS (min'_mem _ _))).2.1.not_ge (hv.trans (Nat.le_of_dvd hm hd))
  apply (h.size l.toFinset (by simp)).trans
  generalize l.toFinset.card = k at *
  interval_cases k <;> decide


theorem Cycle.rate_three (h : Cycle b n) (hu : b < u) (ht : u ≤ v) (hv : v ≤ n)
    (hs : 0 < s)
    (hf : ∀ j, u ≤ j → j < v → 1 < g j → fixedRate b n s t j ∧
      (g j).Prime ∧ rateLevel s t (prevJump b n u) < (g j)^3) :
    J v ≤ J u + 3 := by
  obtain ⟨l,hl,hw⟩ := h.full_record hu ht hv
  have hd := (h.rate_run hl hu hv (s:=s) (t:=t) (fun j hj hj' hg => (hf j hj hj' hg).1)).2
  have hp : 0 < rateLevel s t (prevJump b n u) := by
    apply Nat.add_pos_left
    exact Nat.mul_pos hs (by unfold X;omega)
  have hh := prime_cube_word hw hp (by
    intro x hx
    obtain ⟨j,hj,hj',hg,rfl⟩ := hl.mem hx
    obtain ⟨_,h₁,h₂⟩ := hf _ hj hj' hg
    exact ⟨h₁,h₂,hd _ hx⟩)
  rw [hl.size]
  omega

end ZeroSpacing

