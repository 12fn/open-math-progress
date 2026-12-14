import ValueUp
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {F G H₁ J₁ : ℕ → ℕ} {R₁ : ℕ}
variable {Q T : ℕ → ℕ} {P : ℕ → ℕ → Prop}
variable {S : Finset ℕ} {H₂ : ℕ → ℕ}
variable {f g : ℕ → ℕ} {t₁ t₂ : ℕ → ℕ} {marks : ℕ → ℕ → ℕ}
variable {I : Finset (ℕ × ℕ)} {Z₁ : ℕ × ℕ → ℕ → ℕ} {P₁ : ℕ → ℕ → ℕ}
variable {E T₁ : Finset ℕ} {a₁ a₂ a₃ a₄ : ℕ}
variable {W₁ : ℕ → Finset ℕ}

structure Deficient (W : ℕ → Finset ℕ) (T : Finset ℕ) : Prop where
  short : (T.biUnion W).card < T.card
  proper : ∀ U : Finset ℕ, U ⊂ T → U.card ≤ (U.biUnion W).card

lemma find_deficient (hs : (S.biUnion W₁).card < S.card) :
    ∃ E ⊆ S, Deficient W₁ E := by
  let F := S.powerset.filter (fun U => (U.biUnion W₁).card < U.card)
  obtain ⟨E,he,hm⟩ := Finset.exists_min_image F Finset.card
    ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),hs⟩⟩
  obtain ⟨he,hf⟩ := Finset.mem_filter.mp he
  have hi := Finset.mem_powerset.mp he
  refine ⟨E,hi,hf,fun U hu => le_of_not_gt fun hlt => ?_⟩
  exact (Finset.card_lt_card hu).not_ge (hm U
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hu.1.trans hi),hlt⟩))

lemma Deficient.nonempty (h : Deficient W₁ S) : S.Nonempty :=
  Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h.short)

lemma Deficient.erase_eq (h : Deficient W₁ S) (hi : i ∈ S) :
    (S.erase i).biUnion W₁ = S.biUnion W₁ ∧ (S.biUnion W₁).card + 1 = S.card := by
  have hin : (S.erase i).biUnion W₁ ⊆ S.biUnion W₁ := by
    intro m hm
    obtain ⟨j,hj,hmem⟩ := Finset.mem_biUnion.mp hm
    exact Finset.mem_biUnion.mpr ⟨j,(Finset.mem_erase.mp hj).2,hmem⟩
  have hle := h.proper _ (Finset.erase_ssubset hi)
  rw [Finset.card_erase_of_mem hi] at hle
  have h1 := Finset.card_le_card hin
  have h2 := h.short
  exact ⟨Finset.eq_of_subset_of_card_le hin (by omega),by omega⟩

lemma Deficient.shared (h : Deficient W₁ S) (hi : i ∈ S) (hm : m ∈ W₁ i) :
    ∃ j ∈ S, j ≠ i ∧ m ∈ W₁ j := by
  have hm' := Finset.mem_biUnion.mpr (show ∃ j ∈ S, m ∈ W₁ j from ⟨i,hi,hm⟩)
  rw [← (h.erase_eq hi).1] at hm'
  obtain ⟨j,hj,hh⟩ := Finset.mem_biUnion.mp hm'
  exact ⟨j,(Finset.mem_erase.mp hj).2,(Finset.mem_erase.mp hj).1,hh⟩

#print axioms Deficient.shared

lemma Deficient.light (h : Deficient W₁ S) (hd : 0 < d)
    (hm : ∀ m ∈ S.biUnion W₁, (S.filter fun i => m ∈ W₁ i).card ≤ d) :
    ∃ i ∈ S, (W₁ i).card < d := by
  have he (i) (hi : i ∈ S) :
      (W₁ i).card = ∑ m ∈ S.biUnion W₁, if m ∈ W₁ i then 1 else 0 := by
    have hin : W₁ i ⊆ S.biUnion W₁ := fun m h => Finset.mem_biUnion.mpr ⟨i,hi,h⟩
    have hf : (S.biUnion W₁).filter (fun m => m ∈ W₁ i) = W₁ i := by
      ext m
      simp only [Finset.mem_filter,and_iff_right_iff_imp]
      exact fun h => hin h
    rw [Finset.sum_boole,hf,Nat.cast_id]
  have hh : ∑ i ∈ S, (W₁ i).card ≤ ∑ _m ∈ S.biUnion W₁, d := by
    rw [Finset.sum_congr rfl he,Finset.sum_comm]
    exact Finset.sum_le_sum fun m hmem => by
      rw [Finset.sum_boole,Nat.cast_id]
      exact hm _ hmem
  by_contra! hn
  have hl := (Finset.sum_le_sum hn).trans hh
  rw [Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul] at hl
  exact (Nat.mul_lt_mul_of_pos_right h.short hd).not_ge hl

lemma count_with_small (hm : 0 < m) (ht : t.Prime) (hd : t ∣ m)
    (S : Finset ℕ) (h : ∀ p ∈ S, p.Prime ∧ p ∣ m ∧ m ≤ p^l ∧ t < p)
    (hl : 2 ≤ l) : S.card ≤ l-1 := by
  rcases S.eq_empty_or_nonempty with h0|hs
  · simp [h0]
  let d := S.min' hs
  have hd' := h d (S.min'_mem hs)
  have ht' : t ∉ S := fun hmem => (lt_irrefl t) (h t hmem).2.2.2
  have hsub : insert t S ⊆ m.primeFactors :=
    Finset.insert_subset (Nat.mem_primeFactors.mpr ⟨ht,hd,hm.ne'⟩)
      (fun p hp => Nat.mem_primeFactors.mpr ⟨(h p hp).1,(h p hp).2.1,hm.ne'⟩)
  have hle : d^S.card ≤ ∏ p ∈ S, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' (fun p hp => S.min'_le p hp)
  have hgt : 0 < ∏ p ∈ S, p := (pow_pos hd'.1.pos _).trans_le hle
  have hb := Nat.le_of_dvd hm ((Finset.prod_dvd_prod_of_subset _ _ id hsub).trans
    (Nat.prod_primeFactors_dvd m))
  rw [Finset.prod_insert ht'] at hb
  have hlt : d^S.card < d^l := hle.trans_lt
    ((lt_mul_of_one_lt_left hgt ht.one_lt).trans_le (hb.trans hd'.2.2.1))
  have := (Nat.pow_lt_pow_iff_right hd'.1.one_lt).mp hlt
  omega

#print axioms count_with_small
