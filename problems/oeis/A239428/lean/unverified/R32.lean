import Bundle2
namespace A239428.Translates
open Finset

def retain (T : Finset ℕ) (R : ℕ → Finset ℕ) (x : ℕ) := T.filter (fun t => x ∈ R t)

theorem incident (D T : Finset ℕ) (R : ℕ → Finset ℕ) :
    ∑ x ∈ D, (retain T R x).card = ∑ t ∈ T, (R t ∩ D).card := by
  simp only [retain,card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [← sum_filter,filter_mem_eq_inter,inter_comm]

theorem select_one {T U E : Finset ℕ} {s F : ℕ} {R : ℕ → Finset ℕ}
    (hh : ∀ t ∈ T, R t ⊆ E ∧ E.card^2 ≤ 4*F*(R t).card ∧ 2*s ≤ (R t).card)
    (hu : U.card < s) (hs : s ≤ E.card) (he : 0 < E.card) :
    ∃ x ∈ E \ U, E.card*T.card ≤ 8*F*(retain T R x).card := by
  let D := E \ U
  have hd : D.Nonempty := by
    apply card_pos.mp
    have := le_card_sdiff U E
    unfold D
    omega
  have h₁ (t) (ht : t ∈ T) : E.card^2 ≤ 8*F*(R t ∩ D).card := by
    obtain ⟨hr,hh,hh'⟩ := hh t ht
    have h₂ : R t \ U ⊆ R t ∩ D := by
      intro i hi
      obtain ⟨hi,h'⟩ := mem_sdiff.mp hi
      exact mem_inter.mpr ⟨hi,mem_sdiff.mpr ⟨hr hi,h'⟩⟩
    have h₃ := (le_card_sdiff U (R t)).trans (card_le_card h₂)
    have h₄ : (R t).card ≤ 2*(R t ∩ D).card := by omega
    linarith only [hh,Nat.mul_le_mul_left F h₄]
  obtain ⟨x,hx,hm⟩ := exists_max_image D (fun i => (retain T R i).card) hd
  have ht := sum_le_sum h₁
  rw [sum_const,smul_eq_mul,← mul_sum,← incident] at ht
  have hv := sum_le_card_nsmul D _ _ hm
  rw [smul_eq_mul] at hv
  have ha := hv.trans (Nat.mul_le_mul_right _ (show D.card ≤ E.card from card_le_card sdiff_subset))
  refine ⟨x,hx,Nat.le_of_mul_le_mul_left ?_ he⟩
  linarith only [ht,Nat.mul_le_mul_left (8*F) ha]

theorem common {T E : Finset ℕ} {s F : ℕ} {R : ℕ → Finset ℕ}
    (hh : ∀ t ∈ T, R t ⊆ E ∧ E.card^2 ≤ 4*F*(R t).card ∧ 2*s ≤ (R t).card)
    (hs : s ≤ E.card) (he : 0 < E.card) (j : ℕ) (hj : j ≤ s) :
    ∃ U ⊆ E, U.card = j ∧ ∃ V ⊆ T, (∀ t ∈ V, U ⊆ R t) ∧
      E.card^j*T.card ≤ (8*F)^j * V.card := by
  induction j with
  | zero => exact ⟨∅,empty_subset _,rfl,T,Subset.rfl,fun _ _ => empty_subset _,by simp⟩
  | succ j ih =>
    obtain ⟨U,hu,hc,V,hv,ha,hb⟩ := ih (by omega)
    obtain ⟨x,hx,ht⟩ := select_one (T := V) (R := R) (fun t h => hh t (hv h))
      (by omega : U.card < s) hs he
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    refine ⟨insert x U,insert_subset hx hu,by rw [card_insert_of_notMem hx',hc],
      retain V R x,(filter_subset ..).trans hv,?_,?_⟩
    · intro t h
      obtain ⟨ht,h'⟩ := mem_filter.mp h
      exact insert_subset h' (ha t ht)
    · rw [pow_succ,pow_succ]
      linarith only [Nat.mul_le_mul_left E.card hb,Nat.mul_le_mul_left ((8*F)^j) ht]
end A239428.Translates
