import BestA
import BestB

open Finset

namespace DetectorPlacement

lemma occupancy_lift {N : ℕ} (hN : 9 ≤ N) (g : Fin 9 → Fin 9) (l : List ℕ) (hl : l.length ≤ 9)
    (h0 : ∀ x ∈ l, x ≠ 0) (h : nz (occupancy g) = l) (hs : l.Pairwise (· ≥ ·)) :
    (occupancy (lift hN g)).sort (· ≥ ·) = l ++ List.replicate (N - l.length) 0 := by
  have h1 : occupancy (lift hN g) = ((l ++ List.replicate (N - l.length) 0 : List ℕ) : Multiset ℕ) := by
    apply eq_of_nz
    · rw [card_occupancy]; simp; omega
    · rw [nz_occupancy_lift, h]
      unfold nz
      rw [Multiset.filter_coe, List.filter_append, List.filter_eq_self.2 (by simpa using h0)]
      simp
  apply List.Perm.eq_of_pairwise (le := (· ≥ ·)) (fun a b _ _ h1 h2 => le_antisymm h2 h1)
    (Multiset.pairwise_sort _ _)
  · rw [List.pairwise_append]
    refine ⟨hs, by simp [List.pairwise_replicate], ?_⟩
    intro a _ b hb
    rw [(List.mem_replicate.1 hb).2]; exact Nat.zero_le _
  · rw [← Multiset.coe_eq_coe, Multiset.sort_eq, h1]

/-- **Conjecture 5.1 of arXiv:1109.5466 is false for `M = 9` and every `N ≥ 9`.** -/
theorem not_conjecture51_nine (N : ℕ) (hN : 9 ≤ N) : ¬ Conjecture51 9 N := by
  rintro ⟨O, hO, hopt⟩
  obtain ⟨u, hu, huO⟩ := hopt ((5 : ℕ) / 24) ((8 : ℕ) / 24) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨w, hw, hwO⟩ := hopt ((8 : ℕ) / 24) ((23 : ℕ) / 24) (by norm_num) (by norm_num) (by norm_num)
  have hA := optimal_occupancy hN 5 19 8 16 rfl rfl gA (by decide) bestA u hu
  have hB := optimal_occupancy hN 8 16 23 1 rfl rfl gB (by decide) bestB w hw
  have sA := occupancy_lift hN gA [3, 2, 1, 1, 1, 1] (by decide) (by decide) (by decide +kernel) (by decide)
  have sB := occupancy_lift hN gB [2, 2, 2, 2, 1] (by decide) (by decide) (by decide +kernel) (by decide)
  rw [hA] at huO
  rw [hB] at hwO
  rcases hO _ huO _ hwO with h | h
  · have := h.2 4
    simp [topSum, sA, sB] at this
  · have := h.2 1
    simp [topSum, sA, sB] at this

/-! ### Sanity checks: the definitions are not vacuous -/

/-- An optimal placement always exists, so the refutation is not an artefact of `IsOptimal` being empty. -/
theorem exists_isOptimal {M N : ℕ} (hN : 0 < N) (f d : ℝ) : ∃ u : Fin M → Fin N, IsOptimal f d u := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨p, hp⟩ := Finite.exists_min
    (fun p : (Fin M → Fin N) × ((Fin M → Bool) → Fin N) => errorProb f d p.1 p.2)
  exact ⟨p.1, p.2, fun u' δ' => hp (u', δ')⟩

/-- With one detector the conjecture holds, so `Conjecture51` is satisfiable. -/
theorem conjecture51_one (N : ℕ) (hN : 0 < N) : Conjecture51 1 N := by
  have hocc : ∀ u w : Fin 1 → Fin N, occupancy u = occupancy w := by
    intro u w
    have h : ∀ i, u 0 = Equiv.swap (u 0) (w 0) i ↔ w 0 = i := by
      intro i
      rw [← (Equiv.swap (u 0) (w 0)).injective.eq_iff]
      simp
    unfold occupancy
    conv_lhs => rw [← Multiset.map_univ_val_equiv (Equiv.swap (u 0) (w 0)), Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    simp only [Function.comp]
    congr 1
    ext k
    have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    simpa using h i
  refine ⟨Set.range (occupancy (M := 1) (N := N)), ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩ _ ⟨w, rfl⟩
    exact Or.inl ⟨by rw [hocc u w], fun k => by rw [hocc u w]⟩
  · intro f d _ _ _
    obtain ⟨u, hu⟩ := exists_isOptimal (M := 1) hN f d
    exact ⟨u, hu, u, rfl⟩

end DetectorPlacement

#print axioms DetectorPlacement.not_conjecture51_nine
#print axioms DetectorPlacement.exists_isOptimal
#print axioms DetectorPlacement.conjecture51_one
