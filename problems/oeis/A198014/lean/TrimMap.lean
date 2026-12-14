import DeleteDarts
import Rigidity
namespace OMA.A198014Work
open OMA.S_oeis_a198014

abbrev RetainedDarts (M : MapData) (xs : List (Fin M.size)) := {d : Fin M.size // d∉xs}

noncomputable def retainedEquiv (M : MapData) (xs : List (Fin M.size)) :
    RetainedDarts M xs ≃ Fin (Fintype.card (RetainedDarts M xs)) := Fintype.equivFin _

noncomputable abbrev trimMap (M : MapData) (xs : List (Fin M.size))
    (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs) : MapData where
  size := Fintype.card (RetainedDarts M xs)
  flip := (retainedEquiv M xs).symm.trans
    ((M.flip.subtypePerm (fun d => not_congr (hf d))).trans (retainedEquiv M xs))
  turn := (retainedEquiv M xs).symm.trans
    ((deleteCyclePointsRestrict xs M.turn).trans (retainedEquiv M xs))
  root := retainedEquiv M xs r

noncomputable def trimDart (M : MapData) (xs : List (Fin M.size))
    (d : Fin (Fintype.card (RetainedDarts M xs))) : Fin M.size :=
  ((retainedEquiv M xs).symm d).val

theorem trimDart_injective (M : MapData) (xs : List (Fin M.size)) : Function.Injective (trimDart M xs) := by
  intro d e hde
  exact (retainedEquiv M xs).symm.injective (Subtype.ext hde)

theorem trimDart_retained (M : MapData) (xs : List (Fin M.size))
    (d : Fin (Fintype.card (RetainedDarts M xs))) : trimDart M xs d ∉ xs :=
  ((retainedEquiv M xs).symm d).property

theorem trimDart_flip (M : MapData) (xs : List (Fin M.size))
    (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs)
    (d : Fin (trimMap M xs hf r).size) :
    trimDart M xs ((trimMap M xs hf r).flip d)=M.flip (trimDart M xs d) := by
  simp only [trimDart,trimMap,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.Perm.subtypePerm_apply]

theorem conjugated_sameCycle {α β : Type*} [Finite α] [Finite β]
    (e : α ≃ β) (p : Equiv.Perm α) (a b : β) :
    Equiv.Perm.SameCycle (e.symm.trans (p.trans e)) a b ↔ p.SameCycle (e.symm a) (e.symm b) := by
  constructor
  · apply commuting_sameCycle _ _ e.symm
    intro d
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  · intro hh
    have hs := commuting_sameCycle p (e.symm.trans (p.trans e)) e
      (fun d => by simp only [Equiv.trans_apply,Equiv.symm_apply_apply]) hh
    simpa only [Equiv.apply_symm_apply] using hs

theorem trimDart_turn_cycle (M : MapData) (xs : List (Fin M.size))
    (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs)
    (d e : Fin (trimMap M xs hf r).size) :
    (trimMap M xs hf r).turn.SameCycle d e ↔ M.turn.SameCycle (trimDart M xs d) (trimDart M xs e) := by
  rw [conjugated_sameCycle,deleteCyclePointsRestrict_sameCycle]
  rfl

theorem trimMap_flip {M : MapData} {w : List ℕ} (hM : IsPatch w M)
    (xs : List (Fin M.size)) (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs) :
    ∀ d, (trimMap M xs hf r).flip ((trimMap M xs hf r).flip d)=d ∧ (trimMap M xs hf r).flip d≠d := by
  intro d
  constructor
  · apply trimDart_injective M xs
    rw [trimDart_flip,trimDart_flip,(hM.1 (trimDart M xs d)).1]
  · intro hh
    have he := congrArg (trimDart M xs) hh
    rw [trimDart_flip] at he
    exact (hM.1 _).2 he

theorem trimMap_no_loops {M : MapData} {w : List ℕ} (hM : IsPatch w M)
    (xs : List (Fin M.size)) (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs) :
    ∀ d, ¬(trimMap M xs hf r).turn.SameCycle d ((trimMap M xs hf r).flip d) := by
  intro d hh
  rw [trimDart_turn_cycle,trimDart_flip] at hh
  exact hM.2.1 _ hh

theorem trimMap_simple {M : MapData} {w : List ℕ} (hM : IsPatch w M)
    (xs : List (Fin M.size)) (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs) :
    ∀ d e, (trimMap M xs hf r).turn.SameCycle d e →
      (trimMap M xs hf r).turn.SameCycle ((trimMap M xs hf r).flip d) ((trimMap M xs hf r).flip e) → d=e := by
  intro d e hv he
  rw [trimDart_turn_cycle] at hv
  rw [trimDart_turn_cycle,trimDart_flip,trimDart_flip] at he
  exact trimDart_injective M xs (hM.2.2.1 _ _ hv he)

theorem trimMap_degree_le (M : MapData) (xs : List (Fin M.size))
    (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs)
    (d : Fin (trimMap M xs hf r).size) : degree (trimMap M xs hf r) d≤degree M (trimDart M xs d) := by
  unfold degree
  apply Finset.card_le_card_of_injOn (trimDart M xs)
  · intro e he
    change e ∈ orbit (trimMap M xs hf r).turn d at he
    change trimDart M xs e ∈ orbit M.turn (trimDart M xs d)
    rw [mem_orbit] at he ⊢
    exact (trimDart_turn_cycle M xs hf r d e).mp he
  · exact (trimDart_injective M xs).injOn

theorem trimMap_adjacent (M : MapData) (xs : List (Fin M.size))
    (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs)
    (d e : Fin (trimMap M xs hf r).size) :
    adjacent (trimMap M xs hf r) d e ↔ adjacent M (trimDart M xs d) (trimDart M xs e) := by
  unfold adjacent
  rw [trimDart_turn_cycle]
  have hh : (trimMap M xs hf r).flip d=e ↔ M.flip (trimDart M xs d)=trimDart M xs e := by
    rw [← trimDart_flip M xs hf r d]
    exact (trimDart_injective M xs).eq_iff.symm
  rw [hh]

theorem trimMap_avoiding (M : MapData) (xs : List (Fin M.size))
    (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs)
    (v d e : Fin (trimMap M xs hf r).size) :
    avoiding (trimMap M xs hf r) v d e ↔ avoiding M (trimDart M xs v) (trimDart M xs d) (trimDart M xs e) := by
  unfold avoiding
  rw [trimDart_turn_cycle,trimDart_turn_cycle,trimMap_adjacent]

theorem trimMap_orbit_image (M : MapData) (xs : List (Fin M.size))
    (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs)
    (d : Fin (trimMap M xs hf r).size) :
    (orbit (trimMap M xs hf r).turn d).image (trimDart M xs)=
      (orbit M.turn (trimDart M xs d)).filter (fun e => e∉xs) := by
  ext e
  rw [Finset.mem_image,Finset.mem_filter,mem_orbit]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨(trimDart_turn_cycle M xs hf r d a).mp (mem_orbit.mp ha),trimDart_retained M xs a⟩
  · rintro ⟨he,hkeep⟩
    let a := retainedEquiv M xs ⟨e,hkeep⟩
    have ha : trimDart M xs a=e := by simp only [trimDart,a,Equiv.symm_apply_apply]
    refine ⟨a,mem_orbit.mpr ((trimDart_turn_cycle M xs hf r d a).mpr ?_),ha⟩
    rwa [ha]

theorem trimMap_degree (M : MapData) (xs : List (Fin M.size))
    (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs)
    (d : Fin (trimMap M xs hf r).size) :
    degree (trimMap M xs hf r) d=
      ((orbit M.turn (trimDart M xs d)).filter (fun e => e∉xs)).card := by
  rw [← trimMap_orbit_image M xs hf r d,Finset.card_image_of_injective _ (trimDart_injective M xs)]
  rfl

theorem trimMap_size (M : MapData) (xs : List (Fin M.size))
    (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs) :
    (trimMap M xs hf r).size=M.size-xs.toFinset.card := by
  change Fintype.card {d : Fin M.size // d∉xs}=M.size-xs.toFinset.card
  rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_subtype]
  congr 1
  congr 1
  ext d
  simp

end OMA.A198014Work
