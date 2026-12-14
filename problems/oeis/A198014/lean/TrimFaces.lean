import TrimMap
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem trimDart_turn (M : MapData) (xs : List (Fin M.size))
    (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs)
    (d : Fin (trimMap M xs hf r).size) :
    trimDart M xs ((trimMap M xs hf r).turn d)=deleteCyclePoints xs M.turn (trimDart M xs d) := by
  simp only [trimDart,trimMap,Equiv.trans_apply,Equiv.symm_apply_apply,
    deleteCyclePointsRestrict,Equiv.Perm.subtypePerm_apply]

theorem trimDart_face_of_retained (M : MapData) (xs : List (Fin M.size))
    (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs)
    (d : Fin (trimMap M xs hf r).size) (hkeep : face M (trimDart M xs d)∉xs) :
    trimDart M xs (face (trimMap M xs hf r) d)=face M (trimDart M xs d) := by
  change trimDart M xs ((trimMap M xs hf r).turn ((trimMap M xs hf r).flip d))=face M (trimDart M xs d)
  rw [trimDart_turn,trimDart_flip]
  apply deleteCyclePoints_apply_of_retained xs M.turn
  · exact fun hh => trimDart_retained M xs d ((hf _).mp hh)
  · exact hkeep

theorem trimDart_face_pow (M : MapData) (xs : List (Fin M.size))
    (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs)
    (d : Fin (trimMap M xs hf r).size)
    (hkeep : ∀ e ∈ orbit (face M) (trimDart M xs d), e∉xs) (k : ℕ) :
    trimDart M xs ((face (trimMap M xs hf r)^k) d)=(face M^k) (trimDart M xs d) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    have hh : face M (trimDart M xs ((face (trimMap M xs hf r)^k) d))∉xs := by
      rw [ih]
      exact hkeep _ (mem_orbit.mpr ((Equiv.Perm.SameCycle.refl (face M) _).pow_right).apply_right)
    rw [trimDart_face_of_retained M xs hf r _ hh,ih,pow_succ',Equiv.Perm.mul_apply]

theorem trimDart_face_cycle_of_retained (M : MapData) (xs : List (Fin M.size))
    (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs)
    (d e : Fin (trimMap M xs hf r).size)
    (hkeep : ∀ a ∈ orbit (face M) (trimDart M xs d), a∉xs) :
    (face (trimMap M xs hf r)).SameCycle d e ↔ (face M).SameCycle (trimDart M xs d) (trimDart M xs e) := by
  constructor
  · intro hh
    obtain ⟨k,hke⟩ := hh.exists_nat_pow_eq
    rw [← hke,trimDart_face_pow M xs hf r d hkeep]
    exact (Equiv.Perm.SameCycle.refl _ _).pow_right
  · intro hh
    obtain ⟨k,hke⟩ := hh.exists_nat_pow_eq
    have heq : (face (trimMap M xs hf r)^k) d=e := by
      apply trimDart_injective M xs
      rw [trimDart_face_pow M xs hf r d hkeep,hke]
    rw [← heq]
    exact (Equiv.Perm.SameCycle.refl _ _).pow_right

theorem trimMap_face_orbit_image (M : MapData) (xs : List (Fin M.size))
    (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs)
    (d : Fin (trimMap M xs hf r).size)
    (hkeep : ∀ a ∈ orbit (face M) (trimDart M xs d), a∉xs) :
    (orbit (face (trimMap M xs hf r)) d).image (trimDart M xs)=orbit (face M) (trimDart M xs d) := by
  ext e
  rw [Finset.mem_image,mem_orbit]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact (trimDart_face_cycle_of_retained M xs hf r d a hkeep).mp (mem_orbit.mp ha)
  · intro he
    have hret := hkeep e (mem_orbit.mpr he)
    let a := retainedEquiv M xs ⟨e,hret⟩
    have ha : trimDart M xs a=e := by simp only [trimDart,a,Equiv.symm_apply_apply]
    refine ⟨a,mem_orbit.mpr ((trimDart_face_cycle_of_retained M xs hf r d a hkeep).mpr ?_),ha⟩
    rwa [ha]

theorem trimMap_face_card (M : MapData) (xs : List (Fin M.size))
    (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs)
    (d : Fin (trimMap M xs hf r).size)
    (hkeep : ∀ a ∈ orbit (face M) (trimDart M xs d), a∉xs) :
    (orbit (face (trimMap M xs hf r)) d).card=(orbit (face M) (trimDart M xs d)).card := by
  rw [← trimMap_face_orbit_image M xs hf r d hkeep,
    Finset.card_image_of_injective _ (trimDart_injective M xs)]

theorem trimDart_face_skip_one (M : MapData) (xs : List (Fin M.size))
    (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs)
    (d : Fin (trimMap M xs hf r).size)
    (hdel : face M (trimDart M xs d)∈xs) (hkeep : M.turn (face M (trimDart M xs d))∉xs) :
    trimDart M xs (face (trimMap M xs hf r) d)=M.turn (face M (trimDart M xs d)) := by
  change trimDart M xs ((trimMap M xs hf r).turn ((trimMap M xs hf r).flip d))=M.turn (face M (trimDart M xs d))
  rw [trimDart_turn,trimDart_flip]
  apply deleteCyclePoints_skip_one xs M.turn
  · exact fun hh => trimDart_retained M xs d ((hf _).mp hh)
  · exact hdel
  · exact hkeep

end OMA.A198014Work
