import LocalGeometry
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem degree_one_of_turn_fixed {M : MapData} {d : Fin M.size} (hd : M.turn d = d) :
    degree M d = 1 := by
  have hh : orbit M.turn d = {d} := by
    ext e
    rw [mem_orbit,Finset.mem_singleton]
    constructor
    · intro h
      exact (h.eq_of_left hd).symm
    · rintro rfl
      exact Equiv.Perm.SameCycle.refl _ _
  simp [degree,hh]

theorem turn_ne_self {M : MapData} {w : List ℕ} (h : IsPatch w M) (d : Fin M.size) :
    M.turn d ≠ d := by
  intro hd
  have h1 := degree_one_of_turn_fixed hd
  have h23 := h.2.2.2.2.2.2.2.2.1 d
  omega

theorem edge_faces_distinct {M : MapData} {w : List ℕ} (h : IsPatch w M) (d : Fin M.size) :
    ¬ (face M).SameCycle d (M.flip d) := by
  intro hc
  have hc' : (face M).SameCycle d (M.turn d) := by
    simpa only [face,Equiv.Perm.mul_apply,(h.1 d).1] using hc.apply_right
  have hh := h.2.2.2.2.2.2.2.1 d (M.turn d) hc'
    (Equiv.Perm.SameCycle.refl M.turn d).apply_right
  exact turn_ne_self h d hh.symm

theorem opposite_exterior_face_inside {M : MapData} {w : List ℕ} (h : IsPatch w M)
    {d : Fin M.size} (hd : d ∈ outside M) : orbit (face M) (M.flip d) ∈ inside M := by
  apply Finset.mem_erase.mpr
  refine ⟨?_,orbit_mem_orbits _ _⟩
  intro he
  have hc : (face M).SameCycle M.root (M.flip d) := by
    apply mem_orbit.mp
    change M.flip d ∈ outside M
    rw [← he]
    exact self_mem_orbit _ _
  exact edge_faces_distinct h d ((mem_orbit.mp hd).symm.trans hc)

theorem outer_chain_inner_face_bound {M : MapData} {w : List ℕ} (h : IsPatch w M)
    {d : Fin M.size} (hd : d ∈ outside M) (k : ℕ) (hk : k < (outside M).card)
    (hdeg : ∀ j, 0<j → j≤k → degree M ((face M ^ j) d) = 2) :
    k+1 ≤ (orbit (face M) (M.flip d)).card := by
  have hc : orbit (face M) d = outside M := by
    exact orbit_eq_iff.mpr (mem_orbit.mp hd).symm
  let f : Fin (k+1) → {e // e ∈ orbit (face M) (M.flip d)} := fun i =>
    ⟨M.flip ((face M ^ i.val) d), mem_orbit.mpr
      (same_inner_face_along_boundary_chain (fun d => (h.1 d).1) d i.val
        (fun j hj hij => hdeg j hj (by omega)))⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hh : ((face M)^i.val) d = ((face M)^j.val) d :=
      M.flip.injective (congrArg Subtype.val hij)
    have hcard : (orbit (face M) d).card = (outside M).card := congrArg Finset.card hc
    have hhi := orbit_pow_injective (face M) d
      (a₁ := ⟨i.val,by omega⟩) (a₂ := ⟨j.val,by omega⟩) hh
    have heq : i.val = j.val := congrArg (fun x : Fin (orbit (face M) d).card => x.val) hhi
    exact Fin.ext heq
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective f hf

theorem outer_degree_two_chain_le_five {M : MapData} {w : List ℕ} (h : IsPatch w M)
    {d : Fin M.size} (hd : d ∈ outside M) (k : ℕ) (hk : k < (outside M).card)
    (hdeg : ∀ j, 0<j → j≤k → degree M ((face M ^ j) d) = 2) : k ≤ 5 := by
  have hb := outer_chain_inner_face_bound h hd k hk hdeg
  have hs := h.2.2.2.2.2.2.2.2.2.1 _ (opposite_exterior_face_inside h hd)
  omega

end OMA.A198014Work
