import RimCounting
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem outside_pow_ne {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    {d : Fin M.size} (hd : d ∈ outside M) {j : ℕ} (hj : 0<j) (hjL : j<6*n+7) :
    (face M^j) d≠d := by
  intro hh
  have hdiv := (orbit_isCycleOn (face M) M.root).pow_apply_eq hd |>.mp hh
  change (outside M).card ∣ j at hdiv
  rw [outside_card_boundary h] at hdiv
  have hle := Nat.le_of_dvd hj hdiv
  omega

theorem corner_face_edges {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) {e : Fin M.size} (he : e ∈ boundaryCorners M) :
    ((orbit (face M) (M.flip e)).filter (RimEdge M))=
      {M.flip (face M e),M.flip e,M.flip ((face M).symm e)} := by
  obtain ⟨heo,he2,he12⟩ := Finset.mem_filter.mp he
  have hf (d : Fin M.size) := (h.1 d).1
  have ha : face M (M.flip (face M e))=M.flip e := by
    simpa only [Equiv.symm_apply_apply] using inner_face_step_at_degree_two hf he12
  have hb : face M (M.flip e)=M.flip ((face M).symm e) := inner_face_step_at_degree_two hf he2
  have hsub : ({M.flip (face M e),M.flip e,M.flip ((face M).symm e)} : Finset (Fin M.size)) ⊆
      (orbit (face M) (M.flip e)).filter (RimEdge M) := by
    intro d hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · apply Finset.mem_filter.mpr
      refine ⟨mem_orbit.mpr ?_,?_⟩
      · have hh := (Equiv.Perm.SameCycle.refl (face M) (M.flip (face M e))).apply_left
        rwa [ha] at hh
      · change M.flip (M.flip (face M e)) ∈ outside M
        rw [hf]
        exact outside_apply heo
    · exact Finset.mem_filter.mpr ⟨self_mem_orbit _ _,by change M.flip (M.flip e) ∈ outside M; rwa [hf]⟩
    · apply Finset.mem_filter.mpr
      refine ⟨mem_orbit.mpr ?_,?_⟩
      · rw [← hb]
        exact (Equiv.Perm.SameCycle.refl _ _).apply_right
      · change M.flip (M.flip ((face M).symm e)) ∈ outside M
        rw [hf]
        exact outside_symm_apply heo
  have h01 : M.flip (face M e)≠M.flip e := by
    intro hh
    exact outside_pow_ne h heo (by decide : 0<1) (by omega) (M.flip.injective hh)
  have h12 : M.flip e≠M.flip ((face M).symm e) := by
    intro hh
    have hhe := congrArg (face M) (M.flip.injective hh)
    rw [(face M).apply_symm_apply] at hhe
    exact outside_pow_ne h heo (by decide : 0<1) (by omega) hhe
  have h02 : M.flip (face M e)≠M.flip ((face M).symm e) := by
    intro hh
    have hhe := congrArg (face M) (M.flip.injective hh)
    rw [(face M).apply_symm_apply] at hhe
    exact outside_pow_ne h heo (by decide : 0<2) (by omega) hhe
  have hcard : ({M.flip (face M e),M.flip e,M.flip ((face M).symm e)} : Finset (Fin M.size)).card=3 := by
    simp [h01,h12,h02]
  apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
  have hc := inner_face_rim_card h hn (opposite_exterior_face_inside h heo)
    (show RimEdge M (M.flip e) by change M.flip (M.flip e) ∈ outside M; rwa [hf])
  omega

theorem corner_face_unique {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) {e g : Fin M.size}
    (he : e ∈ boundaryCorners M) (hg : g ∈ boundaryCorners M)
    (hF : orbit (face M) (M.flip e)=orbit (face M) (M.flip g)) : e=g := by
  have hge : M.flip g ∈ (orbit (face M) (M.flip e)).filter (RimEdge M) := by
    rw [hF]
    exact Finset.mem_filter.mpr ⟨self_mem_orbit _ _,by
      change M.flip (M.flip g) ∈ outside M
      rw [(h.1 g).1]
      exact (Finset.mem_filter.mp hg).1⟩
  rw [corner_face_edges h hn he] at hge
  simp only [Finset.mem_insert,Finset.mem_singleton,M.flip.injective.eq_iff] at hge
  obtain ⟨heo,he0,he1⟩ := Finset.mem_filter.mp he
  obtain ⟨hgo,hg0,hg1⟩ := Finset.mem_filter.mp hg
  obtain ⟨_,h222,_⟩ := patch_boundary_pattern h hn
  rcases hge with rfl | hh | hh
  · exact False.elim (h222 e heo he0 he1 hg1)
  · exact hh.symm
  · have hfe : face M g=e := by rw [hh,(face M).apply_symm_apply]
    have hh' := h222 g hgo hg0 hg1
    rw [hfe] at hh'
    exact False.elim (hh' he1)

theorem corner_face_three {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) {e : Fin M.size} (he : e ∈ boundaryCorners M) :
    orbit (face M) (M.flip e) ∈ threeRimFaces M := by
  apply Finset.mem_filter.mpr
  refine ⟨opposite_exterior_face_inside h (Finset.mem_filter.mp he).1,?_⟩
  have ha := corner_face_edges h hn he
  have hc := inner_face_rim_card h hn (opposite_exterior_face_inside h (Finset.mem_filter.mp he).1)
    (show RimEdge M (M.flip e) by change M.flip (M.flip e) ∈ outside M; rw [(h.1 e).1]; exact (Finset.mem_filter.mp he).1)
  have h01 : face M e≠e := outside_pow_ne h (Finset.mem_filter.mp he).1 (by decide : 0<1) (by omega)
  have h12 : e≠(face M).symm e := by intro hh; apply h01; simpa using congrArg (face M) hh
  have h02 : face M e≠(face M).symm e := by
    intro hh
    apply outside_pow_ne h (Finset.mem_filter.mp he).1 (by decide : 0<2) (by omega)
    simpa only [pow_two,Equiv.Perm.mul_apply,Equiv.apply_symm_apply] using congrArg (face M) hh
  rw [ha]
  simp [M.flip.injective.eq_iff,h01,h12,h02]

theorem three_rim_faces_card {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) : (threeRimFaces M).card=3 := by
  let f : {e // e ∈ boundaryCorners M} → {F // F ∈ threeRimFaces M} :=
    fun e => ⟨orbit (face M) (M.flip e.val),corner_face_three h hn e.property⟩
  have hf : Function.Injective f := by
    intro e g hh
    apply Subtype.ext
    exact corner_face_unique h hn e.property g.property (congrArg Subtype.val hh)
  have hh := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_coe,boundary_corners_card h hn] at hh
  exact Nat.le_antisymm (three_rim_faces_le_three h hn) hh

def rimFaces (M : MapData) := (inside M).filter
  (fun F => 0<(F.filter (RimEdge M)).card)

theorem rim_faces_card {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) : (rimFaces M).card=3*n+2 := by
  have hs : ∑ F ∈ inside M, (F.filter (RimEdge M)).card =
      2*(rimFaces M).card+(threeRimFaces M).card := by
    calc
      _ = ∑ F ∈ inside M, ((if 0<(F.filter (RimEdge M)).card then 2 else 0) +
          if (F.filter (RimEdge M)).card=3 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro F hF
        have hc := inner_face_rim_card_cases h hn hF
        rcases hc with hc | hc | hc <;> simp [hc]
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp only [← Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul]
        simp [rimFaces,threeRimFaces,mul_comm]
  rw [sum_rim_card h,outside_card_boundary h,three_rim_faces_card h hn] at hs
  omega

theorem rim_faces_hexagon_bound {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) : (rimFaces M).card≤hexagons M+3 := by
  rw [← (inside_card_and_sum h).1]
  exact Finset.card_le_card (Finset.filter_subset _ _)

end OMA.A198014Work
