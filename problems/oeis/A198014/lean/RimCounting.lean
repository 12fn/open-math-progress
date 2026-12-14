import BoundaryCorners
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem inner_face_eq_of_mem {M : MapData} {F : Finset (Fin M.size)}
    (hF : F ∈ inside M) {d : Fin M.size} (hd : d ∈ F) : orbit (face M) d=F := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hF)
  exact orbit_eq_iff.mpr (mem_orbit.mp hd).symm

theorem inner_face_rim_card_cases {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) {F : Finset (Fin M.size)} (hF : F ∈ inside M) :
    (F.filter (RimEdge M)).card=0 ∨ (F.filter (RimEdge M)).card=2 ∨
      (F.filter (RimEdge M)).card=3 := by
  by_cases he : (F.filter (RimEdge M)).Nonempty
  · obtain ⟨d,hd⟩ := he
    have ho := inner_face_eq_of_mem hF (Finset.mem_filter.mp hd).1
    right
    rw [← ho]
    exact inner_face_rim_card h hn (ho ▸ hF) (Finset.mem_filter.mp hd).2
  · exact Or.inl (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp he))

theorem rim_union {M : MapData} {w : List ℕ} (h : IsPatch w M) :
    (inside M).biUnion (fun F => F.filter (RimEdge M))=(outside M).image M.flip := by
  ext d
  simp only [Finset.mem_biUnion,Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨F,hF,hd,hr⟩
    exact ⟨M.flip d,hr,(h.1 d).1⟩
  · rintro ⟨e,he,rfl⟩
    exact ⟨orbit (face M) (M.flip e),opposite_exterior_face_inside h he,
      self_mem_orbit _ _,by change M.flip (M.flip e) ∈ outside M; rwa [(h.1 e).1]⟩

theorem sum_rim_card {M : MapData} {w : List ℕ} (h : IsPatch w M) :
    ∑ F ∈ inside M, (F.filter (RimEdge M)).card=(outside M).card := by
  have hd : (inside M : Set (Finset (Fin M.size))).PairwiseDisjoint
      (fun F => F.filter (RimEdge M)) := by
    intro F hF G hG hne
    exact Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.filter_subset _ _)
        (orbits_disjoint (face M) (Finset.mem_of_mem_erase hF) (Finset.mem_of_mem_erase hG) hne))
  have hh := Finset.card_biUnion hd
  rw [rim_union h,Finset.card_image_of_injective _ M.flip.injective] at hh
  exact hh.symm

theorem exists_corner_of_three_rim {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) {F : Finset (Fin M.size)}
    (hF : F ∈ inside M) (h3 : (F.filter (RimEdge M)).card=3) :
    ∃ e ∈ boundaryCorners M, orbit (face M) (M.flip e)=F := by
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0<(F.filter (RimEdge M)).card by omega)
  have ho := inner_face_eq_of_mem hF (Finset.mem_filter.mp hd).1
  obtain ⟨s,ha | ha⟩ := inner_face_rim_arc h hn (ho ▸ hF) (Finset.mem_filter.mp hd).2
  · rw [ho] at ha
    rw [ha] at h3
    have hh := Finset.card_insert_le s ({face M s} : Finset (Fin M.size))
    simp only [Finset.card_singleton] at hh
    omega
  · rw [ho] at ha
    have h0 : s ∈ F.filter (RimEdge M) := by rw [ha]; simp
    have h1 : face M s ∈ F.filter (RimEdge M) := by rw [ha]; simp
    have h2 : face M (face M s) ∈ F.filter (RimEdge M) := by rw [ha]; simp
    obtain ⟨hA,heA⟩ := consecutive_rim_edges h (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
    obtain ⟨hB,_⟩ := consecutive_rim_edges h (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    refine ⟨M.flip (face M s),Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).2,hB,?_⟩,?_⟩
    · rwa [heA]
    · rw [(h.1 (face M s)).1]
      exact inner_face_eq_of_mem hF (Finset.mem_filter.mp h1).1

def threeRimFaces (M : MapData) := (inside M).filter
  (fun F => (F.filter (RimEdge M)).card=3)

theorem three_rim_faces_le_three {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) : (threeRimFaces M).card≤3 := by
  classical
  have hex : ∀ F : {F // F ∈ threeRimFaces M},
      ∃ e ∈ boundaryCorners M, orbit (face M) (M.flip e)=F.val := by
    intro F
    exact exists_corner_of_three_rim h hn (Finset.mem_filter.mp F.property).1
      (Finset.mem_filter.mp F.property).2
  let f : {F // F ∈ threeRimFaces M} → {e // e ∈ boundaryCorners M} :=
    fun F => ⟨Classical.choose (hex F),(Classical.choose_spec (hex F)).1⟩
  have hf : Function.Injective f := by
    intro F G hh
    have he := congrArg Subtype.val hh
    have hF := (Classical.choose_spec (hex F)).2
    have hG := (Classical.choose_spec (hex G)).2
    apply Subtype.ext
    exact hF.symm.trans ((congrArg (fun e => orbit (face M) (M.flip e)) he).trans hG)
  have hh := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe,boundary_corners_card h hn] using hh

theorem hexagons_rim_lower_bound {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) : 3*n≤hexagons M+1 := by
  have hb : ∑ F ∈ inside M, (F.filter (RimEdge M)).card ≤
      2*(inside M).card+(threeRimFaces M).card := by
    calc
      _ ≤ ∑ F ∈ inside M, (2 + if (F.filter (RimEdge M)).card=3 then 1 else 0) := by
        apply Finset.sum_le_sum
        intro F hF
        have hc := inner_face_rim_card_cases h hn hF
        split_ifs <;> omega
      _ = _ := by simp [Finset.sum_add_distrib,threeRimFaces,mul_comm]
  rw [sum_rim_card h,outside_card_boundary h,(inside_card_and_sum h).1] at hb
  have h3 := three_rim_faces_le_three h hn
  omega

end OMA.A198014Work
