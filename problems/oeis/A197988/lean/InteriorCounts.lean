import CanonicalOne

namespace OMA.S_oeis_a197988

def boundaryVertices (M : MapData) : Finset (Finset (Fin M.size)) :=
  (outside M).image (orbit M.turn)

def interiorVertices (M : MapData) : Finset (Finset (Fin M.size)) :=
  orbits M.turn \ boundaryVertices M

lemma boundary_vertices_card {word : List ℕ} {M : MapData} (hM : IsPatch word M) :
    (boundaryVertices M).card=(outside M).card := by
  apply Finset.card_image_iff.mpr
  intro d hd e he hde
  apply hM.2.2.2.2.2.2.2.1 d e
  · exact ((mem_orbit _ _ _).1 hd).symm.trans ((mem_orbit _ _ _).1 he)
  · exact (mem_orbit _ _ _).1 (hde.symm ▸ mem_own_orbit M.turn e)

lemma boundary_vertices_subset (M : MapData) : boundaryVertices M ⊆ orbits M.turn := by
  intro V hV
  obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hV
  exact orbit_mem_orbits _ _

lemma boundary_le_vertices {word : List ℕ} {M : MapData} (hM : IsPatch word M) :
    (outside M).card ≤ (orbits M.turn).card := by
  rw [← boundary_vertices_card hM]
  exact Finset.card_le_card (boundary_vertices_subset M)

lemma hexagon_lower_bound {n : ℕ} {M : MapData} (hM : IsPatch (boundary n) M) :
    3*n ≤ 2*((inside M).filter (fun F => F.card=6)).card+4 := by
  have hh := boundary_le_vertices hM
  rw [outside_card hM,number_vertices hM] at hh
  omega

lemma interior_vertices_count {n : ℕ} {M : MapData} (hM : IsPatch (boundary n) M) :
    (interiorVertices M).card+3*n=2*((inside M).filter (fun F => F.card=6)).card+4 := by
  have he := Finset.card_sdiff_add_card_eq_card (boundary_vertices_subset M)
  change (interiorVertices M).card+(boundaryVertices M).card=(orbits M.turn).card at he
  rw [boundary_vertices_card hM,outside_card hM,number_vertices hM] at he
  omega

lemma zero_hexagons_iff_first {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) :
    ((inside M).filter (fun F => F.card=6)).card=0 ↔ n=1 := by
  constructor
  · intro hh
    have hl := hexagon_lower_bound hM
    omega
  · intro he
    subst n
    have hs := size_first_patch hM
    have hh := size_eq hM
    omega

end OMA.S_oeis_a197988
