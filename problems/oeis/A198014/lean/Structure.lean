import Definitions
namespace OMA.A198014Work
open OMA.S_oeis_a198014

@[simp] theorem length_side (n : ℕ) : (side n).length = 2*n+1 := by
  simp [side, List.length_flatten, List.sum_replicate, Nat.mul_comm]

@[simp] theorem length_boundary (n : ℕ) : (boundary n).length = 6*n+7 := by
  simp [boundary]
  omega

@[simp] theorem boundaryWord_length (M : MapData) (d : Fin M.size) :
    (boundaryWord M d).length = (outside M).card := by
  simp [boundaryWord]

theorem outside_card {M : MapData} {w : List ℕ} (h : IsPatch w M) :
    (outside M).card = w.length := by
  obtain ⟨d,hd,hw⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2
  rcases hw with hw | hw
  · simpa using congrArg List.length hw
  · simpa using congrArg List.length hw

theorem outside_card_boundary {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M) :
    (outside M).card = 6*n+7 := by
  simpa using outside_card h

@[simp] theorem mem_orbit {k : ℕ} {r : Equiv.Perm (Fin k)} {a b : Fin k} :
    b ∈ orbit r a ↔ r.SameCycle a b := by simp [orbit]

@[simp] theorem self_mem_orbit {k : ℕ} (r : Equiv.Perm (Fin k)) (a : Fin k) :
    a ∈ orbit r a := by simp [Equiv.Perm.SameCycle.refl]

theorem orbit_eq_iff {k : ℕ} {r : Equiv.Perm (Fin k)} {a b : Fin k} :
    orbit r a = orbit r b ↔ r.SameCycle a b := by
  constructor
  · intro h
    exact mem_orbit.mp (h ▸ self_mem_orbit r b)
  · intro h
    ext c
    simp only [mem_orbit]
    exact ⟨fun hc => h.symm.trans hc, fun hc => h.trans hc⟩

theorem orbit_mem_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) (a : Fin k) :
    orbit r a ∈ orbits r := by simp [orbits]

theorem orbits_disjoint {k : ℕ} (r : Equiv.Perm (Fin k)) :
    (orbits r : Set (Finset (Fin k))).PairwiseDisjoint id := by
  intro A hA B hB hne
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hB
  apply Finset.disjoint_left.mpr
  intro d hdA hdB
  exact hne (orbit_eq_iff.mpr ((mem_orbit.mp hdA).trans (mem_orbit.mp hdB).symm))

theorem orbits_cover {k : ℕ} (r : Equiv.Perm (Fin k)) :
    (orbits r).biUnion id = Finset.univ := by
  ext d
  simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
  exact ⟨orbit r d, orbit_mem_orbits r d, self_mem_orbit r d⟩

theorem sum_orbits_card {k : ℕ} (r : Equiv.Perm (Fin k)) :
    ∑ F ∈ orbits r, F.card = k := by
  have hc := Finset.card_biUnion (orbits_disjoint r)
  simpa [orbits_cover] using hc.symm

def hexagons (M : MapData) : ℕ :=
  ((inside M).filter fun F => F.card = 6).card

theorem inside_card_and_sum {M : MapData} {w : List ℕ} (h : IsPatch w M) :
    (inside M).card = hexagons M + 3 ∧
      ∑ F ∈ inside M, F.card = 6 * hexagons M + 15 := by
  have hfaces := h.2.2.2.2.2.2.2.2.2.1
  have hp := h.2.2.2.2.2.2.2.2.2.2.1
  have he : (inside M).filter (fun F => ¬ F.card = 5) =
      (inside M).filter (fun F => F.card = 6) := by
    ext F
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hF,hne⟩
      exact ⟨hF,(hfaces F hF).resolve_left hne⟩
    · rintro ⟨hF,h6⟩
      exact ⟨hF,by omega⟩
  have hc := Finset.card_filter_add_card_filter_not (s := inside M) (p := fun F => F.card = 5)
  rw [he,hp] at hc
  constructor
  · dsimp [hexagons]
    omega
  · calc
      ∑ F ∈ inside M, F.card =
          ∑ F ∈ inside M, if F.card = 5 then 5 else 6 := by
        apply Finset.sum_congr rfl
        intro F hF
        rcases hfaces F hF with h5 | h6 <;> simp [*]
      _ = 6 * hexagons M + 15 := by
        rw [Finset.sum_ite]
        simp [he, hp, hexagons, mul_comm, add_comm]

theorem face_card {M : MapData} {w : List ℕ} (h : IsPatch w M) :
    (orbits (face M)).card = hexagons M + 4 := by
  have ho : outside M ∈ orbits (face M) := orbit_mem_orbits _ _
  have hc := Finset.card_erase_add_one ho
  change (inside M).card + 1 = _ at hc
  rw [(inside_card_and_sum h).1] at hc
  omega

theorem size_from_hexagons {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M) :
    M.size = 6 * hexagons M + 6*n+22 := by
  have hs := Finset.sum_erase_add (s := orbits (face M))
    (f := fun F => F.card) (orbit_mem_orbits (face M) M.root)
  change (∑ F ∈ inside M, F.card) + (outside M).card = _ at hs
  rw [(inside_card_and_sum h).2, outside_card_boundary h, sum_orbits_card] at hs
  omega

theorem vertices_from_hexagons {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M) :
    (orbits M.turn).card = 2 * hexagons M + 3*n+9 := by
  have he := h.2.2.2.2.2.2.1
  rw [face_card h] at he
  have hs := size_from_hexagons h
  omega

theorem boundary_vertices_le {M : MapData} {w : List ℕ} (h : IsPatch w M) :
    (outside M).card ≤ (orbits M.turn).card := by
  have hf := h.2.2.2.2.2.2.2.1
  apply Finset.card_le_card_of_injOn (fun d => orbit M.turn d)
  · intro d hd
    exact orbit_mem_orbits _ _
  · intro a ha b hb he
    apply hf a b
    · exact (mem_orbit.mp ha).symm.trans (mem_orbit.mp hb)
    · exact orbit_eq_iff.mp he

theorem hexagons_lower_bound {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M) :
    3*n ≤ 2 * hexagons M + 2 := by
  have hb := boundary_vertices_le h
  rw [outside_card_boundary h, vertices_from_hexagons h] at hb
  omega

theorem isomorphic_size {M N : MapData} (h : Isomorphic M N) : M.size = N.size := by
  obtain ⟨e,he⟩ := h
  simpa using Fintype.card_congr e

def classSize (w : List ℕ) : Classes w → ℕ :=
  Quot.lift (fun M : {M : MapData // IsPatch w M} => M.val.size)
    (fun _ _ h => isomorphic_size h)

instance bounded_maps_finite (B : ℕ) : Finite {M : MapData // M.size ≤ B} := by
  let A := Σ k : Fin (B+1), Equiv.Perm (Fin k) × Equiv.Perm (Fin k) × Fin k
  let f : A → {M : MapData // M.size ≤ B} := fun ⟨k,fl,tr,rt⟩ =>
    ⟨⟨k,fl,tr,rt⟩, by change k.val ≤ B; omega⟩
  apply Finite.of_surjective f
  rintro ⟨⟨k,fl,tr,rt⟩,hk⟩
  change k ≤ B at hk
  exact ⟨⟨⟨k,by omega⟩,fl,tr,rt⟩,rfl⟩

theorem finite_classes_of_size_bound (w : List ℕ) (B : ℕ)
    (hb : ∀ M, IsPatch w M → M.size ≤ B) : Finite (Classes w) := by
  have : Finite {M : MapData // IsPatch w M} := by
    apply Finite.of_injective (fun M : {M : MapData // IsPatch w M} =>
      (⟨M.val,hb M.val M.property⟩ : {M : MapData // M.size ≤ B}))
    intro a b hab
    exact Subtype.ext (congrArg (fun x : {M : MapData // M.size ≤ B} => x.val) hab)
  unfold Classes
  infer_instance

theorem finite_classes_iff_size_bound (w : List ℕ) : Finite (Classes w) ↔
    ∃ B : ℕ, ∀ M, IsPatch w M → M.size ≤ B := by
  constructor
  · intro h
    classical
    letI := h
    letI := Fintype.ofFinite (Classes w)
    refine ⟨Finset.univ.sup (classSize w), ?_⟩
    intro M hM
    exact Finset.le_sup (f := classSize w)
      (Finset.mem_univ (α := Classes w) (Quot.mk _ (⟨M,hM⟩ : {M : MapData // IsPatch w M})))
  · rintro ⟨B,hB⟩
    exact finite_classes_of_size_bound w B hB

theorem finite_classes_iff_hexagon_bound (n : ℕ) : Finite (Classes (boundary n)) ↔
    ∃ H : ℕ, ∀ M, IsPatch (boundary n) M → hexagons M ≤ H := by
  rw [finite_classes_iff_size_bound]
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨B,fun M hM => ?_⟩
    have hs := size_from_hexagons hM
    have hb := hB M hM
    omega
  · rintro ⟨H,hH⟩
    refine ⟨6*H+6*n+22,fun M hM => ?_⟩
    have hs := size_from_hexagons hM
    have hb := hH M hM
    omega

end OMA.A198014Work
