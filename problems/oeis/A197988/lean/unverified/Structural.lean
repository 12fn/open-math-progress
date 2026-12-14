import Basic

namespace OMA.S_oeis_a197988

lemma length_side (n : ℕ) : (side n).length = 2*n+1 := by
  simp [side, List.length_flatten, List.map_replicate]
  omega

lemma length_boundary (n : ℕ) : (boundary n).length = 6*n+3 := by
  simp [boundary, length_side]
  omega

lemma length_boundaryWord (M : MapData) (d : Fin M.size) :
    (boundaryWord M d).length = (outside M).card := by
  simp [boundaryWord]

lemma outside_card {n : ℕ} {M : MapData} (h : IsPatch (boundary n) M) :
    (outside M).card = 6*n+3 := by
  obtain ⟨d, _, hd | hd⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2
  · simpa [length_boundaryWord, length_boundary] using congrArg List.length hd
  · simpa [length_boundaryWord, length_boundary] using congrArg List.length hd

lemma mem_orbit {k : ℕ} (r : Equiv.Perm (Fin k)) (d e : Fin k) :
    e ∈ orbit r d ↔ r.SameCycle d e := by
  simp [orbit]

lemma mem_own_orbit {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) :
    d ∈ orbit r d := by
  exact (mem_orbit r d d).2 (Equiv.Perm.SameCycle.refl r d)

lemma orbit_mem_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) :
    orbit r d ∈ orbits r := by
  exact Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩

lemma orbit_eq_of_mem {k : ℕ} (r : Equiv.Perm (Fin k)) (d e : Fin k)
    (h : e ∈ orbit r d) : orbit r e = orbit r d := by
  ext z
  simp only [mem_orbit] at h ⊢
  exact ⟨fun hz => h.trans hz, fun hz => h.symm.trans hz⟩

lemma orbits_disjoint {k : ℕ} (r : Equiv.Perm (Fin k))
    {A B : Finset (Fin k)} (ha : A ∈ orbits r) (hb : B ∈ orbits r) (hne : A ≠ B) :
    Disjoint A B := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hb
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  exact hne ((orbit_eq_of_mem r a z hz).symm.trans (orbit_eq_of_mem r b z hz'))

lemma union_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) :
    (orbits r).biUnion id = Finset.univ := by
  ext d
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨orbit r d, orbit_mem_orbits r d, mem_own_orbit r d⟩

lemma sum_card_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) :
    ∑ F ∈ orbits r, F.card = k := by
  have h := Finset.card_biUnion (s := orbits r) (t := id)
    (fun A ha B hb hne => orbits_disjoint r ha hb hne)
  rw [union_orbits] at h
  simpa using h.symm

lemma face_counting (M : MapData) :
    (outside M).card + ∑ F ∈ inside M, F.card = M.size := by
  have h := Finset.sum_erase_add (s := orbits (face M)) (f := Finset.card)
    (orbit_mem_orbits (face M) M.root)
  simpa only [inside, outside, add_comm, sum_card_orbits] using h

lemma interior_counting {word : List ℕ} {M : MapData} (h : IsPatch word M) :
    ∑ F ∈ inside M, F.card =
      15 + 6 * ((inside M).filter (fun F => F.card = 6)).card := by
  have hf : ∀ F ∈ inside M, F.card = 5 ∨ F.card = 6 := h.2.2.2.2.2.2.2.2.2.1
  have hp : ((inside M).filter (fun F => F.card = 5)).card = 3 := h.2.2.2.2.2.2.2.2.2.2.1
  have hs : ∀ F ∈ inside M, F.card =
      (if F.card = 5 then 5 else 0) + (if F.card = 6 then 6 else 0) := by
    intro F hF
    rcases hf F hF with hh | hh <;> simp [hh]
  rw [Finset.sum_congr rfl hs, Finset.sum_add_distrib]
  simp only [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hp]
  omega

lemma size_eq {n : ℕ} {M : MapData} (h : IsPatch (boundary n) M) :
    M.size = 6 * ((inside M).filter (fun F => F.card = 6)).card + 6*n + 18 := by
  have hf := face_counting M
  rw [outside_card h, interior_counting h] at hf
  omega

lemma size_lower_bound {n : ℕ} {M : MapData} (h : IsPatch (boundary n) M) :
    6*n+18 ≤ M.size := by
  rw [size_eq h]
  omega

lemma finite_patches_of_bound (word : List ℕ) (B : ℕ)
    (hB : ∀ M, IsPatch word M → M.size ≤ B) : Finite {M // IsPatch word M} := by
  let A := Σ k : Fin (B+1), (Equiv.Perm (Fin k.val)) × (Equiv.Perm (Fin k.val)) × Fin k.val
  let f : {M // IsPatch word M} → A := fun M =>
    ⟨⟨M.val.size, Nat.lt_succ_of_le (hB M.val M.property)⟩,
      M.val.flip, M.val.turn, M.val.root⟩
  apply Finite.of_injective f
  intro x y h
  obtain ⟨⟨sx,fx,tx,rx⟩,hx⟩ := x
  obtain ⟨⟨sy,fy,ty,ry⟩,hy⟩ := y
  have hs : sx = sy := congrArg (fun a : A => a.1.val) h
  subst sy
  have hh : (fx,tx,rx) = (fy,ty,ry) := by
    simpa [f] using (Sigma.mk.inj h).2
  cases hh
  rfl

lemma finite_classes_of_bound (word : List ℕ) (B : ℕ)
    (hB : ∀ M, IsPatch word M → M.size ≤ B) : Finite (Classes word) := by
  let := finite_patches_of_bound word B hB
  unfold Classes
  infer_instance

lemma number_faces {word : List ℕ} {M : MapData} (h : IsPatch word M) :
    (orbits (face M)).card = ((inside M).filter (fun F => F.card = 6)).card + 4 := by
  have hf : ∀ F ∈ inside M, F.card = 5 ∨ F.card = 6 := h.2.2.2.2.2.2.2.2.2.1
  have hp : ((inside M).filter (fun F => F.card = 5)).card = 3 := h.2.2.2.2.2.2.2.2.2.2.1
  have hs : (inside M).filter (fun F => F.card ≠ 5) =
      (inside M).filter (fun F => F.card = 6) := by
    ext F
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hm, hh⟩
      exact ⟨hm, (hf F hm).resolve_left hh⟩
    · rintro ⟨hm, hh⟩
      exact ⟨hm, by omega⟩
  have hc := Finset.card_filter_add_card_filter_not (s := inside M) (p := fun F => F.card = 5)
  rw [hp, hs] at hc
  have ho := Finset.card_erase_add_one (orbit_mem_orbits (face M) M.root)
  change (inside M).card + 1 = (orbits (face M)).card at ho
  omega

lemma number_vertices {n : ℕ} {M : MapData} (h : IsPatch (boundary n) M) :
    (orbits M.turn).card = 2 * ((inside M).filter (fun F => F.card = 6)).card + 3*n+7 := by
  have he := h.2.2.2.2.2.2.1
  change (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 at he
  have hs := size_eq h
  have hf := number_faces h
  omega

lemma finite_classes_of_hexagon_bound (n H : ℕ)
    (hh : ∀ M, IsPatch (boundary n) M →
      ((inside M).filter (fun F => F.card = 6)).card ≤ H) :
    Finite (Classes (boundary n)) := by
  apply finite_classes_of_bound (boundary n) (6*H+6*n+18)
  intro M hm
  rw [size_eq hm]
  have := hh M hm
  omega

lemma isomorphic_size {M N : MapData} (h : Isomorphic M N) : M.size = N.size := by
  obtain ⟨e, _⟩ := h
  simpa using Fintype.card_congr e

def classSize (word : List ℕ) : Classes word → ℕ :=
  Quot.lift (fun P => P.val.size) (fun _ _ h => isomorphic_size h)

lemma classSize_mk (word : List ℕ) (M : MapData) (h : IsPatch word M) :
    classSize word (Quot.mk _ ⟨M,h⟩) = M.size := rfl

lemma bounded_of_finite_classes (word : List ℕ) [Finite (Classes word)] :
    ∃ B : ℕ, ∀ M, IsPatch word M → M.size ≤ B := by
  classical
  let := Fintype.ofFinite (Classes word)
  refine ⟨Finset.univ.sup (classSize word), ?_⟩
  intro M hM
  exact Finset.le_sup (f := classSize word) (Finset.mem_univ (α := Classes word) (Quot.mk _ ⟨M,hM⟩))

lemma finite_classes_iff_bounded (word : List ℕ) :
    Finite (Classes word) ↔ ∃ B : ℕ, ∀ M, IsPatch word M → M.size ≤ B := by
  constructor
  · intro h
    let := h
    exact bounded_of_finite_classes word
  · rintro ⟨B,hB⟩
    exact finite_classes_of_bound word B hB

lemma finite_classes_iff_hexagon_bound (n : ℕ) :
    Finite (Classes (boundary n)) ↔
      ∃ H : ℕ, ∀ M, IsPatch (boundary n) M →
        ((inside M).filter (fun F => F.card = 6)).card ≤ H := by
  constructor
  · intro h
    obtain ⟨B,hB⟩ := (finite_classes_iff_bounded (boundary n)).1 h
    refine ⟨B, fun M hM => ?_⟩
    have hs := size_eq hM
    have hb := hB M hM
    omega
  · rintro ⟨H,hH⟩
    exact finite_classes_of_hexagon_bound n H hH

end OMA.S_oeis_a197988
