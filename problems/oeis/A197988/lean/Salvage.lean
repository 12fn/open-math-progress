import Mathlib

/-! Verified partial results for the symmetric three-pentagon patch enumeration.
The definitions below are copied verbatim from the statement, without its conjecture. -/

/-! Basic -/
section

/-!
# OEIS A197988, the generating function for symmetric three-pentagon nanocones

Source: https://oeis.org/A197988
D. S. McNeil conjectured the rational generating function on 20 October 2011.
The index starts at 1 and measures the shortest side in the boundary degree
word. Reflections are identified. Brinkmann and Van Cleemput's canonical patch
classification identifies the source cones with finite plane patches containing
a pentagon on the rim. See DOI 10.1016/j.dam.2011.06.014 and Van Cleemput's
thesis, Definitions 6.2.1 and 6.2.3 and Corollary 6.3.26.
-/
namespace OMA.S_oeis_a197988
open PowerSeries

/-- Darts of a finite plane map. The root selects the exterior face. -/
structure MapData where
  size : ℕ
  flip : Equiv.Perm (Fin size)
  turn : Equiv.Perm (Fin size)
  root : Fin size

def orbit {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) : Finset (Fin k) :=
  Finset.univ.filter (r.SameCycle d)

def orbits {k : ℕ} (r : Equiv.Perm (Fin k)) : Finset (Finset (Fin k)) :=
  Finset.univ.image (orbit r)

def face (M : MapData) := M.turn * M.flip
def outside (M : MapData) := orbit (face M) M.root
def inside (M : MapData) := (orbits (face M)).erase (outside M)
def degree (M : MapData) (d : Fin M.size) := (orbit M.turn d).card

def adjacent (M : MapData) (d e : Fin M.size) : Prop :=
  M.turn.SameCycle d e ∨ M.flip d = e

/-- Walk in the dart representation after deleting the vertex represented by v. -/
def avoiding (M : MapData) (v d e : Fin M.size) : Prop :=
  ¬ M.turn.SameCycle v d ∧ ¬ M.turn.SameCycle v e ∧ adjacent M d e

def side (s : ℕ) : List ℕ := 2 :: (List.replicate s [2,3]).flatten

def boundaryWord (M : MapData) (d : Fin M.size) : List ℕ :=
  (List.range (outside M).card).map fun j => degree M (((face M) ^ j) d)

/-- Connected, simple, 2-connected genus-zero rotation system with the prescribed
facial data. The marked outer face has a pentagon on its rim. -/
def IsPatch (word : List ℕ) (M : MapData) : Prop :=
  (∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
  (∀ d, ¬ M.turn.SameCycle d (M.flip d)) ∧
  (∀ d e, M.turn.SameCycle d e → M.turn.SameCycle (M.flip d) (M.flip e) → d = e) ∧
  (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
  3 ≤ (orbits M.turn).card ∧
  (∀ v d e, ¬ M.turn.SameCycle v d → ¬ M.turn.SameCycle v e →
    Relation.ReflTransGen (avoiding M v) d e) ∧
  (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
  (∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e) ∧
  (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e)) ∧
  (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6) ∧
  ((inside M).filter (fun F => F.card = 5)).card = 3 ∧
  (∃ d ∈ outside M, ∃ F ∈ inside M, F.card = 5 ∧ M.flip d ∈ F) ∧
  (∃ d ∈ outside M, boundaryWord M d = word ∨ boundaryWord M d = word.reverse)

/-- Relabel the darts and the exterior face, allowing a global reflection.
The particular root dart and starting corner carry no marking. -/
def Isomorphic (M N : MapData) : Prop :=
  ∃ h : Fin M.size ≃ Fin N.size, (∀ d, h (M.flip d) = N.flip (h d)) ∧
    (((∀ d, h (M.turn d) = N.turn (h d)) ∧ (face N).SameCycle (h M.root) N.root) ∨
     ((∀ d, h (M.turn d) = N.turn.symm (h d)) ∧
       (face N).SameCycle (N.flip (h M.root)) N.root))

def Classes (word : List ℕ) := Quot (fun P Q : {M : MapData // IsPatch word M} =>
  Isomorphic P.val Q.val)

def boundary (n : ℕ) := side n ++ side n ++ side n

noncomputable def series : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (Nat.card (Classes (boundary n)) : ℚ)

end OMA.S_oeis_a197988
end

/-! Structural -/
section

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
end

/-! Reach -/
section

lemma reach_of_rank {α : Type*} (r : α → α → Prop) (P : α → Prop)
    (root : α) (rank : α → ℕ) (parent : α → α)
    (hz : ∀ x, P x → rank x = 0 → x = root)
    (hs : ∀ x, P x → rank x ≠ 0 →
      P (parent x) ∧ rank (parent x) < rank x ∧ r x (parent x) ∧ r (parent x) x) :
    ∀ x, P x → Relation.ReflTransGen r x root ∧ Relation.ReflTransGen r root x := by
  have hh : ∀ n x, rank x = n → P x →
      Relation.ReflTransGen r x root ∧ Relation.ReflTransGen r root x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx hp
      by_cases hn : rank x = 0
      · have he := hz x hp hn
        subst x
        exact ⟨.refl, .refl⟩
      · obtain ⟨hp', hlt, hf, hb⟩ := hs x hp hn
        obtain ⟨h₁,h₂⟩ := ih (rank (parent x)) (by omega) (parent x) rfl hp'
        exact ⟨h₁.head hf, h₂.tail hb⟩
  exact fun x hp => hh (rank x) x rfl hp
end

/-! Sample -/
section

namespace OMA.S_oeis_a197988
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def sampleFlip : Equiv.Perm (Fin 24) where
  toFun := ![3, 18, 6, 0, 8, 21, 2, 10, 4, 13, 7, 15, 22, 9, 17, 11, 20, 14, 1, 23, 16, 5, 12, 19]
  invFun := ![3, 18, 6, 0, 8, 21, 2, 10, 4, 13, 7, 15, 22, 9, 17, 11, 20, 14, 1, 23, 16, 5, 12, 19]
  left_inv := by decide
  right_inv := by decide

def sampleTurn : Equiv.Perm (Fin 24) where
  toFun := ![1, 0, 3, 2, 5, 6, 4, 8, 7, 10, 9, 12, 13, 11, 15, 14, 17, 16, 19, 20, 18, 22, 23, 21]
  invFun := ![1, 0, 3, 2, 6, 4, 5, 8, 7, 10, 9, 13, 11, 12, 15, 14, 17, 16, 20, 18, 19, 23, 21, 22]
  left_inv := by decide
  right_inv := by decide

abbrev sample : MapData := ⟨24, sampleFlip, sampleTurn, 0⟩

lemma sample_flip : ∀ d, sample.flip (sample.flip d) = d ∧ sample.flip d ≠ d := by decide
lemma sample_no_loop : ∀ d, ¬ sample.turn.SameCycle d (sample.flip d) := by decide
lemma sample_no_multiple : ∀ d e, sample.turn.SameCycle d e →
    sample.turn.SameCycle (sample.flip d) (sample.flip e) → d = e := by decide
lemma sample_vertices : (orbits sample.turn).card = 10 := by decide
lemma sample_euler : (orbits sample.turn).card + (orbits (face sample)).card = sample.size / 2 + 2 := by decide
lemma sample_faces_simple : ∀ d e, (face sample).SameCycle d e → sample.turn.SameCycle d e → d = e := by decide
lemma sample_degrees : ∀ d, degree sample d = 3 ∨ (degree sample d = 2 ∧
    ∃ e ∈ outside sample, sample.turn.SameCycle d e) := by decide
lemma sample_inside : inside sample =
    {({1,19,21,6,3} : Finset (Fin 24)), {5,22,13,10,8}, {12,23,20,17,15}} := by decide
lemma sample_face_sizes : ∀ F ∈ inside sample, F.card = 5 ∨ F.card = 6 := by
  rw [sample_inside]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  intro F h
  rcases h with rfl | rfl | rfl <;> decide
lemma sample_pentagons : ((inside sample).filter (fun F => F.card = 5)).card = 3 := by decide
lemma sample_rim : ∃ d ∈ outside sample, ∃ F ∈ inside sample, F.card = 5 ∧ sample.flip d ∈ F := by
  refine ⟨0, ?_, {1,19,21,6,3}, ?_, ?_, ?_⟩ <;> decide
lemma sample_word : ∃ d ∈ outside sample, boundaryWord sample d = boundary 1 ∨
    boundaryWord sample d = (boundary 1).reverse := by decide

def sampleRoots : Fin 24 → Fin 24 := ![2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def sampleRanks : Fin 24 → Fin 24 → ℕ := ![![0, 0, 0, 1, 2, 2, 1, 4, 3, 6, 5, 6, 5, 6, 8, 7, 7, 8, 6, 5, 6, 3, 4, 4], ![0, 0, 0, 1, 2, 2, 1, 4, 3, 6, 5, 6, 5, 6, 8, 7, 7, 8, 6, 5, 6, 3, 4, 4], ![0, 1, 0, 0, 7, 6, 7, 9, 8, 8, 9, 7, 6, 7, 6, 7, 4, 5, 2, 3, 3, 5, 5, 4], ![0, 1, 0, 0, 7, 6, 7, 9, 8, 8, 9, 7, 6, 7, 6, 7, 4, 5, 2, 3, 3, 5, 5, 4], ![0, 1, 2, 1, 0, 0, 0, 10, 11, 8, 9, 7, 6, 7, 6, 7, 4, 5, 2, 3, 3, 5, 5, 4], ![0, 1, 2, 1, 0, 0, 0, 10, 11, 8, 9, 7, 6, 7, 6, 7, 4, 5, 2, 3, 3, 5, 5, 4], ![0, 1, 2, 1, 0, 0, 0, 10, 11, 8, 9, 7, 6, 7, 6, 7, 4, 5, 2, 3, 3, 5, 5, 4], ![0, 1, 2, 1, 4, 4, 3, 0, 0, 8, 9, 7, 6, 7, 6, 7, 4, 5, 2, 3, 3, 5, 5, 4], ![0, 1, 2, 1, 4, 4, 3, 0, 0, 8, 9, 7, 6, 7, 6, 7, 4, 5, 2, 3, 3, 5, 5, 4], ![0, 1, 2, 1, 4, 4, 3, 6, 5, 0, 0, 7, 6, 7, 6, 7, 4, 5, 2, 3, 3, 5, 5, 4], ![0, 1, 2, 1, 4, 4, 3, 6, 5, 0, 0, 7, 6, 7, 6, 7, 4, 5, 2, 3, 3, 5, 5, 4], ![0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 7, 0, 0, 0, 6, 7, 4, 5, 2, 3, 3, 5, 5, 4], ![0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 7, 0, 0, 0, 6, 7, 4, 5, 2, 3, 3, 5, 5, 4], ![0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 7, 0, 0, 0, 6, 7, 4, 5, 2, 3, 3, 5, 5, 4], ![0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 7, 7, 6, 7, 0, 0, 4, 5, 2, 3, 3, 5, 5, 4], ![0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 7, 7, 6, 7, 0, 0, 4, 5, 2, 3, 3, 5, 5, 4], ![0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 7, 7, 6, 7, 9, 8, 0, 0, 2, 3, 3, 5, 5, 4], ![0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 7, 7, 6, 7, 9, 8, 0, 0, 2, 3, 3, 5, 5, 4], ![0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 7, 8, 7, 8, 10, 9, 12, 11, 0, 0, 0, 5, 6, 6], ![0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 7, 8, 7, 8, 10, 9, 12, 11, 0, 0, 0, 5, 6, 6], ![0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 7, 8, 7, 8, 10, 9, 12, 11, 0, 0, 0, 5, 6, 6], ![0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 7, 8, 9, 9, 6, 7, 4, 5, 2, 3, 3, 0, 0, 0], ![0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 7, 8, 9, 9, 6, 7, 4, 5, 2, 3, 3, 0, 0, 0], ![0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 7, 8, 9, 9, 6, 7, 4, 5, 2, 3, 3, 0, 0, 0]]

def sampleParents : Fin 24 → Fin 24 → Fin 24 := ![![0, 1, 2, 2, 6, 6, 2, 8, 4, 10, 7, 12, 22, 12, 15, 11, 20, 16, 19, 23, 19, 5, 21, 21], ![0, 1, 2, 2, 6, 6, 2, 8, 4, 10, 7, 12, 22, 12, 15, 11, 20, 16, 19, 23, 19, 5, 21, 21], ![0, 0, 2, 3, 5, 21, 5, 8, 4, 13, 9, 12, 22, 12, 17, 14, 20, 16, 1, 18, 18, 23, 23, 19], ![0, 0, 2, 3, 5, 21, 5, 8, 4, 13, 9, 12, 22, 12, 17, 14, 20, 16, 1, 18, 18, 23, 23, 19], ![0, 0, 3, 0, 4, 5, 6, 10, 7, 13, 9, 12, 22, 12, 17, 14, 20, 16, 1, 18, 18, 23, 23, 19], ![0, 0, 3, 0, 4, 5, 6, 10, 7, 13, 9, 12, 22, 12, 17, 14, 20, 16, 1, 18, 18, 23, 23, 19], ![0, 0, 3, 0, 4, 5, 6, 10, 7, 13, 9, 12, 22, 12, 17, 14, 20, 16, 1, 18, 18, 23, 23, 19], ![0, 0, 3, 0, 6, 6, 2, 7, 8, 13, 9, 12, 22, 12, 17, 14, 20, 16, 1, 18, 18, 23, 23, 19], ![0, 0, 3, 0, 6, 6, 2, 7, 8, 13, 9, 12, 22, 12, 17, 14, 20, 16, 1, 18, 18, 23, 23, 19], ![0, 0, 3, 0, 6, 6, 2, 8, 4, 9, 10, 12, 22, 12, 17, 14, 20, 16, 1, 18, 18, 23, 23, 19], ![0, 0, 3, 0, 6, 6, 2, 8, 4, 9, 10, 12, 22, 12, 17, 14, 20, 16, 1, 18, 18, 23, 23, 19], ![0, 0, 3, 0, 6, 6, 2, 8, 4, 10, 7, 11, 12, 13, 17, 14, 20, 16, 1, 18, 18, 23, 23, 19], ![0, 0, 3, 0, 6, 6, 2, 8, 4, 10, 7, 11, 12, 13, 17, 14, 20, 16, 1, 18, 18, 23, 23, 19], ![0, 0, 3, 0, 6, 6, 2, 8, 4, 10, 7, 11, 12, 13, 17, 14, 20, 16, 1, 18, 18, 23, 23, 19], ![0, 0, 3, 0, 6, 6, 2, 8, 4, 13, 7, 12, 22, 12, 14, 15, 20, 16, 1, 18, 18, 23, 23, 19], ![0, 0, 3, 0, 6, 6, 2, 8, 4, 13, 7, 12, 22, 12, 14, 15, 20, 16, 1, 18, 18, 23, 23, 19], ![0, 0, 3, 0, 6, 6, 2, 8, 4, 13, 7, 12, 22, 12, 15, 11, 16, 17, 1, 18, 18, 23, 23, 19], ![0, 0, 3, 0, 6, 6, 2, 8, 4, 13, 7, 12, 22, 12, 15, 11, 16, 17, 1, 18, 18, 23, 23, 19], ![0, 0, 3, 0, 6, 6, 2, 8, 4, 10, 7, 12, 22, 12, 15, 11, 17, 14, 18, 19, 20, 5, 21, 21], ![0, 0, 3, 0, 6, 6, 2, 8, 4, 10, 7, 12, 22, 12, 15, 11, 17, 14, 18, 19, 20, 5, 21, 21], ![0, 0, 3, 0, 6, 6, 2, 8, 4, 10, 7, 12, 22, 12, 15, 11, 17, 14, 18, 19, 20, 5, 21, 21], ![0, 0, 3, 0, 6, 6, 2, 8, 4, 10, 7, 15, 11, 11, 17, 14, 20, 16, 1, 18, 18, 21, 22, 23], ![0, 0, 3, 0, 6, 6, 2, 8, 4, 10, 7, 15, 11, 11, 17, 14, 20, 16, 1, 18, 18, 21, 22, 23], ![0, 0, 3, 0, 6, 6, 2, 8, 4, 10, 7, 15, 11, 11, 17, 14, 20, 16, 1, 18, 18, 21, 22, 23]]

lemma sample_rank_zero : ∀ v d, ¬ sample.turn.SameCycle v d →
    sampleRanks v d = 0 → d = sampleRoots v := by decide

lemma sample_rank_step : ∀ v d, ¬ sample.turn.SameCycle v d →
    sampleRanks v d ≠ 0 →
    ¬ sample.turn.SameCycle v (sampleParents v d) ∧
    sampleRanks v (sampleParents v d) < sampleRanks v d ∧
    avoiding sample v d (sampleParents v d) ∧
    avoiding sample v (sampleParents v d) d := by
  unfold avoiding adjacent
  decide

lemma sample_two_connected : ∀ v d e, ¬ sample.turn.SameCycle v d →
    ¬ sample.turn.SameCycle v e → Relation.ReflTransGen (avoiding sample v) d e := by
  intro v d e hd he
  have h := reach_of_rank (avoiding sample v) (fun x => ¬ sample.turn.SameCycle v x)
    (sampleRoots v) (sampleRanks v) (sampleParents v)
    (sample_rank_zero v) (sample_rank_step v)
  exact (h d hd).1.trans (h e he).2

lemma sample_spare_vertex : ∀ d e, ∃ v : Fin sample.size,
    ¬ sample.turn.SameCycle v d ∧ ¬ sample.turn.SameCycle v e := by decide

lemma sample_connected : ∀ d e, Relation.ReflTransGen (adjacent sample) d e := by
  intro d e
  obtain ⟨v,hd,he⟩ := sample_spare_vertex d e
  have h := sample_two_connected v d e hd he
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact (ih hs.1).tail hs.2.2

lemma sample_isPatch : IsPatch (boundary 1) sample := by
  exact ⟨sample_flip, sample_no_loop, sample_no_multiple, sample_connected,
    by rw [sample_vertices]; omega, sample_two_connected, sample_euler,
    sample_faces_simple, sample_degrees, sample_face_sizes, sample_pentagons,
    sample_rim, sample_word⟩

lemma classes_one_nonempty : Nonempty (Classes (boundary 1)) :=
  ⟨Quot.mk _ ⟨sample, sample_isPatch⟩⟩

end OMA.S_oeis_a197988
end

/-! BoundaryAudit -/
section

namespace OMA.S_oeis_a197988.BoundaryAudit

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9c78af60dc77f888606d0b5edc810fc1c735f783/proofs/oeis-a198016.lean (via LTS Wiki)
@[simp] lemma mem_orbit {k : ℕ} {r : Equiv.Perm (Fin k)} {d e : Fin k} :
    e ∈ orbit r d ↔ r.SameCycle d e := by
  simp [orbit]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9c78af60dc77f888606d0b5edc810fc1c735f783/proofs/oeis-a198016.lean (via LTS Wiki)
lemma orbit_eq_iff {k : ℕ} {r : Equiv.Perm (Fin k)} {d e : Fin k} :
    orbit r d = orbit r e ↔ r.SameCycle d e := by
  constructor
  · intro h
    have he : e ∈ orbit r e := mem_orbit.mpr (Equiv.Perm.SameCycle.refl r e)
    exact mem_orbit.mp (h ▸ he)
  · intro h
    ext x
    simp only [mem_orbit]
    exact ⟨h.symm.trans, h.trans⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9c78af60dc77f888606d0b5edc810fc1c735f783/proofs/oeis-a198016.lean (via LTS Wiki)
lemma orbit_mem_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) :
    orbit r d ∈ orbits r :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- The orbits of a permutation partition the darts. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9c78af60dc77f888606d0b5edc810fc1c735f783/proofs/oeis-a198016.lean (via LTS Wiki)
lemma sum_card_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) :
    ∑ S ∈ orbits r, S.card = k := by
  classical
  calc
    ∑ S ∈ orbits r, S.card = ∑ S ∈ orbits r,
        (Finset.univ.filter (fun d => orbit r d = S)).card := by
      apply Finset.sum_congr rfl
      intro S hS
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hS
      congr 1
      ext e
      simp only [mem_orbit, Finset.mem_filter, Finset.mem_univ, true_and, orbit_eq_iff]
      exact ⟨Equiv.Perm.SameCycle.symm, Equiv.Perm.SameCycle.symm⟩
    _ = (Finset.univ : Finset (Fin k)).card :=
      (Finset.card_eq_sum_card_image (orbit r) Finset.univ).symm
    _ = k := by simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9c78af60dc77f888606d0b5edc810fc1c735f783/proofs/oeis-a198016.lean (via LTS Wiki)
lemma isCycleOn_orbit {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) :
    r.IsCycleOn (orbit r d : Set (Fin k)) := by
  refine ⟨r.bijOn (fun e => ?_), fun e he f hf => ?_⟩
  · simp
  · exact (mem_orbit.mp he).symm.trans (mem_orbit.mp hf)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9c78af60dc77f888606d0b5edc810fc1c735f783/proofs/oeis-a198016.lean (via LTS Wiki)
lemma count_boundaryWord (M : MapData) (d : Fin M.size) (hd : d ∈ outside M) :
    (boundaryWord M d).count 2 = ((outside M).filter (fun e => degree M e = 2)).card := by
  classical
  let r := face M
  let f : ℕ → Fin M.size := fun j => (r ^ j) d
  have hcycle : r.IsCycleOn (outside M : Set (Fin M.size)) := isCycleOn_orbit r M.root
  have hmap (j : ℕ) : f j ∈ outside M := mem_orbit.mpr (mem_orbit.mp hd).pow_right
  have hcount : (boundaryWord M d).count 2 =
      ((Finset.range (outside M).card).filter (fun j => degree M (f j) = 2)).card := by
    rw [boundaryWord, List.count, List.countP_map]
    have hnodup : (List.range (outside M).card).Nodup := List.nodup_range
    simpa [f, r, List.toFinset_range, Function.comp_def, beq_eq_decide] using
      (hnodup.card_eq_countP (P := fun j => degree M (f j) = 2)).symm
  rw [hcount]
  refine Finset.card_nbij f ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨hmap j, (Finset.mem_filter.mp hj).2⟩
  · intro i hi j hj hij
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hmod := (hcycle.pow_apply_eq_pow_apply hd).mp hij
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] using hmod
  · intro e he
    obtain ⟨he, he₂⟩ := Finset.mem_filter.mp he
    obtain ⟨j, hj, hje⟩ := hcycle.exists_pow_eq hd he
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, by simpa [f, hje]⟩, hje⟩

/-- Each vertex of degree two is met by the exterior face at exactly one dart. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9c78af60dc77f888606d0b5edc810fc1c735f783/proofs/oeis-a198016.lean (via LTS Wiki)
lemma count_degreeTwo (M : MapData)
    (hsimple : ∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e)
    (hboundary : ∀ d, degree M d = 2 → ∃ e ∈ outside M, M.turn.SameCycle d e) :
    ((outside M).filter (fun d => degree M d = 2)).card =
      ((orbits M.turn).filter (fun V => V.card = 2)).card := by
  refine Finset.card_nbij (orbit M.turn) ?_ ?_ ?_
  · intro d hd
    exact Finset.mem_filter.mpr ⟨orbit_mem_orbits _ _, (Finset.mem_filter.mp hd).2⟩
  · intro d hd e he hde
    have hd' := mem_orbit.mp (Finset.mem_filter.mp hd).1
    have he' := mem_orbit.mp (Finset.mem_filter.mp he).1
    exact hsimple d e (hd'.symm.trans he') (orbit_eq_iff.mp hde)
  · intro V hV
    obtain ⟨hV, hV₂⟩ := Finset.mem_filter.mp hV
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hV
    obtain ⟨e, he, hde⟩ := hboundary d hV₂
    have h : orbit M.turn d = orbit M.turn e := orbit_eq_iff.mpr hde
    have he₂ : degree M e = 2 := by rw [degree, ← h, hV₂]
    exact ⟨e, Finset.mem_filter.mpr ⟨he, he₂⟩, h.symm⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9c78af60dc77f888606d0b5edc810fc1c735f783/proofs/oeis-a198016.lean (via LTS Wiki)
lemma sum_card_add_filter {k : ℕ} (S : Finset (Finset (Fin k))) (a : ℕ)
    (h : ∀ F ∈ S, F.card = a ∨ F.card = a + 1) :
    (∑ F ∈ S, F.card) + (S.filter (fun F => F.card = a)).card = (a + 1) * S.card := by
  calc
    _ = ∑ F ∈ S, (F.card + if F.card = a then 1 else 0) := by
      simp [Finset.sum_add_distrib]
    _ = ∑ _F ∈ S, (a + 1) := by
      apply Finset.sum_congr rfl
      intro F hF
      obtain hF | hF := h F hF
      · simp [hF]
      · simp [hF]
    _ = _ := by simp [Nat.mul_comm]

/-- Counting darts at vertices and faces and using Euler's formula gives the boundary excess. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9c78af60dc77f888606d0b5edc810fc1c735f783/proofs/oeis-a198016.lean (via LTS Wiki)
lemma patch_boundary_count (word : List ℕ) (M : MapData) (h : IsPatch word M) :
    2 * word.count 2 = word.length + 3 := by
  obtain ⟨hflip, _, _, _, _, _, heuler, hsimple, hdegree, hfaces, hpent, _, d, hd, hword⟩ := h
  have hdegreeBoundary (e : Fin M.size) (he : degree M e = 2) :
      ∃ f ∈ outside M, M.turn.SameCycle e f := by
    rcases hdegree e with h₃ | ⟨_, hf⟩
    · omega
    · exact hf
  have hcount := (count_boundaryWord M d hd).trans (count_degreeTwo M hsimple hdegreeBoundary)
  have hcountWord : word.count 2 = ((orbits M.turn).filter (fun V => V.card = 2)).card := by
    rcases hword with hword | hword <;> simpa [hword] using hcount
  have hlength : word.length = (outside M).card := by
    have hlength' : (boundaryWord M d).length = (outside M).card := by simp [boundaryWord]
    rcases hword with hword | hword <;> simpa [hword] using hlength'
  have hvertexSizes (V : Finset (Fin M.size)) (hV : V ∈ orbits M.turn) :
      V.card = 2 ∨ V.card = 2 + 1 := by
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hV
    rcases hdegree e with he | ⟨he, _⟩
    · exact Or.inr he
    · exact Or.inl he
  have hvertices := sum_card_add_filter (orbits M.turn) 2 hvertexSizes
  rw [sum_card_orbits, ← hcountWord] at hvertices
  have hinside := sum_card_add_filter (inside M) 5 hfaces
  rw [hpent] at hinside
  have houtside : outside M ∈ orbits (face M) := orbit_mem_orbits _ _
  have hfaceDarts : (∑ F ∈ inside M, F.card) + (outside M).card = M.size := by
    rw [inside, Finset.sum_erase_add _ _ houtside, sum_card_orbits]
  have hfaceCount : (inside M).card + 1 = (orbits (face M)).card :=
    Finset.card_erase_add_one houtside
  have hflipPow : M.flip ^ 2 = 1 := by
    apply Equiv.ext
    intro e
    simpa [pow_two, Equiv.Perm.mul_apply] using (hflip e).1
  have hsupp : M.flip.support = Finset.univ := by
    ext e
    simp [(hflip e).2]
  have heven := Equiv.Perm.two_dvd_card_support hflipPow
  rw [hsupp, Finset.card_univ, Fintype.card_fin] at heven
  obtain ⟨edges, hedges⟩ := heven
  omega


end OMA.S_oeis_a197988.BoundaryAudit
end

/-! NoZero -/
section

namespace OMA.S_oeis_a197988

lemma degree_two_cycle {M : MapData} {d e : Fin M.size} (hd : degree M d = 2)
    (he : M.turn.SameCycle d e) : e = d ∨ e = M.turn d := by
  have hc := BoundaryAudit.isCycleOn_orbit M.turn d
  obtain ⟨i, hi, hie⟩ := hc.exists_pow_eq (mem_own_orbit M.turn d) ((mem_orbit M.turn d e).2 he)
  change i < degree M d at hi
  rw [hd] at hi
  have hi' : i=0 ∨ i=1 := by omega
  rcases hi' with rfl | rfl
  · exact Or.inl (by simpa using hie.symm)
  · exact Or.inr (by simpa using hie.symm)

lemma degree_two_turn_twice {M : MapData} {d : Fin M.size} (hd : degree M d = 2) :
    M.turn (M.turn d) = d := by
  have hc := (BoundaryAudit.isCycleOn_orbit M.turn d).pow_card_apply (mem_own_orbit M.turn d)
  change (M.turn ^ degree M d) d = d at hc
  simpa [hd, pow_two, Equiv.Perm.mul_apply] using hc

lemma degree_two_inverse {M : MapData} {d : Fin M.size} (hd : degree M d = 2) :
    M.turn.symm d = M.turn d := by
  apply M.turn.injective
  simpa using (degree_two_turn_twice hd).symm

lemma outside_apply {M : MapData} {d : Fin M.size} (hd : d ∈ outside M) :
    face M d ∈ outside M := by
  exact (mem_orbit _ _ _).2 ((mem_orbit _ _ _).1 hd).apply_right

lemma outside_symm_apply {M : MapData} {d : Fin M.size} (hd : d ∈ outside M) :
    (face M).symm d ∈ outside M := by
  exact (mem_orbit _ _ _).2 ((mem_orbit _ _ _).1 hd).symm_apply_right

lemma size_le_twice_boundary_of_degree_two {word : List ℕ} {M : MapData}
    (hm : IsPatch word M) (hd : ∀ d ∈ outside M, degree M d = 2) :
    M.size ≤ 2 * (outside M).card := by
  let U := (outside M).biUnion (orbit M.turn)
  have hu (d : Fin M.size) : d ∈ U ↔ ∃ e ∈ outside M, M.turn.SameCycle e d := by
    simp [U, mem_orbit]
  have hb {d : Fin M.size} (h : d ∈ outside M) : d ∈ U :=
    (hu d).2 ⟨d,h,Equiv.Perm.SameCycle.refl _ _⟩
  have ht {d e : Fin M.size} (hd' : d ∈ U) (he : M.turn.SameCycle d e) : e ∈ U := by
    obtain ⟨a,ha,had⟩ := (hu d).1 hd'
    exact (hu e).2 ⟨a,ha,had.trans he⟩
  have hf {d : Fin M.size} (hd' : d ∈ U) : M.flip d ∈ U := by
    obtain ⟨a,ha,had⟩ := (hu d).1 hd'
    rcases degree_two_cycle (hd a ha) had with hd_eq | hd_eq
    · subst d
      have hfa : M.flip a = M.turn (face M a) := by
        rw [← degree_two_inverse (hd _ (outside_apply ha))]
        simp [face, Equiv.Perm.mul_apply]
      rw [hfa]
      exact (hu _).2 ⟨face M a, outside_apply ha, (Equiv.Perm.SameCycle.refl _ _).apply_right⟩
    · rw [hd_eq]
      have hfa : M.flip (M.turn a) = (face M).symm a := by
        apply (face M).injective
        simpa [face, Equiv.Perm.mul_apply, (hm.1 (M.turn a)).1] using degree_two_turn_twice (hd a ha)
      rw [hfa]
      exact hb (outside_symm_apply ha)
  have hall : ∀ d : Fin M.size, d ∈ U := by
    intro d
    have hc := hm.2.2.2.1 M.root d
    have hr : M.root ∈ U := hb (mem_own_orbit _ _)
    induction hc with
    | refl => exact hr
    | @tail e f _ hef ih =>
      rcases hef with hturn | hflip
      · exact ht ih hturn
      · rw [← hflip]; exact hf ih
  have heq : U = Finset.univ := Finset.eq_univ_of_forall hall
  have hcard : U.card ≤ ∑ d ∈ outside M, (orbit M.turn d).card := Finset.card_biUnion_le
  rw [heq, Finset.card_univ, Fintype.card_fin] at hcard
  have hs : (∑ d ∈ outside M, (orbit M.turn d).card) = 2 * (outside M).card := by
    change (∑ d ∈ outside M, degree M d) = _
    rw [Finset.sum_congr rfl (fun d h => hd d h)]
    simp [mul_comm]
  omega

lemma no_zero_patch (M : MapData) : ¬ IsPatch (boundary 0) M := by
  intro hm
  obtain ⟨d,hd,hw⟩ := hm.2.2.2.2.2.2.2.2.2.2.2.2
  have hword : boundaryWord M d = [2,2,2] := by
    rcases hw with hw | hw <;> simpa [boundary, side] using hw
  have hc := BoundaryAudit.count_boundaryWord M d hd
  rw [hword] at hc
  have ho := outside_card hm
  have heq : (outside M).filter (fun e => degree M e = 2) = outside M := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    norm_num at hc ho
    omega
  have hh : ∀ e ∈ outside M, degree M e = 2 := by
    intro e he
    rw [← heq] at he
    exact (Finset.mem_filter.mp he).2
  have hu := size_le_twice_boundary_of_degree_two hm hh
  have hl := size_lower_bound hm
  omega

lemma classes_zero_isEmpty : IsEmpty (Classes (boundary 0)) := by
  constructor
  intro c
  exact Quot.inductionOn c (fun P => no_zero_patch P.val P.property)

end OMA.S_oeis_a197988
end

/-! Morphisms -/
section

namespace OMA.S_oeis_a197988

lemma map_perm_pow {A B : Type*} (p : Equiv.Perm A) (q : Equiv.Perm B)
    (f : A → B) (h : ∀ a, f (p a) = q (f a)) (n : ℕ) (a : A) :
    f ((p^n) a) = (q^n) (f a) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [pow_succ', Equiv.Perm.mul_apply, h] using congrArg q ih

lemma map_perm_sameCycle {A B : Type*} [Finite A]
    (p : Equiv.Perm A) (q : Equiv.Perm B) (f : A → B)
    (h : ∀ a, f (p a) = q (f a)) {a b : A} (hab : p.SameCycle a b) :
    q.SameCycle (f a) (f b) := by
  obtain ⟨n, rfl⟩ := hab.exists_nat_pow_eq
  rw [map_perm_pow p q f h]
  exact ⟨(n:ℤ), by simp⟩

lemma map_connected_surjective {M N : MapData}
    (hn : ∀ d e, Relation.ReflTransGen (adjacent N) d e)
    (f : Fin M.size → Fin N.size)
    (ht : ∀ d, f (M.turn d) = N.turn (f d))
    (hf : ∀ d, f (M.flip d) = N.flip (f d)) : Function.Surjective f := by
  intro e
  have hpath := hn (f M.root) e
  induction hpath with
  | refl => exact ⟨M.root, rfl⟩
  | @tail d e _ hde ih =>
    obtain ⟨a, rfl⟩ := ih
    rcases hde with hde | hde
    · obtain ⟨n, rfl⟩ := hde.exists_nat_pow_eq
      exact ⟨(M.turn^n) a, map_perm_pow _ _ _ ht _ _⟩
    · exact ⟨M.flip a, (hf a).trans hde⟩

lemma degree_sameCycle {M : MapData} {d e : Fin M.size}
    (h : M.turn.SameCycle d e) : degree M d = degree M e := by
  exact congrArg Finset.card (orbit_eq_of_mem M.turn d e ((mem_orbit _ _ _).2 h)).symm

lemma degree_three_turn_thrice {M : MapData} {d : Fin M.size} (hd : degree M d = 3) :
    M.turn (M.turn (M.turn d)) = d := by
  have hc := (BoundaryAudit.isCycleOn_orbit M.turn d).pow_card_apply (mem_own_orbit M.turn d)
  change (M.turn ^ degree M d) d = d at hc
  simpa [hd, pow_succ, Equiv.Perm.mul_apply] using hc

lemma degree_three_cycle {M : MapData} {d e : Fin M.size} (hd : degree M d = 3)
    (he : M.turn.SameCycle d e) : e=d ∨ e=M.turn d ∨ e=M.turn (M.turn d) := by
  have hc := BoundaryAudit.isCycleOn_orbit M.turn d
  obtain ⟨i, hi, hie⟩ := hc.exists_pow_eq (mem_own_orbit M.turn d) ((mem_orbit M.turn d e).2 he)
  change i < degree M d at hi
  rw [hd] at hi
  have hi' : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases hi' with rfl | rfl | rfl
  · exact Or.inl (by simpa using hie.symm)
  · exact Or.inr (Or.inl (by simpa using hie.symm))
  · exact Or.inr (Or.inr (by simpa [pow_two, Equiv.Perm.mul_apply] using hie.symm))

lemma turn_ne_of_degree_gt_one {M : MapData} {d : Fin M.size} (h : 1<degree M d) :
    M.turn d ≠ d := by
  intro he
  have ho : orbit M.turn d = {d} := by
    ext e
    simp only [mem_orbit, Finset.mem_singleton]
    constructor
    · intro hh
      obtain ⟨n, rfl⟩ := hh.exists_nat_pow_eq
      clear hh
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, he]
    · rintro rfl
      exact Equiv.Perm.SameCycle.refl _ _
  have hh : degree M d=1 := by simp [degree, ho]
  omega

lemma degree_three_inverse_ne {M : MapData} {d : Fin M.size} (hd : degree M d=3) :
    M.turn d ≠ M.turn.symm d := by
  intro he
  have h2 : M.turn (M.turn d)=d := by rw [he]; exact M.turn.apply_symm_apply d
  have h3 := degree_three_turn_thrice hd
  rw [h2] at h3
  exact turn_ne_of_degree_gt_one (by omega) h3

end OMA.S_oeis_a197988
end

/-! LocalGeometry -/
section

namespace OMA.S_oeis_a197988

lemma pentagon_triangle_forces_three {word : List ℕ} {M : MapData}
    (hM : IsPatch word M) (a b c : Fin M.size)
    (ha : degree M a=3) (hc : degree M c=3) (hab : M.turn a=b)
    (hbc : M.turn b=c ∨ M.turn (M.flip (M.turn b))=c)
    (hca : M.turn c=a ∨ M.turn (M.flip (M.turn c))=a) :
    M.turn b=c ∧ M.turn c=a := by
  have ha3 := degree_three_turn_thrice ha
  rcases hbc with hbc | hbc
  · refine ⟨hbc, ?_⟩
    simpa [hab,hbc] using ha3
  · rcases hca with hca | hca
    · have hc3 := degree_three_turn_thrice hc
      rw [hca,hab] at hc3
      exact ⟨hc3,hca⟩
    · have hi : M.flip (M.turn c)=M.turn b := by
        apply M.turn.injective
        rw [hca]
        simpa [hab] using ha3.symm
      have hi' : M.flip (M.turn b)=M.turn c := by rw [← hi, (hM.1 (M.turn c)).1]
      have h2 : M.turn (M.turn c)=c := by simpa only [hi'] using hbc
      have h3 := degree_three_turn_thrice hc
      rw [h2] at h3
      exact False.elim (turn_ne_of_degree_gt_one (by omega) h3)

lemma face_reverse {word : List ℕ} {M : MapData} (hM : IsPatch word M) (d : Fin M.size) :
    face M (M.turn.symm d) = M.turn ((face M).symm d) := by
  have he : M.flip (M.turn.symm d) = (face M).symm d := by
    apply (face M).injective
    simp [face, Equiv.Perm.mul_apply, (hM.1 (M.turn.symm d)).1]
  simpa [face, Equiv.Perm.mul_apply] using congrArg M.turn he

lemma face_inner {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    {d : Fin M.size} (hd : degree M d=3) :
    face M (M.flip (M.turn d)) = M.turn.symm d := by
  apply M.turn.injective
  simpa [face, Equiv.Perm.mul_apply, (hM.1 (M.turn d)).1] using degree_three_turn_thrice hd

lemma face_cycle_inside {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    {d : Fin M.size} (hd : d ∉ outside M) :
    (orbit (face M) d).card=5 ∨ (orbit (face M) d).card=6 := by
  apply hM.2.2.2.2.2.2.2.2.2.1
  apply Finset.mem_erase.mpr
  refine ⟨?_,orbit_mem_orbits _ _⟩
  intro he
  exact hd (he ▸ mem_own_orbit (face M) d)

lemma interior_no_four_cycle {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    {d : Fin M.size} (hd : d ∉ outside M) : (face M^4) d ≠ d := by
  intro h4
  have hc := (BoundaryAudit.isCycleOn_orbit (face M) d).pow_apply_eq (n:=4) (mem_own_orbit _ _)
  have hdiv := hc.mp h4
  rcases face_cycle_inside hM hd with h | h <;> rw [h] at hdiv <;> norm_num at hdiv

end OMA.S_oeis_a197988
end

/-! FirstBoundary -/
section

namespace OMA.S_oeis_a197988

lemma turn_not_outside {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    {d : Fin M.size} (hd : d ∈ outside M) : M.turn d ∉ outside M := by
  intro ht
  have he := hM.2.2.2.2.2.2.2.1 d (M.turn d)
    (((mem_orbit _ _ _).1 hd).symm.trans ((mem_orbit _ _ _).1 ht))
    ((Equiv.Perm.SameCycle.refl M.turn d).apply_right)
  have hdeg : 1<degree M d := by
    rcases hM.2.2.2.2.2.2.2.2.1 d with hh | ⟨hh,_⟩ <;> omega
  exact turn_ne_of_degree_gt_one hdeg he.symm

lemma inverse_turn_not_outside {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    {d : Fin M.size} (hd : d ∈ outside M) : M.turn.symm d ∉ outside M := by
  intro ht
  have he := turn_not_outside hM ht
  exact he (by simpa using hd)

lemma inward_degree_three {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    {d : Fin M.size} (hd : d ∈ outside M) (hdeg : degree M d=3) :
    degree M (M.flip (M.turn d))=3 := by
  have hn : M.flip (M.turn d) ∉ outside M := by
    intro he
    have hh := outside_apply he
    rw [face_inner hM hdeg] at hh
    exact inverse_turn_not_outside hM hd hh
  rcases hM.2.2.2.2.2.2.2.2.1 (M.flip (M.turn d)) with h | ⟨h,e,he,hs⟩
  · exact h
  · have hedeg : degree M e=2 := (degree_sameCycle hs).symm.trans h
    rcases degree_two_cycle hedeg hs.symm with hc | hc
    · exact False.elim (hn (hc ▸ he))
    · have hf : M.flip (M.turn e) = (face M).symm e := by
        apply (face M).injective
        simpa [face, Equiv.Perm.mul_apply, (hM.1 (M.turn e)).1] using degree_two_turn_twice hedeg
      have hh := congrArg M.flip hc
      rw [(hM.1 (M.turn d)).1,hf] at hh
      exact False.elim (turn_not_outside hM hd (hh.symm ▸ outside_symm_apply he))

structure FirstFrame (M : MapData) where
  x : Fin 9 → Fin M.size
  onBoundary : ∀ i, x i ∈ outside M
  next : ∀ i, face M (x i) = x (i+1)
  valence : ∀ i, degree M (x i) = if i.val % 3 = 2 then 3 else 2

lemma exists_firstFrame {M : MapData} (hM : IsPatch (boundary 1) M) :
    Nonempty (FirstFrame M) := by
  obtain ⟨d, hd, hw⟩ := hM.2.2.2.2.2.2.2.2.2.2.2.2
  have hcard : (outside M).card=9 := by simpa using outside_card hM
  let x : Fin 9 → Fin M.size := fun i => (face M ^ i.val) d
  have hmem (i : Fin 9) : x i ∈ outside M :=
    (mem_orbit _ _ _).2 (((mem_orbit _ _ _).1 hd).pow_right)
  have hperiod : (face M^9) d=d := by
    have hh := (BoundaryAudit.isCycleOn_orbit (face M) M.root).pow_card_apply hd
    change (face M ^ (outside M).card) d=d at hh
    simpa [hcard] using hh
  have hnext (i : Fin 9) : face M (x i)=x (i+1) := by
    fin_cases i <;> first | rfl | simpa [x, pow_succ', Equiv.Perm.mul_apply] using hperiod
  have hlist : boundaryWord M d = (List.range 9).map (fun j => degree M ((face M^j) d)) := by
    simp only [boundaryWord,hcard]
  rcases hw with hw | hw
  · have hh := hlist.symm.trans hw
    have h0 : degree M (x 0)=2 := by
      have hh' := congrArg (fun l : List ℕ => l[0]?) hh
      simpa [boundary, side, x] using hh'
    have h1 : degree M (x 1)=2 := by
      have hh' := congrArg (fun l : List ℕ => l[1]?) hh
      simpa [boundary, side, x] using hh'
    have h2 : degree M (x 2)=3 := by
      have hh' := congrArg (fun l : List ℕ => l[2]?) hh
      simpa [boundary, side, x] using hh'
    have h3 : degree M (x 3)=2 := by
      have hh' := congrArg (fun l : List ℕ => l[3]?) hh
      simpa [boundary, side, x] using hh'
    have h4 : degree M (x 4)=2 := by
      have hh' := congrArg (fun l : List ℕ => l[4]?) hh
      simpa [boundary, side, x] using hh'
    have h5 : degree M (x 5)=3 := by
      have hh' := congrArg (fun l : List ℕ => l[5]?) hh
      simpa [boundary, side, x] using hh'
    have h6 : degree M (x 6)=2 := by
      have hh' := congrArg (fun l : List ℕ => l[6]?) hh
      simpa [boundary, side, x] using hh'
    have h7 : degree M (x 7)=2 := by
      have hh' := congrArg (fun l : List ℕ => l[7]?) hh
      simpa [boundary, side, x] using hh'
    have h8 : degree M (x 8)=3 := by
      have hh' := congrArg (fun l : List ℕ => l[8]?) hh
      simpa [boundary, side, x] using hh'
    refine ⟨⟨x, ?_, ?_, ?_⟩⟩
    · intro i; exact hmem _
    · intro i; exact hnext _
    · intro i; fin_cases i <;> simp_all
  · have hh := hlist.symm.trans hw
    have h0 : degree M (x 0)=3 := by
      have hh' := congrArg (fun l : List ℕ => l[0]?) hh
      simpa [boundary, side, x] using hh'
    have h1 : degree M (x 1)=2 := by
      have hh' := congrArg (fun l : List ℕ => l[1]?) hh
      simpa [boundary, side, x] using hh'
    have h2 : degree M (x 2)=2 := by
      have hh' := congrArg (fun l : List ℕ => l[2]?) hh
      simpa [boundary, side, x] using hh'
    have h3 : degree M (x 3)=3 := by
      have hh' := congrArg (fun l : List ℕ => l[3]?) hh
      simpa [boundary, side, x] using hh'
    have h4 : degree M (x 4)=2 := by
      have hh' := congrArg (fun l : List ℕ => l[4]?) hh
      simpa [boundary, side, x] using hh'
    have h5 : degree M (x 5)=2 := by
      have hh' := congrArg (fun l : List ℕ => l[5]?) hh
      simpa [boundary, side, x] using hh'
    have h6 : degree M (x 6)=3 := by
      have hh' := congrArg (fun l : List ℕ => l[6]?) hh
      simpa [boundary, side, x] using hh'
    have h7 : degree M (x 7)=2 := by
      have hh' := congrArg (fun l : List ℕ => l[7]?) hh
      simpa [boundary, side, x] using hh'
    have h8 : degree M (x 8)=2 := by
      have hh' := congrArg (fun l : List ℕ => l[8]?) hh
      simpa [boundary, side, x] using hh'
    refine ⟨⟨fun i => x (i+1), ?_, ?_, ?_⟩⟩
    · intro i; exact hmem _
    · intro i; exact hnext _
    · intro i; fin_cases i <;> simp_all

namespace FirstFrame

variable {M : MapData} (B : FirstFrame M)

def corner (i : Fin 3) : Fin M.size := B.x ⟨3*i.val+2, by omega⟩
def inward (i : Fin 3) : Fin M.size := M.flip (M.turn (B.corner i))

lemma corner_mem (i : Fin 3) : B.corner i ∈ outside M := B.onBoundary _
lemma corner_degree (i : Fin 3) : degree M (B.corner i)=3 := by
  unfold corner
  rw [B.valence]
  simp

lemma inward_degree {word : List ℕ} (hM : IsPatch word M) (i : Fin 3) :
    degree M (B.inward i)=3 := inward_degree_three hM (B.corner_mem i) (B.corner_degree i)

lemma previous (i : Fin 9) : (face M).symm (B.x (i+1)) = B.x i := by
  rw [← B.next i]
  exact (face M).symm_apply_apply _

lemma reverse_step {word : List ℕ} (hM : IsPatch word M) (i : Fin 9) :
    face M (M.turn.symm (B.x (i+1))) = M.turn (B.x i) := by
  rw [face_reverse hM, B.previous]

lemma arc {word : List ℕ} (hM : IsPatch word M) (i : Fin 3) :
    (face M^4) (B.inward (i+1)) = M.turn (B.corner i) := by
  fin_cases i
  · have ha : degree M (B.x 4)=2 := by simpa using B.valence 4
    have hb : degree M (B.x 3)=2 := by simpa using B.valence 3
    change (face M^4) (M.flip (M.turn (B.corner 1))) = M.turn (B.corner 0)
    simp only [pow_succ', pow_zero, Equiv.Perm.one_apply, Equiv.Perm.mul_apply]
    rw [face_inner hM (B.corner_degree 1)]
    change face M (face M (face M (M.turn.symm (B.x 5)))) = M.turn (B.x 2)
    have hr0 := B.reverse_step hM 4
    rw [show (4:Fin 9)+1=5 by decide] at hr0
    have hr1 := B.reverse_step hM 3
    rw [show (3:Fin 9)+1=4 by decide] at hr1
    have hr2 := B.reverse_step hM 2
    rw [show (2:Fin 9)+1=3 by decide] at hr2
    rw [hr0, ← degree_two_inverse ha, hr1, ← degree_two_inverse hb, hr2]
  · have ha : degree M (B.x 7)=2 := by simpa using B.valence 7
    have hb : degree M (B.x 6)=2 := by simpa using B.valence 6
    change (face M^4) (M.flip (M.turn (B.corner 2))) = M.turn (B.corner 1)
    simp only [pow_succ', pow_zero, Equiv.Perm.one_apply, Equiv.Perm.mul_apply]
    rw [face_inner hM (B.corner_degree 2)]
    change face M (face M (face M (M.turn.symm (B.x 8)))) = M.turn (B.x 5)
    have hr0 := B.reverse_step hM 7
    rw [show (7:Fin 9)+1=8 by decide] at hr0
    have hr1 := B.reverse_step hM 6
    rw [show (6:Fin 9)+1=7 by decide] at hr1
    have hr2 := B.reverse_step hM 5
    rw [show (5:Fin 9)+1=6 by decide] at hr2
    rw [hr0, ← degree_two_inverse ha, hr1, ← degree_two_inverse hb, hr2]
  · have ha : degree M (B.x 1)=2 := by simpa using B.valence 1
    have hb : degree M (B.x 0)=2 := by simpa using B.valence 0
    change (face M^4) (M.flip (M.turn (B.corner 0))) = M.turn (B.corner 2)
    simp only [pow_succ', pow_zero, Equiv.Perm.one_apply, Equiv.Perm.mul_apply]
    rw [face_inner hM (B.corner_degree 0)]
    change face M (face M (face M (M.turn.symm (B.x 2)))) = M.turn (B.x 8)
    have hr0 := B.reverse_step hM 1
    rw [show (1:Fin 9)+1=2 by decide] at hr0
    have hr1 := B.reverse_step hM 0
    rw [show (0:Fin 9)+1=1 by decide] at hr1
    have hr2 := B.reverse_step hM 8
    rw [show (8:Fin 9)+1=0 by decide] at hr2
    rw [hr0, ← degree_two_inverse ha, hr1, ← degree_two_inverse hb, hr2]

lemma power_eq (k : ℕ) (hk : k<9) : (face M^k) (B.x 0)=B.x ⟨k,hk⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), B.next]
    congr 1
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_mk, Fin.val_one]
    omega

lemma covers (hcard : (outside M).card=9) {d : Fin M.size} (hd : d ∈ outside M) :
    ∃ i, B.x i=d := by
  have hc := BoundaryAudit.isCycleOn_orbit (face M) M.root
  obtain ⟨k,hk,he⟩ := hc.exists_pow_eq (B.onBoundary 0) hd
  change k < (outside M).card at hk
  rw [hcard] at hk
  exact ⟨⟨k,hk⟩, (B.power_eq k hk).symm.trans he⟩

lemma flip_boundary (i : Fin 9) : M.flip (B.x i)=M.turn.symm (B.x (i+1)) := by
  apply M.turn.injective
  simpa [face,Equiv.Perm.mul_apply] using B.next i

lemma reverse_samecycle {word : List ℕ} (hM : IsPatch word M) :
    ∀ j : Fin 9, ∃ i : Fin 3,
      (face M).SameCycle (M.turn.symm (B.x j)) (M.turn (B.corner i)) := by
  have hs (j : Fin 9) : (face M).SameCycle (M.turn.symm (B.x (j+1))) (M.turn (B.x j)) := by
    rw [← B.reverse_step hM j]
    exact (Equiv.Perm.SameCycle.refl _ _).apply_right
  have h0 := hs 0
  rw [show (0:Fin 9)+1=1 by decide] at h0
  have hd0 : degree M (B.x 0)=2 := by simpa using B.valence 0
  rw [← degree_two_inverse hd0] at h0
  have h1 := hs 1
  rw [show (1:Fin 9)+1=2 by decide] at h1
  have hd1 : degree M (B.x 1)=2 := by simpa using B.valence 1
  rw [← degree_two_inverse hd1] at h1
  have h2 := hs 2
  rw [show (2:Fin 9)+1=3 by decide] at h2
  have h3 := hs 3
  rw [show (3:Fin 9)+1=4 by decide] at h3
  have hd3 : degree M (B.x 3)=2 := by simpa using B.valence 3
  rw [← degree_two_inverse hd3] at h3
  have h4 := hs 4
  rw [show (4:Fin 9)+1=5 by decide] at h4
  have hd4 : degree M (B.x 4)=2 := by simpa using B.valence 4
  rw [← degree_two_inverse hd4] at h4
  have h5 := hs 5
  rw [show (5:Fin 9)+1=6 by decide] at h5
  have h6 := hs 6
  rw [show (6:Fin 9)+1=7 by decide] at h6
  have hd6 : degree M (B.x 6)=2 := by simpa using B.valence 6
  rw [← degree_two_inverse hd6] at h6
  have h7 := hs 7
  rw [show (7:Fin 9)+1=8 by decide] at h7
  have hd7 : degree M (B.x 7)=2 := by simpa using B.valence 7
  rw [← degree_two_inverse hd7] at h7
  have h8 := hs 8
  rw [show (8:Fin 9)+1=0 by decide] at h8
  intro j
  fin_cases j
  · exact ⟨2,h8⟩
  · exact ⟨2,h0.trans h8⟩
  · exact ⟨2,h1.trans (h0.trans h8)⟩
  · exact ⟨0,h2⟩
  · exact ⟨0,h3.trans h2⟩
  · exact ⟨0,h4.trans (h3.trans h2)⟩
  · exact ⟨1,h5⟩
  · exact ⟨1,h6.trans h5⟩
  · exact ⟨1,h7.trans (h6.trans h5)⟩

lemma rim_supplies_pentagon (hM : IsPatch (boundary 1) M) :
    ∃ i : Fin 3, (orbit (face M) (M.turn (B.corner i))).card=5 := by
  obtain ⟨d,hd,F,hF,h5,hdf⟩ := hM.2.2.2.2.2.2.2.2.2.2.2.1
  have hcard : (outside M).card=9 := by simpa using outside_card hM
  obtain ⟨j,rfl⟩ := B.covers hcard hd
  obtain ⟨i,hi⟩ := B.reverse_samecycle hM (j+1)
  rw [← B.flip_boundary j] at hi
  have horb : orbit (face M) (M.flip (B.x j)) = F := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hF).2
    exact orbit_eq_of_mem _ _ _ hdf
  refine ⟨i, ?_⟩
  have he := orbit_eq_of_mem (face M) (M.flip (B.x j)) (M.turn (B.corner i)) ((mem_orbit _ _ _).2 hi)
  rw [he,horb,h5]

lemma arc_alternatives {word : List ℕ} (hM : IsPatch word M) (i : Fin 3) :
    M.turn (B.inward i)=B.inward (i+1) ∨
    M.turn (M.flip (M.turn (B.inward i)))=B.inward (i+1) := by
  have hb := turn_not_outside hM (B.corner_mem i)
  have ha := B.arc hM i
  have hc := BoundaryAudit.isCycleOn_orbit (face M) (M.turn (B.corner i))
  have hp := hc.pow_card_apply (mem_own_orbit _ _)
  rcases face_cycle_inside hM hb with h5 | h6
  · left
    apply (face M^4).injective
    rw [ha]
    change (face M^4) (face M (M.turn (B.corner i))) = M.turn (B.corner i)
    rw [h5] at hp
    simpa [pow_succ, Equiv.Perm.mul_apply] using hp
  · right
    apply (face M^4).injective
    rw [ha]
    change (face M^4) ((face M^2) (M.turn (B.corner i))) = M.turn (B.corner i)
    rw [h6] at hp
    simpa only [show 6=4+2 by rfl, pow_add, Equiv.Perm.mul_apply] using hp

lemma arc_pentagon {word : List ℕ} (hM : IsPatch word M) (i : Fin 3)
    (hp : (orbit (face M) (M.turn (B.corner i))).card=5) :
    M.turn (B.inward i)=B.inward (i+1) := by
  apply (face M^4).injective
  rw [B.arc hM i]
  change (face M^4) (face M (M.turn (B.corner i))) = M.turn (B.corner i)
  have hh := (BoundaryAudit.isCycleOn_orbit (face M) (M.turn (B.corner i))).pow_card_apply
    (mem_own_orbit _ _)
  rw [hp] at hh
  simpa [pow_succ, Equiv.Perm.mul_apply] using hh

lemma all_arcs_pentagonal {word : List ℕ} (hM : IsPatch word M)
    (hp : ∃ i : Fin 3, M.turn (B.inward i)=B.inward (i+1)) :
    ∀ i : Fin 3, M.turn (B.inward i)=B.inward (i+1) := by
  obtain ⟨i,hi⟩ := hp
  have ha := B.arc_alternatives hM (i+1)
  have hb := B.arc_alternatives hM (i+2)
  have hmod1 : (i+1)+1=i+2 := by omega
  have hmod2 : (i+2)+1=i := by omega
  rw [hmod1] at ha
  rw [hmod2] at hb
  have h := pentagon_triangle_forces_three hM (B.inward i) (B.inward (i+1)) (B.inward (i+2))
    (B.inward_degree hM i) (B.inward_degree hM (i+2)) hi ha hb
  intro j
  have hj : j=i ∨ j=i+1 ∨ j=i+2 := by omega
  rcases hj with rfl | rfl | rfl
  · exact hi
  · simpa only [hmod1] using h.1
  · simpa only [hmod2] using h.2

end FirstFrame
end OMA.S_oeis_a197988
end

/-! CanonicalOne -/
section

namespace OMA.S_oeis_a197988

namespace CanonicalOne

def turn : Equiv.Perm (Fin 24) where
  toFun := ![9,10,18,12,13,19,15,16,20,0,1,2,3,4,5,6,7,8,11,14,17,22,23,21]
  invFun := ![9,10,11,12,13,14,15,16,17,0,1,18,3,4,19,6,7,20,2,5,8,23,21,22]
  left_inv := by decide
  right_inv := by decide

def flip : Equiv.Perm (Fin 24) where
  toFun := ![10,11,12,13,14,15,16,17,9,8,0,1,2,3,4,5,6,7,21,22,23,18,19,20]
  invFun := ![10,11,12,13,14,15,16,17,9,8,0,1,2,3,4,5,6,7,21,22,23,18,19,20]
  left_inv := by decide
  right_inv := by decide

abbrev map : MapData := ⟨24,flip,turn,0⟩

end CanonicalOne

namespace FirstFrame
variable {M : MapData} (B : FirstFrame M)

def canonicalMap : Fin 24 → Fin M.size := ![B.x 0,B.x 1,B.x 2,B.x 3,B.x 4,B.x 5,B.x 6,B.x 7,B.x 8,M.turn.symm (B.x 0),M.turn.symm (B.x 1),M.turn.symm (B.x 2),M.turn.symm (B.x 3),M.turn.symm (B.x 4),M.turn.symm (B.x 5),M.turn.symm (B.x 6),M.turn.symm (B.x 7),M.turn.symm (B.x 8),M.turn (B.corner 0),M.turn (B.corner 1),M.turn (B.corner 2),B.inward 0,B.inward 1,B.inward 2]

lemma inward_turn (hM : IsPatch (boundary 1) M) (i : Fin 3) :
    M.turn (B.inward i)=B.inward (i+1) := by
  apply B.all_arcs_pentagonal hM
  obtain ⟨j,hj⟩ := B.rim_supplies_pentagon hM
  exact ⟨j,B.arc_pentagon hM j hj⟩

lemma canonicalMap_turn (hM : IsPatch (boundary 1) M) :
    ∀ d, B.canonicalMap (CanonicalOne.map.turn d)=M.turn (B.canonicalMap d) := by
  intro d
  fin_cases d
  · change M.turn.symm (B.x 0)=M.turn (B.x 0)
    apply degree_two_inverse
    simpa using B.valence 0
  · change M.turn.symm (B.x 1)=M.turn (B.x 1)
    apply degree_two_inverse
    simpa using B.valence 1
  · rfl
  · change M.turn.symm (B.x 3)=M.turn (B.x 3)
    apply degree_two_inverse
    simpa using B.valence 3
  · change M.turn.symm (B.x 4)=M.turn (B.x 4)
    apply degree_two_inverse
    simpa using B.valence 4
  · rfl
  · change M.turn.symm (B.x 6)=M.turn (B.x 6)
    apply degree_two_inverse
    simpa using B.valence 6
  · change M.turn.symm (B.x 7)=M.turn (B.x 7)
    apply degree_two_inverse
    simpa using B.valence 7
  · rfl
  · exact (M.turn.apply_symm_apply _).symm
  · exact (M.turn.apply_symm_apply _).symm
  · exact (M.turn.apply_symm_apply _).symm
  · exact (M.turn.apply_symm_apply _).symm
  · exact (M.turn.apply_symm_apply _).symm
  · exact (M.turn.apply_symm_apply _).symm
  · exact (M.turn.apply_symm_apply _).symm
  · exact (M.turn.apply_symm_apply _).symm
  · exact (M.turn.apply_symm_apply _).symm
  · change M.turn.symm (B.corner 0)=M.turn (M.turn (B.corner 0))
    apply M.turn.injective
    rw [M.turn.apply_symm_apply,degree_three_turn_thrice (B.corner_degree 0)]
  · change M.turn.symm (B.corner 1)=M.turn (M.turn (B.corner 1))
    apply M.turn.injective
    rw [M.turn.apply_symm_apply,degree_three_turn_thrice (B.corner_degree 1)]
  · change M.turn.symm (B.corner 2)=M.turn (M.turn (B.corner 2))
    apply M.turn.injective
    rw [M.turn.apply_symm_apply,degree_three_turn_thrice (B.corner_degree 2)]
  · have hh := B.inward_turn hM 0
    rw [show (0:Fin 3)+1=1 by decide] at hh
    exact hh.symm
  · have hh := B.inward_turn hM 1
    rw [show (1:Fin 3)+1=2 by decide] at hh
    exact hh.symm
  · have hh := B.inward_turn hM 2
    rw [show (2:Fin 3)+1=0 by decide] at hh
    exact hh.symm

lemma canonicalMap_flip (hM : IsPatch (boundary 1) M) :
    ∀ d, B.canonicalMap (CanonicalOne.map.flip d)=M.flip (B.canonicalMap d) := by
  intro d
  fin_cases d
  · have hh := B.flip_boundary 0
    rw [show (0:Fin 9)+1=1 by decide] at hh
    exact hh.symm
  · have hh := B.flip_boundary 1
    rw [show (1:Fin 9)+1=2 by decide] at hh
    exact hh.symm
  · have hh := B.flip_boundary 2
    rw [show (2:Fin 9)+1=3 by decide] at hh
    exact hh.symm
  · have hh := B.flip_boundary 3
    rw [show (3:Fin 9)+1=4 by decide] at hh
    exact hh.symm
  · have hh := B.flip_boundary 4
    rw [show (4:Fin 9)+1=5 by decide] at hh
    exact hh.symm
  · have hh := B.flip_boundary 5
    rw [show (5:Fin 9)+1=6 by decide] at hh
    exact hh.symm
  · have hh := B.flip_boundary 6
    rw [show (6:Fin 9)+1=7 by decide] at hh
    exact hh.symm
  · have hh := B.flip_boundary 7
    rw [show (7:Fin 9)+1=8 by decide] at hh
    exact hh.symm
  · have hh := B.flip_boundary 8
    rw [show (8:Fin 9)+1=0 by decide] at hh
    exact hh.symm
  · have hh := B.flip_boundary 8
    rw [show (8:Fin 9)+1=0 by decide] at hh
    change B.x 8=M.flip (M.turn.symm (B.x 0))
    rw [← hh,(hM.1 (B.x 8)).1]
  · have hh := B.flip_boundary 0
    rw [show (0:Fin 9)+1=1 by decide] at hh
    change B.x 0=M.flip (M.turn.symm (B.x 1))
    rw [← hh,(hM.1 (B.x 0)).1]
  · have hh := B.flip_boundary 1
    rw [show (1:Fin 9)+1=2 by decide] at hh
    change B.x 1=M.flip (M.turn.symm (B.x 2))
    rw [← hh,(hM.1 (B.x 1)).1]
  · have hh := B.flip_boundary 2
    rw [show (2:Fin 9)+1=3 by decide] at hh
    change B.x 2=M.flip (M.turn.symm (B.x 3))
    rw [← hh,(hM.1 (B.x 2)).1]
  · have hh := B.flip_boundary 3
    rw [show (3:Fin 9)+1=4 by decide] at hh
    change B.x 3=M.flip (M.turn.symm (B.x 4))
    rw [← hh,(hM.1 (B.x 3)).1]
  · have hh := B.flip_boundary 4
    rw [show (4:Fin 9)+1=5 by decide] at hh
    change B.x 4=M.flip (M.turn.symm (B.x 5))
    rw [← hh,(hM.1 (B.x 4)).1]
  · have hh := B.flip_boundary 5
    rw [show (5:Fin 9)+1=6 by decide] at hh
    change B.x 5=M.flip (M.turn.symm (B.x 6))
    rw [← hh,(hM.1 (B.x 5)).1]
  · have hh := B.flip_boundary 6
    rw [show (6:Fin 9)+1=7 by decide] at hh
    change B.x 6=M.flip (M.turn.symm (B.x 7))
    rw [← hh,(hM.1 (B.x 6)).1]
  · have hh := B.flip_boundary 7
    rw [show (7:Fin 9)+1=8 by decide] at hh
    change B.x 7=M.flip (M.turn.symm (B.x 8))
    rw [← hh,(hM.1 (B.x 7)).1]
  · rfl
  · rfl
  · rfl
  · exact (hM.1 (M.turn (B.corner 0))).1.symm
  · exact (hM.1 (M.turn (B.corner 1))).1.symm
  · exact (hM.1 (M.turn (B.corner 2))).1.symm

lemma canonicalMap_surjective (hM : IsPatch (boundary 1) M) : Function.Surjective B.canonicalMap :=
  map_connected_surjective (M:=CanonicalOne.map) (N:=M) hM.2.2.2.1 B.canonicalMap (B.canonicalMap_turn hM) (B.canonicalMap_flip hM)

include B in
lemma size_eq_twenty_four (hM : IsPatch (boundary 1) M) : M.size=24 := by
  have hlow := size_lower_bound hM
  have hupp := Fintype.card_le_of_surjective _ (B.canonicalMap_surjective hM)
  simp only [Fintype.card_fin] at hupp
  omega

lemma canonicalMap_bijective (hM : IsPatch (boundary 1) M) : Function.Bijective B.canonicalMap := by
  have hs := B.canonicalMap_surjective hM
  refine ⟨?_,hs⟩
  exact hs.injective_of_finite (finCongr (B.size_eq_twenty_four hM).symm)

noncomputable def canonicalEquiv (hM : IsPatch (boundary 1) M) : Fin 24 ≃ Fin M.size :=
  Equiv.ofBijective B.canonicalMap (B.canonicalMap_bijective hM)

end FirstFrame

lemma size_first_patch {M : MapData} (hM : IsPatch (boundary 1) M) : M.size=24 := by
  obtain ⟨B⟩ := exists_firstFrame hM
  exact B.size_eq_twenty_four hM

lemma finite_classes_one : Finite (Classes (boundary 1)) :=
  finite_classes_of_bound _ 24 (fun _ h => (size_first_patch h).le)

lemma first_patches_isomorphic {M N : MapData}
    (hM : IsPatch (boundary 1) M) (hN : IsPatch (boundary 1) N) : Isomorphic M N := by
  obtain ⟨B⟩ := exists_firstFrame hM
  obtain ⟨C⟩ := exists_firstFrame hN
  let e := B.canonicalEquiv hM
  let f := C.canonicalEquiv hN
  let h := e.symm.trans f
  have heturn : ∀ d, e (CanonicalOne.map.turn d)=M.turn (e d) := B.canonicalMap_turn hM
  have heflip : ∀ d, e (CanonicalOne.map.flip d)=M.flip (e d) := B.canonicalMap_flip hM
  have hfturn : ∀ d, f (CanonicalOne.map.turn d)=N.turn (f d) := C.canonicalMap_turn hN
  have hfflip : ∀ d, f (CanonicalOne.map.flip d)=N.flip (f d) := C.canonicalMap_flip hN
  have hiturn (d) : e.symm (M.turn d)=CanonicalOne.map.turn (e.symm d) := by
    apply e.injective
    rw [e.apply_symm_apply,heturn,e.apply_symm_apply]
  have hiflip (d) : e.symm (M.flip d)=CanonicalOne.map.flip (e.symm d) := by
    apply e.injective
    rw [e.apply_symm_apply,heflip,e.apply_symm_apply]
  have hturn (d) : h (M.turn d)=N.turn (h d) := by
    change f (e.symm (M.turn d))=N.turn (f (e.symm d))
    rw [hiturn,hfturn]
  have hflip (d) : h (M.flip d)=N.flip (h d) := by
    change f (e.symm (M.flip d))=N.flip (f (e.symm d))
    rw [hiflip,hfflip]
  refine ⟨h,hflip,Or.inl ⟨hturn,?_⟩⟩
  have hrM : (face M).SameCycle (e 0) M.root := ((mem_orbit _ _ _).1 (B.onBoundary 0)).symm
  have hrN : (face N).SameCycle (f 0) N.root := ((mem_orbit _ _ _).1 (C.onBoundary 0)).symm
  have hface (d) : h (face M d)=face N (h d) := by
    simp only [face,Equiv.Perm.mul_apply,hturn,hflip]
  have hh := map_perm_sameCycle (face M) (face N) h hface hrM
  have he0 : h (e 0)=f 0 := by simp [h]
  rw [he0] at hh
  exact hh.symm.trans hrN

lemma classes_one_subsingleton : Subsingleton (Classes (boundary 1)) := by
  constructor
  intro a b
  induction a using Quot.inductionOn with
  | h a =>
    induction b using Quot.inductionOn with
    | h b => exact Quot.sound (first_patches_isomorphic a.property b.property)

lemma card_classes_one : Nat.card (Classes (boundary 1))=1 := by
  let := classes_one_subsingleton
  let := classes_one_nonempty
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩

end OMA.S_oeis_a197988
end

/-! Arithmetic -/
section

namespace OMA.S_oeis_a197988
open PowerSeries

def linearSeries : PowerSeries ℚ := PowerSeries.mk fun n => (n:ℚ)
def cubicSeries : PowerSeries ℚ := PowerSeries.mk fun n => (n:ℚ)^3
def epsilonSeries : PowerSeries ℚ := PowerSeries.mk fun n =>
  if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

lemma linearSeries_gf : linearSeries * (1-X)^2 = X := by
  rw [show (1-(X:PowerSeries ℚ))^2 = 1-X-X+X^2 by ring, mul_add, mul_sub, mul_sub, mul_one]
  ext n
  have h1 : coeff n (linearSeries * X) =
      if 1≤n then coeff (n-1) linearSeries else 0 := by
    simpa using coeff_mul_X_pow' linearSeries 1 n
  simp only [map_add,map_sub,h1,coeff_mul_X_pow',coeff_X,linearSeries,coeff_mk]
  cases n with
  | zero => norm_num
  | succ n =>
    cases n with
    | zero => norm_num
    | succ n => simp

lemma cubicSeries_gf : cubicSeries * (1-X)^4 = X + 4*X^2 + X^3 := by
  have hpoly : (1-(X:PowerSeries ℚ))^4 = 1 - 4*X + 6*X^2 - 4*X^3 + X^4 := by ring
  rw [hpoly]
  have hdist : cubicSeries * (1-4*X+6*X^2-4*X^3+X^4) =
      cubicSeries - (4:ℕ) • (cubicSeries*X^1) + (6:ℕ) • (cubicSeries*X^2) -
        (4:ℕ) • (cubicSeries*X^3) + cubicSeries*X^4 := by simp only [nsmul_eq_mul]; ring
  rw [hdist, show (4:PowerSeries ℚ)*X^2 = (4:ℕ) • (X:PowerSeries ℚ)^2 by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]]
  ext n
  simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', cubicSeries, coeff_mk,
    coeff_X, coeff_X_pow]
  rcases n with _ | _ | _ | _ | n
  all_goals try norm_num

  simp [show n+4 ≠ 1 by omega, show n+4 ≠ 2 by omega, show n+4 ≠ 3 by omega,
    Nat.cast_add, Nat.cast_ofNat]
  ring

lemma epsilonSeries_gf : epsilonSeries * (1-X^3) = X-X^2 := by
  rw [mul_sub, mul_one]
  ext n
  simp only [map_sub, coeff_mul_X_pow', epsilonSeries, coeff_mk, coeff_X, coeff_X_pow]
  rcases n with _ | _ | _ | n
  all_goals try norm_num
  have hn : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases hn with hn | hn | hn <;> simp [Nat.add_mod, hn]

def evenSeries : PowerSeries ℚ := PowerSeries.mk fun n =>
  if n=0 then 0 else if n%2=0 then (n:ℚ)-1 else 0

def multiplesSeries : PowerSeries ℚ := PowerSeries.mk fun n =>
  if n=0 then 0 else if n%3=0 then 1 else 0

lemma evenSeries_gf : evenSeries * (1-X^2)^2 = X^2+X^4 := by
  rw [show evenSeries*(1-X^2)^2 = evenSeries - (2:ℕ) • (evenSeries*X^2) +
      evenSeries*X^4 by simp only [nsmul_eq_mul]; ring]
  ext n
  simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', evenSeries, coeff_mk, coeff_X_pow]
  rcases n with _ | _ | _ | _ | _ | n
  all_goals try norm_num
  have hn : n%2=0 ∨ n%2=1 := by omega
  rcases hn with hn | hn <;> simp [Nat.add_mod, hn] <;> ring

lemma multiplesSeries_gf : multiplesSeries * (1-X^3) = X^3 := by
  rw [mul_sub, mul_one]
  ext n
  simp only [map_sub, coeff_mul_X_pow', multiplesSeries, coeff_mk, coeff_X_pow]
  rcases n with _ | _ | _ | _ | n
  all_goals try norm_num
  have hn : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases hn with hn | hn | hn <;> simp [Nat.add_mod, hn]

def markedSeries : PowerSeries ℚ := PowerSeries.mk fun n =>
  (2*(n:ℚ)^3 + (if n%3=1 then 1 else if n%3=2 then -1 else 0))/3

noncomputable def reflectionSeries : PowerSeries ℚ := linearSeries+evenSeries-multiplesSeries

lemma markedSeries_gf : markedSeries * ((1-X)^4*(1+X+X^2)) =
    X*(X^4+2*X^3+6*X^2+2*X+1) := by
  have hc := cubicSeries_gf
  have he := epsilonSeries_gf
  have hm : 3*markedSeries = 2*cubicSeries+epsilonSeries := by
    rw [show (3:PowerSeries ℚ)*markedSeries = (3:ℕ) • markedSeries by
      simp only [nsmul_eq_mul, Nat.cast_ofNat],
      show (2:PowerSeries ℚ)*cubicSeries = (2:ℕ) • cubicSeries by
        simp only [nsmul_eq_mul, Nat.cast_ofNat]]
    ext n
    simp only [map_nsmul, map_add, markedSeries, cubicSeries, epsilonSeries, coeff_mk]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  apply mul_left_cancel₀ (a := (3:PowerSeries ℚ)) (by
    intro h
    have hh := congrArg (constantCoeff (R:=ℚ)) h
    norm_num [map_ofNat] at hh)
  linear_combination ((1-X)^4*(1+X+X^2))*hm +
    (2*(1+X+X^2))*hc + (1-X)^3*he

lemma reflectionSeries_gf : reflectionSeries * ((1-X)^2*(1+X)^2*(1+X+X^2)) =
    X*(2*X^5+3*X^4+4*X^3+4*X^2+4*X+1) := by
  have hi := linearSeries_gf
  have he := evenSeries_gf
  have hm := multiplesSeries_gf
  unfold reflectionSeries
  linear_combination ((1+X)^2*(1+X+X^2))*hi + (1+X+X^2)*he -
    ((1-X)*(1+X)^2)*hm

lemma target_gf_of_explicit_fixed_counts (S : PowerSeries ℚ)
    (h : 6*S = markedSeries+3*reflectionSeries+2*linearSeries) :
    S*((1-X)^4*(1+X)^2*(1+X+X^2)) =
      (X^7+X^5+X^4+2*X^3+2*X+1)*X := by
  have hm := markedSeries_gf
  have hr := reflectionSeries_gf
  have hi := linearSeries_gf
  apply mul_left_cancel₀ (a := (6:PowerSeries ℚ)) (by
    intro h
    have hh := congrArg (constantCoeff (R:=ℚ)) h
    norm_num [map_ofNat] at hh)
  linear_combination ((1-X)^4*(1+X)^2*(1+X+X^2))*h +
    (1+X)^2*hm + (3*(1-X)^2)*hr +
    (2*(1-X)^2*(1+X)^2*(1+X+X^2))*hi

def markedCount (n : ℕ) : ℕ := (2*n^3+1)/3

def reflectionCount (n : ℕ) : ℕ :=
  if n=0 then 0 else n-(if n%3=0 then 1 else 0)+(if n%2=0 then n-1 else 0)

lemma coeff_markedSeries (n : ℕ) : coeff n markedSeries = (markedCount n : ℚ) := by
  have hr : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  have hd : (((2*n^3+1)%3:ℕ):ℚ) + 3*((markedCount n):ℚ) = 2*(n:ℚ)^3+1 := by
    unfold markedCount
    exact_mod_cast (Nat.mod_add_div (2*n^3+1) 3)
  simp only [markedSeries, coeff_mk]
  rcases hr with hr | hr | hr
  all_goals
    have hm : (2*n^3+1)%3 = (2*(n%3)^3+1)%3 := by
      simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    rw [hm] at hd
    norm_num [hr] at hd ⊢
    linarith

lemma coeff_reflectionSeries (n : ℕ) : coeff n reflectionSeries = (reflectionCount n : ℚ) := by
  simp only [reflectionSeries, map_add, map_sub, linearSeries, evenSeries, multiplesSeries, coeff_mk]
  by_cases hn : n=0
  · simp [hn, reflectionCount]
  · have hle : 1≤n := by omega
    by_cases h2 : n%2=0 <;> by_cases h3 : n%3=0 <;>
      simp [reflectionCount, hn, h2, h3, Nat.cast_sub hle] <;> ring

lemma coeff_nat_mul (c n : ℕ) (S : PowerSeries ℚ) :
    coeff n ((c:PowerSeries ℚ)*S) = (c:ℚ)*coeff n S := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

lemma main_of_integer_counts
    (hc : ∀ n : ℕ, 0<n → 6*Nat.card (Classes (boundary n)) =
      markedCount n + 3*reflectionCount n + 2*n) :
    (∀ n : ℕ, 0<n → Finite (Classes (boundary n))) ∧
      series*((1-X)^4*(1+X)^2*(1+X+X^2)) =
        (X^7+X^5+X^4+2*X^3+2*X+1)*X := by
  constructor
  · intro n hn
    have h := hc n hn
    have hp : 0 < Nat.card (Classes (boundary n)) := by omega
    exact (Nat.card_pos_iff.mp hp).2
  · apply target_gf_of_explicit_fixed_counts
    ext n
    simp only [map_add]
    simp only [← map_ofNat C, coeff_C_mul]
    rw [coeff_markedSeries, coeff_reflectionSeries]
    simp only [series, linearSeries, coeff_mk, Nat.cast_ofNat]
    by_cases hn : n=0
    · simp [hn, markedCount, reflectionCount]
    · simp only [if_neg hn]
      exact_mod_cast hc n (Nat.pos_of_ne_zero hn)

lemma explicit_fixed_counts_of_target_gf (S : PowerSeries ℚ)
    (h : S*((1-X)^4*(1+X)^2*(1+X+X^2)) =
      (X^7+X^5+X^4+2*X^3+2*X+1)*X) :
    6*S = markedSeries+3*reflectionSeries+2*linearSeries := by
  have hn : ((1-X)^4*(1+X)^2*(1+X+X^2) : PowerSeries ℚ) ≠ 0 := by
    intro he
    have he' := congrArg (constantCoeff (R:=ℚ)) he
    norm_num at he'
  apply mul_right_cancel₀ hn
  have hm := markedSeries_gf
  have hr := reflectionSeries_gf
  have hi := linearSeries_gf
  linear_combination 6*h - (1+X)^2*hm - (3*(1-X)^2)*hr -
    (2*(1-X)^2*(1+X)^2*(1+X+X^2))*hi

lemma integer_counts_of_target_gf
    (h : series*((1-X)^4*(1+X)^2*(1+X+X^2)) =
      (X^7+X^5+X^4+2*X^3+2*X+1)*X) :
    ∀ n : ℕ, 0<n → 6*Nat.card (Classes (boundary n)) =
      markedCount n + 3*reflectionCount n + 2*n := by
  intro n hn
  have hc := congrArg (coeff n (R:=ℚ)) (explicit_fixed_counts_of_target_gf series h)
  simp only [map_add, ← map_ofNat C, coeff_C_mul] at hc
  rw [coeff_markedSeries, coeff_reflectionSeries] at hc
  simp only [series, linearSeries, coeff_mk, if_neg (Nat.ne_of_gt hn)] at hc
  exact_mod_cast hc

lemma main_iff_integer_counts :
    ((∀ n : ℕ, 0<n → Finite (Classes (boundary n))) ∧
      series*((1-X)^4*(1+X)^2*(1+X+X^2)) =
        (X^7+X^5+X^4+2*X^3+2*X+1)*X) ↔
    (∀ n : ℕ, 0<n → 6*Nat.card (Classes (boundary n)) =
      markedCount n + 3*reflectionCount n + 2*n) :=
  ⟨fun h => integer_counts_of_target_gf h.2, main_of_integer_counts⟩

end OMA.S_oeis_a197988
end

/-! QuasiPolynomial -/
section

namespace OMA.S_oeis_a197988

def residueCount (r k : ℕ) : ℕ := match r with
  | 0 => if k=0 then 0 else 24*k^3+8*k-1
  | 1 => 24*k^3+12*k^2+7*k+1
  | 2 => 24*k^3+24*k^2+16*k+3
  | 3 => 24*k^3+36*k^2+23*k+5
  | 4 => 24*k^3+48*k^2+40*k+12
  | _ => 24*k^3+60*k^2+55*k+18

lemma residue_count_identity (r k : ℕ) (hr : r<6) :
    6*residueCount r k = markedCount (6*k+r)+3*reflectionCount (6*k+r)+2*(6*k+r) := by
  interval_cases r
  all_goals by_cases hk : k=0
  all_goals try (subst k; norm_num [residueCount,markedCount,reflectionCount]; done)
  all_goals
    have hn : 6*k>0 := by omega
    simp [residueCount,markedCount,reflectionCount,hk,show 6*k≠0 by omega,
      Nat.add_mod,Nat.mul_mod,show (6*k)%2=0 by omega,show (6*k)%3=0 by omega]
    ring_nf
    omega

lemma integer_counts_iff_residue_counts :
    (∀ n : ℕ, 0<n → 6*Nat.card (Classes (boundary n)) =
      markedCount n+3*reflectionCount n+2*n) ↔
    (∀ r k : ℕ, r<6 → 0<6*k+r →
      Nat.card (Classes (boundary (6*k+r))) = residueCount r k) := by
  constructor
  · intro h r k hr hn
    have hh := h (6*k+r) hn
    have he := residue_count_identity r k hr
    omega
  · intro h n hn
    have he : n=6*(n/6)+n%6 := by omega
    have hh := h (n%6) (n/6) (by omega) (by omega)
    have hid := residue_count_identity (n%6) (n/6) (by omega)
    rw [← he] at hh hid
    omega

end OMA.S_oeis_a197988
end

/-! WalkInvariant -/
section

namespace OMA.S_oeis_a197988

def walks (M : MapData) : ℕ → Fin M.size → Fin M.size → ℕ
  | 0, d, e => if d=e then 1 else 0
  | n+1, d, e => walks M n (M.turn (M.flip d)) e +
      walks M n (M.turn.symm (M.flip d)) e

def walkTrace (n : ℕ) (M : MapData) : ℕ := ∑ d, walks M n d d

lemma equiv_commutes_inverse {α β : Type*} (h : α ≃ β) (r : Equiv.Perm α)
    (s : Equiv.Perm β) (hc : ∀ d, h (r d) = s (h d)) :
    ∀ d, h (r.symm d) = s.symm (h d) := by
  intro d
  apply s.injective
  simpa using (hc (r.symm d)).symm

lemma walks_transport (M N : MapData) (h : Fin M.size ≃ Fin N.size)
    (hf : ∀ d, h (M.flip d) = N.flip (h d))
    (ht : (∀ d, h (M.turn d) = N.turn (h d)) ∨
      (∀ d, h (M.turn d) = N.turn.symm (h d))) :
    ∀ n d e, walks M n d e = walks N n (h d) (h e) := by
  intro n
  induction n with
  | zero => intro d e; simp [walks]
  | succ n ih =>
    intro d e
    simp only [walks, ih]
    rcases ht with ht | ht
    · have hi := equiv_commutes_inverse h M.turn N.turn ht
      rw [ht, hi, hf]
    · have hi := equiv_commutes_inverse h M.turn N.turn.symm ht
      rw [ht, hi, hf]
      exact Nat.add_comm _ _

lemma isomorphic_walkTrace (n : ℕ) {M N : MapData} (hMN : Isomorphic M N) :
    walkTrace n M = walkTrace n N := by
  obtain ⟨h,hf,ht⟩ := hMN
  have hc : (∀ d, h (M.turn d) = N.turn (h d)) ∨
      (∀ d, h (M.turn d) = N.turn.symm (h d)) := by
    rcases ht with ⟨ht,_⟩ | ⟨ht,_⟩
    · exact Or.inl ht
    · exact Or.inr ht
  exact Fintype.sum_equiv h _ _ (fun d => walks_transport M N h hf hc n d d)

def classTrace (word : List ℕ) (n : ℕ) : Classes word → ℕ :=
  Quot.lift (fun P => walkTrace n P.val) (fun _ _ h => isomorphic_walkTrace n h)

lemma classTrace_mk (word : List ℕ) (n : ℕ) (M : MapData) (h : IsPatch word M) :
    classTrace word n (Quot.mk _ ⟨M,h⟩) = walkTrace n M := rfl

end OMA.S_oeis_a197988
end

/-! OrbitCertificate -/
section

namespace OMA.S_oeis_a197988

lemma sameCycle_iff_label {k : ℕ} (f : Equiv.Perm (Fin k))
    (label : Fin k → ℕ) (representative : ℕ → Fin k) (steps : Fin k → ℕ)
    (hl : ∀ d, label (f d)=label d)
    (hp : ∀ d, (f^steps d) d=representative (label d)) (d e : Fin k) :
    f.SameCycle d e ↔ label d=label e := by
  have hs (a : Fin k) : f.SameCycle a (representative (label a)) := by
    refine ⟨(steps a:ℤ),?_⟩
    simpa using hp a
  constructor
  · intro h
    obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => rfl
    | succ n ih => simpa [pow_succ',Equiv.Perm.mul_apply,hl] using ih
  · intro h
    have hd := hs d
    rw [h] at hd
    exact hd.trans (hs e).symm

end OMA.S_oeis_a197988
end

/-! RootRigidity -/
section

namespace OMA.S_oeis_a197988

lemma connected_maps_equal {M N : MapData}
    (hc : ∀ d e, Relation.ReflTransGen (adjacent M) d e)
    (f g : Fin M.size → Fin N.size)
    (hft : ∀ d, f (M.turn d)=N.turn (f d))
    (hgt : ∀ d, g (M.turn d)=N.turn (g d))
    (hff : ∀ d, f (M.flip d)=N.flip (f d))
    (hgf : ∀ d, g (M.flip d)=N.flip (g d))
    (d : Fin M.size) (hd : f d=g d) : f=g := by
  funext e
  have hp := hc d e
  induction hp with
  | refl => exact hd
  | @tail a b _ hab ih =>
    rcases hab with hab | hab
    · obtain ⟨k,rfl⟩ := hab.exists_nat_pow_eq
      rw [map_perm_pow _ _ _ hft,map_perm_pow _ _ _ hgt,ih]
    · rw [← hab,hff,hgf,ih]

structure DirectIsomorphism (M N : MapData) where
  equiv : Fin M.size ≃ Fin N.size
  flip_eq : ∀ d, equiv (M.flip d)=N.flip (equiv d)
  turn_eq : ∀ d, equiv (M.turn d)=N.turn (equiv d)

lemma directIsomorphism_ext {word : List ℕ} {M N : MapData} (hM : IsPatch word M)
    (f g : DirectIsomorphism M N) (d : Fin M.size) (hd : f.equiv d=g.equiv d) : f=g := by
  have he : (f.equiv : Fin M.size → Fin N.size)=g.equiv :=
    connected_maps_equal hM.2.2.2.1 _ _ f.turn_eq g.turn_eq f.flip_eq g.flip_eq d hd
  cases f
  cases g
  have hh := Equiv.ext (congrFun he)
  cases hh
  rfl

lemma finite_directIsomorphisms {word : List ℕ} {M N : MapData} (hM : IsPatch word M) :
    Finite (DirectIsomorphism M N) := by
  apply Finite.of_injective (fun f : DirectIsomorphism M N => f.equiv M.root)
  intro f g h
  exact directIsomorphism_ext hM f g M.root h

lemma directIsomorphism_count_le {word : List ℕ} {M N : MapData} (hM : IsPatch word M) :
    Nat.card (DirectIsomorphism M N) ≤ N.size := by
  simpa using Nat.card_le_card_of_injective (fun f : DirectIsomorphism M N => f.equiv M.root)
    (fun _ _ h => directIsomorphism_ext hM _ _ M.root h)

lemma directIsomorphism_preserves_face {M N : MapData} (f : DirectIsomorphism M N)
    (d : Fin M.size) : f.equiv (face M d)=face N (f.equiv d) := by
  simp only [face,Equiv.Perm.mul_apply,f.turn_eq,f.flip_eq]

lemma directIsomorphism_preserves_degree {M N : MapData} (f : DirectIsomorphism M N)
    (d : Fin M.size) : degree M d=degree N (f.equiv d) := by
  have hback (e) : f.equiv.symm (N.turn e)=M.turn (f.equiv.symm e) := by
    apply f.equiv.injective
    rw [f.equiv.apply_symm_apply,f.turn_eq,f.equiv.apply_symm_apply]
  have hsc (a b) : M.turn.SameCycle a b ↔ N.turn.SameCycle (f.equiv a) (f.equiv b) := by
    constructor
    · exact map_perm_sameCycle _ _ _ f.turn_eq
    · intro h
      simpa using map_perm_sameCycle _ _ _ hback h
  unfold degree
  apply Finset.card_nbij f.equiv
  · intro e he
    exact (mem_orbit _ _ _).2 ((hsc _ _).1 ((mem_orbit _ _ _).1 he))
  · intro _ _ _ _ h
    exact f.equiv.injective h
  · intro e he
    refine ⟨f.equiv.symm e,?_,f.equiv.apply_symm_apply e⟩
    apply (mem_orbit _ _ _).2
    apply (hsc _ _).2
    simpa using (mem_orbit _ _ _).1 he

end OMA.S_oeis_a197988
end

/-! BreakEdges -/
section

namespace OMA.S_oeis_a197988

def breaks (M : MapData) : Finset (Fin M.size) :=
  (outside M).filter (fun d => degree M d=2 ∧ degree M (face M d)=2)

def pairTwos (w : List ℕ) : ℕ := (w.zip (w.rotate 1)).count (2,2)

lemma boundaryWord_next {M : MapData} {d : Fin M.size} (hd : d ∈ outside M) :
    boundaryWord M (face M d) = (boundaryWord M d).rotate 1 := by
  apply List.ext_getElem
  · simp [boundaryWord]
  · intro i hi hj
    rw [List.getElem_rotate]
    simp only [boundaryWord,List.getElem_map,List.getElem_range,List.length_map,List.length_range]
    apply congrArg (degree M)
    rw [← Equiv.Perm.mul_apply, ← pow_succ]
    apply (BoundaryAudit.isCycleOn_orbit (face M) M.root).pow_apply_eq_pow_apply hd |>.2
    change (i+1) % (outside M).card = ((i+1) % (outside M).card) % (outside M).card
    simp

lemma pairTwos_boundaryWord {M : MapData} {d : Fin M.size} (hd : d ∈ outside M) :
    pairTwos (boundaryWord M d) = (breaks M).card := by
  classical
  rw [pairTwos, ← boundaryWord_next hd]
  simp only [boundaryWord,List.zip_map']
  let f : ℕ → Fin M.size := fun j => (face M^j) d
  have hp (j : ℕ) : (face M^j) (face M d)=face M (f j) := by
    simp only [f, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']
  simp_rw [hp]
  have hcount : ((List.range (outside M).card).map
      (fun j => (degree M (f j),degree M (face M (f j))))).count (2,2) =
      ((Finset.range (outside M).card).filter
        (fun j => degree M (f j)=2 ∧ degree M (face M (f j))=2)).card := by
    rw [List.count,List.countP_map]
    have hnodup : (List.range (outside M).card).Nodup := List.nodup_range
    have hn := hnodup.card_eq_countP
      (P:=fun j => degree M (f j)=2 ∧ degree M (face M (f j))=2)
    simpa [List.toFinset_range,Function.comp_def,beq_eq_decide] using hn.symm
  rw [hcount]
  have hc := BoundaryAudit.isCycleOn_orbit (face M) M.root
  apply Finset.card_nbij f
  · intro j hj
    refine Finset.mem_filter.mpr ⟨?_,(Finset.mem_filter.mp hj).2⟩
    exact (mem_orbit _ _ _).2 (((mem_orbit _ _ _).1 hd).pow_right)
  · intro i hi j hj hij
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hh := (hc.pow_apply_eq_pow_apply hd).mp hij
    change i ≡ j [MOD (outside M).card] at hh
    simpa [Nat.ModEq,Nat.mod_eq_of_lt hi',Nat.mod_eq_of_lt hj'] using hh
  · intro e he
    obtain ⟨he,he2⟩ := Finset.mem_filter.mp he
    obtain ⟨j,hj,hje⟩ := hc.exists_pow_eq hd he
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,by simpa [f,hje]⟩,hje⟩

def pathTwos (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | b::bs => (if a=2 ∧ b=2 then 1 else 0) + pathTwos b bs

lemma zip_count_path (a b : ℕ) (w : List ℕ) :
    ((a::w).zip (w++[b])).count (2,2)=pathTwos a (w++[b]) := by
  induction w generalizing a with
  | nil =>
    by_cases ha : a=2 <;> by_cases hb : b=2 <;> simp [pathTwos,ha,hb,eq_comm,List.count_cons,List.count_singleton]
  | cons c cs ih =>
    simp only [List.cons_append,List.zip_cons_cons,List.count_cons,Prod.mk.injEq,pathTwos,ih]
    by_cases ha : a=2 <;> by_cases hc : c=2 <;> simp_all [List.count_cons,beq_iff_eq,Nat.add_comm]

lemma pairTwos_cons (a : ℕ) (w : List ℕ) :
    pairTwos (a::w)=pathTwos a (w++[a]) := by
  simpa [pairTwos] using zip_count_path a a w

lemma pathTwos_23 (a n : ℕ) (w : List ℕ) :
    pathTwos a ((List.replicate n [2,3]).flatten++w) =
    if n=0 then pathTwos a w else (if a=2 then 1 else 0)+pathTwos 3 w := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ,List.flatten_cons,List.append_assoc,List.cons_append,List.nil_append,
      pathTwos,Nat.succ_ne_zero,if_false]
    rw [ih]
    by_cases hn : n=0 <;> simp [hn]

lemma pathTwos_32 (a n : ℕ) (w : List ℕ) :
    pathTwos a ((List.replicate n [3,2]).flatten++w) =
    if n=0 then pathTwos a w else pathTwos 2 w := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ,List.flatten_cons,List.append_assoc,List.cons_append,List.nil_append,
      pathTwos,Nat.succ_ne_zero,if_false]
    rw [ih]
    by_cases hn : n=0 <;> simp [hn]

lemma pairTwos_boundary (n : ℕ) (hn : 0<n) : pairTwos (boundary n)=3 := by
  have hne : n≠0 := by omega
  simp only [boundary,side,List.cons_append,pairTwos_cons,List.append_assoc]
  rw [pathTwos_23]
  simp only [hne,if_false,ite_true,pathTwos,not_false_eq_true,and_false,if_false,zero_add]
  rw [pathTwos_23]
  simp only [hne,if_false,ite_true,pathTwos,not_false_eq_true,and_false,if_false,zero_add]
  rw [pathTwos_23]
  simp [hne,pathTwos]

lemma pairTwos_boundary_reverse (n : ℕ) (hn : 0<n) : pairTwos ((boundary n).reverse)=3 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp only [boundary,side,List.reverse_append,List.reverse_cons,List.reverse_flatten,
    List.reverse_replicate,List.map_replicate,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.singleton_append]
  simp only [List.replicate_succ,List.flatten_cons,List.cons_append,List.nil_append,pairTwos_cons,List.append_assoc]
  simp [pathTwos,pathTwos_32]

lemma card_breaks {n : ℕ} {M : MapData} (hn : 0<n) (hM : IsPatch (boundary n) M) :
    (breaks M).card=3 := by
  obtain ⟨d,hd,hw⟩ := hM.2.2.2.2.2.2.2.2.2.2.2.2
  have hh := pairTwos_boundaryWord hd
  rcases hw with hw | hw
  · rw [hw,pairTwos_boundary n hn] at hh
    exact hh.symm
  · rw [hw,pairTwos_boundary_reverse n hn] at hh
    exact hh.symm

end OMA.S_oeis_a197988
end

/-! RimSymmetry -/
section

namespace OMA.S_oeis_a197988

structure RimDirectIsomorphism (M N : MapData) extends DirectIsomorphism M N where
  root_cycle : (face N).SameCycle (equiv M.root) N.root

namespace RimDirectIsomorphism

variable {M N : MapData} (f : RimDirectIsomorphism M N)

lemma maps_outside {d : Fin M.size} (hd : d ∈ outside M) : f.equiv d ∈ outside N := by
  apply (mem_orbit _ _ _).2
  exact f.root_cycle.symm.trans (map_perm_sameCycle (face M) (face N) f.equiv
    (directIsomorphism_preserves_face f.toDirectIsomorphism) ((mem_orbit _ _ _).1 hd))

lemma maps_breaks {d : Fin M.size} (hd : d ∈ breaks M) : f.equiv d ∈ breaks N := by
  obtain ⟨ho,h2,hnext⟩ := Finset.mem_filter.mp hd
  apply Finset.mem_filter.mpr
  refine ⟨f.maps_outside ho,?_,?_⟩
  · exact (directIsomorphism_preserves_degree f.toDirectIsomorphism d).symm.trans h2
  · rw [← directIsomorphism_preserves_face f.toDirectIsomorphism d]
    exact (directIsomorphism_preserves_degree f.toDirectIsomorphism (face M d)).symm.trans hnext

lemma ext {word : List ℕ} (hM : IsPatch word M)
    (g : RimDirectIsomorphism M N) (d : Fin M.size) (hd : f.equiv d=g.equiv d) : f=g := by
  have hh := directIsomorphism_ext hM f.toDirectIsomorphism g.toDirectIsomorphism d hd
  cases f
  cases g
  cases hh
  rfl

def symm : RimDirectIsomorphism N M where
  equiv := f.equiv.symm
  flip_eq d := by
    apply f.equiv.injective
    rw [f.equiv.apply_symm_apply,f.flip_eq,f.equiv.apply_symm_apply]
  turn_eq d := by
    apply f.equiv.injective
    rw [f.equiv.apply_symm_apply,f.turn_eq,f.equiv.apply_symm_apply]
  root_cycle := by
    have hface (d) : f.equiv.symm (face N d)=face M (f.equiv.symm d) := by
      apply f.equiv.injective
      rw [f.equiv.apply_symm_apply,directIsomorphism_preserves_face f.toDirectIsomorphism,
        f.equiv.apply_symm_apply]
    have hh := map_perm_sameCycle (face N) (face M) f.equiv.symm hface f.root_cycle
    simpa using hh.symm

lemma mem_outside_iff (d : Fin M.size) : f.equiv d ∈ outside N ↔ d ∈ outside M := by
  constructor
  · intro hd
    simpa [symm] using f.symm.maps_outside hd
  · exact f.maps_outside

lemma image_orbit (d : Fin M.size) : (orbit (face M) d).image f.equiv=orbit (face N) (f.equiv d) := by
  ext e
  simp only [Finset.mem_image,mem_orbit]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact map_perm_sameCycle _ _ _ (directIsomorphism_preserves_face f.toDirectIsomorphism) ha
  · intro he
    refine ⟨f.equiv.symm e,?_,f.equiv.apply_symm_apply e⟩
    have hh := map_perm_sameCycle _ _ _
      (directIsomorphism_preserves_face f.symm.toDirectIsomorphism) he
    simpa [symm] using hh

lemma maps_inside {F : Finset (Fin M.size)} (hF : F ∈ inside M) : F.image f.equiv ∈ inside N := by
  obtain ⟨hne,hF⟩ := Finset.mem_erase.mp hF
  obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hF
  rw [f.image_orbit]
  apply Finset.mem_erase.mpr
  refine ⟨?_,orbit_mem_orbits _ _⟩
  intro he
  have hd : f.equiv d ∈ outside N := he ▸ mem_own_orbit (face N) (f.equiv d)
  have hdm := (f.mem_outside_iff d).1 hd
  exact hne (orbit_eq_of_mem (face M) M.root d hdm)

end RimDirectIsomorphism

lemma rim_direct_count_le_three {n : ℕ} {M N : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (hN : IsPatch (boundary n) N) :
    Nat.card (RimDirectIsomorphism M N) ≤ 3 := by
  have hcM := card_breaks hn hM
  have hcN := card_breaks hn hN
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0<(breaks M).card by omega)
  let f : RimDirectIsomorphism M N → {e // e ∈ breaks N} :=
    fun g => ⟨g.equiv d,g.maps_breaks hd⟩
  have hi : Function.Injective f := by
    intro g h he
    exact g.ext hM h d (congrArg Subtype.val he)
  have hh := Nat.card_le_card_of_injective f hi
  simpa [Nat.card_eq_fintype_card,hcN] using hh

lemma fixedPointFree_perm_three (p : Equiv.Perm (Fin 3))
    (h : ∀ a, p a≠a) : p^3=1 := by
  have hc : ∀ q : Equiv.Perm (Fin 3), (∀ a, q a≠a) → q^3=1 := by decide
  exact hc p h

lemma fixedPointFree_perm_card_three {A : Type*} [Fintype A]
    (hc : Fintype.card A=3) (p : Equiv.Perm A) (h : ∀ a, p a≠a) : p^3=1 := by
  let e : A ≃ Fin 3 := (Fintype.equivFin A).trans (finCongr hc)
  let q : Equiv.Perm (Fin 3) := e.symm.trans (p.trans e)
  have hq : ∀ a, q a≠a := by
    intro a ha
    have hh := congrArg e.symm ha
    apply h (e.symm a)
    simpa [q] using hh
  have h3 := fixedPointFree_perm_three q hq
  apply Equiv.ext
  intro a
  have hh := congrArg (fun r : Equiv.Perm (Fin 3) => r (e a)) h3
  apply e.injective
  simpa [q,pow_succ,Equiv.Perm.mul_apply] using hh

lemma rim_direct_cube {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (f : RimDirectIsomorphism M M) : f.equiv^3=1 := by
  classical
  by_cases hf : f.equiv=1
  · simp [hf]
  have hfree : ∀ d, f.equiv d≠d := by
    intro d hd
    apply hf
    apply Equiv.ext
    exact congrFun (connected_maps_equal hM.2.2.2.1 f.equiv id f.turn_eq
      (fun _ => rfl) f.flip_eq (fun _ => rfl) d hd)
  let A := {d // d ∈ breaks M}
  let g : A → A := fun d => ⟨f.equiv d.val,f.maps_breaks d.property⟩
  have hg : Function.Bijective g := by
    apply Function.Injective.bijective_of_finite
    intro a b h
    apply Subtype.ext
    exact f.equiv.injective (congrArg Subtype.val h)
  let p : Equiv.Perm A := Equiv.ofBijective g hg
  have hp : ∀ a, p a≠a := by
    intro a ha
    exact hfree a.val (congrArg Subtype.val ha)
  have hcard : Fintype.card A=3 := by simpa [A] using card_breaks hn hM
  have hp3 := fixedPointFree_perm_card_three hcard p hp
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0<(breaks M).card by rw [card_breaks hn hM]; decide)
  have hfixed : (f.equiv^3) d=d := by
    have hh := congrArg (fun r : Equiv.Perm A => (r ⟨d,hd⟩).val) hp3
    simpa [p,g,pow_succ,Equiv.Perm.mul_apply] using hh
  have hturn (d) : (f.equiv^3) (M.turn d)=M.turn ((f.equiv^3) d) := by
    simp [pow_succ,Equiv.Perm.mul_apply,f.turn_eq]
  have hflip (d) : (f.equiv^3) (M.flip d)=M.flip ((f.equiv^3) d) := by
    simp [pow_succ,Equiv.Perm.mul_apply,f.flip_eq]
  apply Equiv.ext
  exact congrFun (connected_maps_equal hM.2.2.2.1 (fun x => (f.equiv^3) x) id hturn
    (fun _ => rfl) hflip (fun _ => rfl) d hfixed)

lemma rim_direct_no_fixed_dart {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    (f : RimDirectIsomorphism M M) (hf : f.equiv≠1) (d : Fin M.size) : f.equiv d≠d := by
  intro hd
  apply hf
  apply Equiv.ext
  exact congrFun (connected_maps_equal hM.2.2.2.1 f.equiv id f.turn_eq
    (fun _ => rfl) f.flip_eq (fun _ => rfl) d hd)

lemma rim_direct_moves_pentagon {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (f : RimDirectIsomorphism M M) (hf : f.equiv≠1)
    (F : Finset (Fin M.size)) (hF : F.card=5) : F.image f.equiv≠F := by
  classical
  intro hfixed
  let A := {d // d ∈ F}
  let g : A → A := fun d => ⟨f.equiv d.val, Eq.mp (congrArg (fun S : Finset (Fin M.size) => f.equiv d.val ∈ S) hfixed) (Finset.mem_image.mpr ⟨d.val,d.property,rfl⟩)⟩
  have hg : Function.Bijective g := by
    apply Function.Injective.bijective_of_finite
    intro a b h
    apply Subtype.ext
    exact f.equiv.injective (congrArg Subtype.val h)
  let p : Equiv.Perm A := Equiv.ofBijective g hg
  have hc : Fintype.card A=5 := by simpa [A] using hF
  have hp3 : p^3=1 := by
    apply Equiv.ext
    intro a
    apply Subtype.ext
    have hh := congrArg (fun e : Equiv.Perm (Fin M.size) => e a.val) (rim_direct_cube hn hM f)
    simpa [p,g,pow_succ,Equiv.Perm.mul_apply] using hh
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨a,ha⟩ := Equiv.Perm.exists_fixed_point_of_prime (p:=3) (n:=1)
    (show ¬3∣Fintype.card A by rw [hc]; decide) (by simpa using hp3)
  exact rim_direct_no_fixed_dart hM f hf a.val (congrArg Subtype.val ha)

end OMA.S_oeis_a197988
end

/-! RimRotation -/
section

namespace OMA.S_oeis_a197988

lemma fixedPointFree_perm_card_three_orbit {A : Type*} [Fintype A]
    (hc : Fintype.card A=3) (p : Equiv.Perm A) (h : ∀ a, p a≠a) (a b : A) :
    ∃ j : ℕ, j<3 ∧ (p^j) a=b := by
  let e : A ≃ Fin 3 := (Fintype.equivFin A).trans (finCongr hc)
  let q : Equiv.Perm (Fin 3) := e.symm.trans (p.trans e)
  have hq : ∀ a, q a≠a := by
    intro a ha
    have hh := congrArg e.symm ha
    apply h (e.symm a)
    simpa [q] using hh
  have cert : ∀ q : Equiv.Perm (Fin 3), (∀ a, q a≠a) →
      ∀ a b, ∃ j : Fin 3, (q^j.val) a=b := by decide
  obtain ⟨j,hj⟩ := cert q hq (e a) (e b)
  refine ⟨j.val,j.isLt,?_⟩
  apply e.injective
  rw [map_perm_pow p q e (fun d => by simp [q])]
  exact hj

def meetsRim (M : MapData) (F : Finset (Fin M.size)) : Prop :=
  ∃ d ∈ outside M, M.flip d ∈ F

lemma maps_meetsRim {M N : MapData} (f : RimDirectIsomorphism M N)
    {F : Finset (Fin M.size)} (hF : meetsRim M F) : meetsRim N (F.image f.equiv) := by
  obtain ⟨d,hd,hdf⟩ := hF
  refine ⟨f.equiv d,f.maps_outside hd,?_⟩
  rw [← f.flip_eq]
  exact Finset.mem_image.mpr ⟨M.flip d,hdf,rfl⟩

lemma rotation_pentagons_on_rim {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (f : RimDirectIsomorphism M M) (hf : f.equiv≠1) :
    ∀ F ∈ inside M, F.card=5 → meetsRim M F := by
  classical
  let S := (inside M).filter (fun F => F.card=5)
  let A := {F // F ∈ S}
  let g : A → A := fun F => ⟨F.val.image f.equiv,Finset.mem_filter.mpr
    ⟨f.maps_inside (Finset.mem_filter.mp F.property).1,
      (Finset.card_image_of_injective F.val f.equiv.injective).trans (Finset.mem_filter.mp F.property).2⟩⟩
  have hg : Function.Bijective g := by
    apply Function.Injective.bijective_of_finite
    intro F G h
    apply Subtype.ext
    exact Finset.image_injective f.equiv.injective (congrArg Subtype.val h)
  let p : Equiv.Perm A := Equiv.ofBijective g hg
  have hp : ∀ F, p F≠F := by
    intro F h
    exact rim_direct_moves_pentagon hn hM f hf F.val (Finset.mem_filter.mp F.property).2
      (congrArg Subtype.val h)
  have hc : Fintype.card A=3 := by
    change Fintype.card S=3
    rw [Fintype.card_coe]
    exact hM.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨d,hd,F,hF,h5,hdf⟩ := hM.2.2.2.2.2.2.2.2.2.2.2.1
  let a : A := ⟨F,Finset.mem_filter.mpr ⟨hF,h5⟩⟩
  have hbase : meetsRim M a.val := ⟨d,hd,hdf⟩
  have hstep (j : ℕ) : meetsRim M ((p^j) a).val := by
    induction j with
    | zero => exact hbase
    | succ j ih =>
      simpa [p,g,pow_succ',Equiv.Perm.mul_apply] using maps_meetsRim f ih
  intro G hG hG5
  let b : A := ⟨G,Finset.mem_filter.mpr ⟨hG,hG5⟩⟩
  obtain ⟨j,_,hj⟩ := fixedPointFree_perm_card_three_orbit hc p hp a b
  simpa [hj,b] using hstep j

lemma commuting_power_at {A : Type*} (p q : Equiv.Perm A)
    (hcomm : ∀ a, q (p a)=p (q a)) (d : A) (k : ℕ) (hk : q d=(p^k) d)
    (j : ℕ) : (q^j) d=(p^(j*k)) d := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih,map_perm_pow p p q hcomm,hk,
      ← Equiv.Perm.mul_apply,← pow_add]
    congr 2
    ring

lemma rim_direct_boundary_shift {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (f : RimDirectIsomorphism M M)
    {d : Fin M.size} (hd : d ∈ outside M) :
    f.equiv d=d ∨ f.equiv d=(face M^(2*n+1)) d ∨ f.equiv d=(face M^(2*(2*n+1))) d := by
  have hc := BoundaryAudit.isCycleOn_orbit (face M) M.root
  obtain ⟨k,hk,he⟩ := hc.exists_pow_eq hd (f.maps_outside hd)
  have hpow := commuting_power_at (face M) f.equiv
    (directIsomorphism_preserves_face f.toDirectIsomorphism) d k he.symm 3
  rw [rim_direct_cube hn hM f,Equiv.Perm.one_apply] at hpow
  have hdiv := (hc.pow_apply_eq hd).1 hpow.symm
  change (outside M).card ∣ 3*k at hdiv
  change k < (outside M).card at hk
  rw [outside_card hM] at hdiv hk
  have hdiv' : (2*n+1) ∣ k := by
    apply Nat.dvd_of_mul_dvd_mul_left (show 0<3 by omega)
    convert hdiv using 1 <;> ring
  have hkmod : k%(2*n+1)=0 := Nat.mod_eq_zero_of_dvd hdiv'
  have hkcases : k=0 ∨ k=2*n+1 ∨ k=2*(2*n+1) := by
    obtain ⟨q,hq⟩ := hdiv'
    have hq3 : q<3 := (Nat.mul_lt_mul_left (show 0<2*n+1 by omega)).mp (by nlinarith [hk])
    have hqcases : q=0 ∨ q=1 ∨ q=2 := by omega
    rcases hqcases with rfl | rfl | rfl
    · exact Or.inl (by simpa using hq)
    · exact Or.inr (Or.inl (by simpa using hq))
    · exact Or.inr (Or.inr (by nlinarith [hq]))
  rcases hkcases with rfl | rfl | rfl
  · exact Or.inl (by simpa using he.symm)
  · exact Or.inr (Or.inl he.symm)
  · exact Or.inr (Or.inr he.symm)

lemma nontrivial_rim_direct_boundary_shift {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (f : RimDirectIsomorphism M M) (hf : f.equiv≠1)
    {d : Fin M.size} (hd : d ∈ outside M) :
    f.equiv d=(face M^(2*n+1)) d ∨ f.equiv d=(face M^(2*(2*n+1))) d := by
  exact (rim_direct_boundary_shift hn hM f hd).resolve_left (rim_direct_no_fixed_dart hM f hf d)

end OMA.S_oeis_a197988
end

/-! PentagonInvariant -/
section

namespace OMA.S_oeis_a197988

lemma orbit_card_transport {a b : ℕ} (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b))
    (f : Fin a ≃ Fin b) (hf : ∀ d, f (p d)=q (f d)) (d : Fin a) :
    (orbit p d).card=(orbit q (f d)).card := by
  have hback (e) : f.symm (q e)=p (f.symm e) := by
    apply f.injective
    rw [f.apply_symm_apply,hf,f.apply_symm_apply]
  have hsc (x y) : p.SameCycle x y ↔ q.SameCycle (f x) (f y) := by
    constructor
    · exact map_perm_sameCycle _ _ _ hf
    · intro h
      simpa using map_perm_sameCycle _ _ _ hback h
  apply Finset.card_nbij f
  · intro e he
    exact (mem_orbit _ _ _).2 ((hsc _ _).1 ((mem_orbit _ _ _).1 he))
  · intro _ _ _ _ h
    exact f.injective h
  · intro e he
    refine ⟨f.symm e,?_,f.apply_symm_apply e⟩
    apply (mem_orbit _ _ _).2
    apply (hsc _ _).2
    simpa using (mem_orbit _ _ _).1 he

lemma orbit_inverse {k : ℕ} (p : Equiv.Perm (Fin k)) (d : Fin k) :
    orbit p.symm d=orbit p d := by
  ext e
  simp only [mem_orbit]
  exact Equiv.Perm.sameCycle_inv

lemma flip_inverse {word : List ℕ} {M : MapData} (hM : IsPatch word M) : M.flip.symm=M.flip := by
  apply Equiv.ext
  intro d
  apply M.flip.injective
  rw [M.flip.apply_symm_apply,(hM.1 d).1]

def pentagonEdgeCount (M : MapData) : ℕ :=
  (Finset.univ.filter (fun d => (orbit (face M) d).card=5 ∧
    (orbit (face M) (M.flip d)).card=5)).card

lemma isomorphic_pentagonEdgeCount {word : List ℕ} {M N : MapData}
    (hN : IsPatch word N) (h : Isomorphic M N) : pentagonEdgeCount M=pentagonEdgeCount N := by
  obtain ⟨e,hf,ht⟩ := h
  have hp : ∀ d, ((orbit (face M) d).card=5 ∧ (orbit (face M) (M.flip d)).card=5) ↔
      ((orbit (face N) (e d)).card=5 ∧ (orbit (face N) (N.flip (e d))).card=5) := by
    rcases ht with ⟨ht,_⟩ | ⟨ht,_⟩
    · have hface (d) : e (face M d)=face N (e d) := by
        simp only [face,Equiv.Perm.mul_apply,ht,hf]
      intro d
      rw [orbit_card_transport (face M) (face N) e hface d,
        orbit_card_transport (face M) (face N) e hface (M.flip d),hf]
    · let k := e.trans N.flip
      have hface (d) : k (face M d)=(face N).symm (k d) := by
        change N.flip (e (M.turn (M.flip d))) = N.flip.symm (N.turn.symm (N.flip (e d)))
        rw [ht,hf,flip_inverse hN]
      have hcard (d) : (orbit (face M) d).card=(orbit (face N) (N.flip (e d))).card := by
        have hh := orbit_card_transport (face M) (face N).symm k hface d
        rw [orbit_inverse] at hh
        exact hh
      intro d
      rw [hcard d,hcard (M.flip d),hf,(hN.1 (e d)).1]
      exact and_comm
  unfold pentagonEdgeCount
  apply Finset.card_nbij e
  · intro d hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hp d).1 (Finset.mem_filter.mp hd).2⟩
  · intro _ _ _ _ he
    exact e.injective he
  · intro d hd
    refine ⟨e.symm d,?_,e.apply_symm_apply d⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,(hp _).2 ?_⟩
    simpa using (Finset.mem_filter.mp hd).2

def classPentagonEdgeCount (word : List ℕ) : Classes word → ℕ :=
  Quot.lift (fun P => pentagonEdgeCount P.val)
    (fun _ Q h => isomorphic_pentagonEdgeCount Q.property h)

lemma classPentagonEdgeCount_mk (word : List ℕ) (M : MapData) (hM : IsPatch word M) :
    classPentagonEdgeCount word (Quot.mk _ ⟨M,hM⟩)=pentagonEdgeCount M := rfl

end OMA.S_oeis_a197988
end

/-! Two0Data -/
section

namespace OMA.S_oeis_a197988.Two0
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def sampleFlip : Equiv.Perm (Fin 54) where
  toFun := fun d => (#[3, 33, 6, 0, 8, 36, 2, 11, 4, 13, 41, 7, 15, 9, 18, 12, 20, 47, 14, 23, 16, 25, 50, 19, 27, 21, 30, 24, 32, 53, 26, 35, 28, 1, 38, 31, 5, 42, 34, 46, 43, 10, 37, 40, 51, 49, 39, 17, 52, 45, 22, 44, 48, 29] : Array (Fin 54)).getD d.val 0
  invFun := fun d => (#[3, 33, 6, 0, 8, 36, 2, 11, 4, 13, 41, 7, 15, 9, 18, 12, 20, 47, 14, 23, 16, 25, 50, 19, 27, 21, 30, 24, 32, 53, 26, 35, 28, 1, 38, 31, 5, 42, 34, 46, 43, 10, 37, 40, 51, 49, 39, 17, 52, 45, 22, 44, 48, 29] : Array (Fin 54)).getD d.val 0
  left_inv := by intro d; fin_cases d <;> rfl
  right_inv := by intro d; fin_cases d <;> rfl

def sampleTurn : Equiv.Perm (Fin 54) where
  toFun := fun d => (#[1, 0, 3, 2, 5, 6, 4, 8, 7, 10, 11, 9, 13, 12, 15, 14, 17, 18, 16, 20, 19, 22, 23, 21, 25, 24, 27, 26, 29, 30, 28, 32, 31, 34, 35, 33, 37, 38, 36, 40, 41, 39, 43, 44, 42, 46, 47, 45, 49, 50, 48, 52, 53, 51] : Array (Fin 54)).getD d.val 0
  invFun := fun d => (#[1, 0, 3, 2, 6, 4, 5, 8, 7, 11, 9, 10, 13, 12, 15, 14, 18, 16, 17, 20, 19, 23, 21, 22, 25, 24, 27, 26, 30, 28, 29, 32, 31, 35, 33, 34, 38, 36, 37, 41, 39, 40, 44, 42, 43, 47, 45, 46, 50, 48, 49, 53, 51, 52] : Array (Fin 54)).getD d.val 0
  left_inv := by intro d; fin_cases d <;> rfl
  right_inv := by intro d; fin_cases d <;> rfl

abbrev sample : MapData := ⟨54, sampleFlip, sampleTurn, 0⟩


def turnOrbitTable : Fin 54 → Finset (Fin 54) := fun d => (#[ {0,1}, {0,1}, {2,3}, {2,3}, {4,5,6}, {4,5,6}, {4,5,6}, {7,8}, {7,8}, {9,10,11}, {9,10,11}, {9,10,11}, {12,13}, {12,13}, {14,15}, {14,15}, {16,17,18}, {16,17,18}, {16,17,18}, {19,20}, {19,20}, {21,22,23}, {21,22,23}, {21,22,23}, {24,25}, {24,25}, {26,27}, {26,27}, {28,29,30}, {28,29,30}, {28,29,30}, {31,32}, {31,32}, {33,34,35}, {33,34,35}, {33,34,35}, {36,37,38}, {36,37,38}, {36,37,38}, {39,40,41}, {39,40,41}, {39,40,41}, {42,43,44}, {42,43,44}, {42,43,44}, {45,46,47}, {45,46,47}, {45,46,47}, {48,49,50}, {48,49,50}, {48,49,50}, {51,52,53}, {51,52,53}, {51,52,53} ] : Array (Finset (Fin 54))).getD d.val ∅
def turnLabel (d : Fin 54) : ℕ := (#[ 0,0,1,1,2,2,2,3,3,4,4,4,5,5,6,6,7,7,7,8,8,9,9,9,10,10,11,11,12,12,12,13,13,14,14,14,15,15,15,16,16,16,17,17,17,18,18,18,19,19,19,20,20,20 ] : Array ℕ).getD d.val 0

def turnRepresentative (a : ℕ) : Fin 54 := (#[ 0,2,4,7,9,12,14,16,19,21,24,26,28,31,33,36,39,42,45,48,51 ] : Array (Fin 54)).getD a 0

def turnSteps (d : Fin 54) : ℕ := (#[ 0,1,0,1,0,2,1,0,1,0,2,1,0,1,0,1,0,2,1,0,1,0,2,1,0,1,0,1,0,2,1,0,1,0,2,1,0,2,1,0,2,1,0,2,1,0,2,1,0,2,1,0,2,1 ] : Array ℕ).getD d.val 0

lemma turn_label_invariant : ∀ d, turnLabel (sampleTurn d)=turnLabel d := by decide +kernel

lemma turn_paths : ∀ d, (sampleTurn^turnSteps d) d=turnRepresentative (turnLabel d) := by
  intro d
  fin_cases d <;> decide +kernel

lemma turn_label_membership : ∀ d e, turnLabel d=turnLabel e ↔ e∈turnOrbitTable d := by decide +kernel

lemma turn_orbit_table (d : Fin 54) : orbit sampleTurn d=turnOrbitTable d := by
  ext e
  rw [mem_orbit, sameCycle_iff_label sampleTurn turnLabel turnRepresentative turnSteps
    turn_label_invariant turn_paths, turn_label_membership]
lemma turn_sameCycle (d e : Fin 54) : sampleTurn.SameCycle d e ↔ e∈turnOrbitTable d := by
  rw [← mem_orbit, turn_orbit_table]
lemma turn_orbits : orbits sampleTurn = {{0,1},{2,3},{4,5,6},{7,8},{9,10,11},{12,13},{14,15},{16,17,18},{19,20},{21,22,23},{24,25},{26,27},{28,29,30},{31,32},{33,34,35},{36,37,38},{39,40,41},{42,43,44},{45,46,47},{48,49,50},{51,52,53}} := by
  unfold orbits
  rw [show orbit sampleTurn = turnOrbitTable from funext turn_orbit_table]
  decide +kernel

def faceOrbitTable : Fin 54 → Finset (Fin 54) := fun d => (#[ {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {1,3,6,34,36}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {1,3,6,34,36}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {5,8,11,37,41,43}, {1,3,6,34,36}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {5,8,11,37,41,43}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {10,13,15,18,39,47}, {5,8,11,37,41,43}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {10,13,15,18,39,47}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {10,13,15,18,39,47}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {17,20,23,45,50}, {10,13,15,18,39,47}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {17,20,23,45,50}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {22,25,27,30,48,53}, {17,20,23,45,50}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {22,25,27,30,48,53}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {22,25,27,30,48,53}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {29,32,35,38,42,51}, {22,25,27,30,48,53}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {29,32,35,38,42,51}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {1,3,6,34,36}, {29,32,35,38,42,51}, {1,3,6,34,36}, {5,8,11,37,41,43}, {29,32,35,38,42,51}, {10,13,15,18,39,47}, {40,44,46,49,52}, {5,8,11,37,41,43}, {29,32,35,38,42,51}, {5,8,11,37,41,43}, {40,44,46,49,52}, {17,20,23,45,50}, {40,44,46,49,52}, {10,13,15,18,39,47}, {22,25,27,30,48,53}, {40,44,46,49,52}, {17,20,23,45,50}, {29,32,35,38,42,51}, {40,44,46,49,52}, {22,25,27,30,48,53} ] : Array (Finset (Fin 54))).getD d.val ∅
def faceLabel (d : Fin 54) : ℕ := (#[ 0,1,0,1,0,2,1,0,2,0,3,2,0,3,0,3,0,4,3,0,4,0,5,4,0,5,0,5,0,6,5,0,6,0,1,6,1,2,6,3,7,2,6,2,7,4,7,3,5,7,4,6,7,5 ] : Array ℕ).getD d.val 0

def faceRepresentative (a : ℕ) : Fin 54 := (#[ 0,1,5,10,17,22,29,40 ] : Array (Fin 54)).getD a 0

def faceSteps (d : Fin 54) : ℕ := (#[ 0,0,14,1,13,0,2,12,1,11,0,2,10,1,9,2,8,0,3,7,1,6,0,2,5,1,4,2,3,0,3,2,1,1,4,2,3,5,3,5,0,3,4,4,4,4,1,4,5,2,3,5,3,4 ] : Array ℕ).getD d.val 0

lemma face_label_invariant : ∀ d, faceLabel (((sampleTurn * sampleFlip)) d)=faceLabel d := by decide +kernel

lemma face_paths : ∀ d, (((sampleTurn * sampleFlip))^faceSteps d) d=faceRepresentative (faceLabel d) := by
  intro d
  fin_cases d <;> decide +kernel

lemma face_label_membership : ∀ d e, faceLabel d=faceLabel e ↔ e∈faceOrbitTable d := by decide +kernel

lemma face_orbit_table (d : Fin 54) : orbit ((sampleTurn * sampleFlip)) d=faceOrbitTable d := by
  ext e
  rw [mem_orbit, sameCycle_iff_label ((sampleTurn * sampleFlip)) faceLabel faceRepresentative faceSteps
    face_label_invariant face_paths, face_label_membership]
lemma face_sameCycle (d e : Fin 54) : ((sampleTurn * sampleFlip)).SameCycle d e ↔ e∈faceOrbitTable d := by
  rw [← mem_orbit, face_orbit_table]
lemma face_orbits : orbits ((sampleTurn * sampleFlip)) = {{0,2,4,7,9,12,14,16,19,21,24,26,28,31,33},{1,3,6,34,36},{5,8,11,37,41,43},{10,13,15,18,39,47},{17,20,23,45,50},{22,25,27,30,48,53},{29,32,35,38,42,51},{40,44,46,49,52}} := by
  unfold orbits
  rw [show orbit (sampleTurn * sampleFlip) = faceOrbitTable from funext face_orbit_table]
  decide +kernel
lemma sample_outside : outside sample = faceOrbitTable 0 := by
  exact face_orbit_table 0

lemma sample_flip : ∀ d, sample.flip (sample.flip d) = d ∧ sample.flip d ≠ d := by decide +kernel
lemma sample_no_loop : ∀ d, ¬ sampleTurn.SameCycle d (sample.flip d) := by
  simp_rw [turn_sameCycle]
  decide +kernel
lemma sample_no_multiple : ∀ d e, sampleTurn.SameCycle d e →
    sampleTurn.SameCycle (sample.flip d) (sample.flip e) → d = e := by
  simp_rw [turn_sameCycle]
  decide +kernel
lemma sample_vertices : 3 ≤ (orbits sampleTurn).card := by
  simp only [inside, face, turn_orbits, face_orbits, sample_outside]
  decide +kernel
lemma sample_euler : (orbits sampleTurn).card + (orbits ((sampleTurn * sampleFlip))).card = sample.size / 2 + 2 := by
  simp only [inside, face, turn_orbits, face_orbits, sample_outside]
  decide +kernel
lemma sample_faces_simple : ∀ d e, ((sampleTurn * sampleFlip)).SameCycle d e → sampleTurn.SameCycle d e → d = e := by
  simp_rw [turn_sameCycle, face_sameCycle]
  decide +kernel
lemma sample_degrees : ∀ d, degree sample d = 3 ∨ (degree sample d = 2 ∧
    ∃ e ∈ outside sample, sampleTurn.SameCycle d e) := by
  simp only [degree, turn_orbit_table, sample_outside, turn_sameCycle]
  decide +kernel
lemma sample_inside : inside sample = {{1,34,36,6,3},{5,37,43,41,11,8},{10,39,47,18,15,13},{17,45,50,23,20},{22,48,53,30,27,25},{29,51,42,38,35,32},{40,44,52,49,46}} := by
  simp only [inside, face, turn_orbits, face_orbits, sample_outside]
  decide +kernel
lemma sample_face_sizes : ∀ F ∈ inside sample, F.card = 5 ∨ F.card = 6 := by
  rw [sample_inside]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  intro F h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
lemma sample_pentagons : ((inside sample).filter (fun F => F.card = 5)).card = 3 := by
  simp only [inside, face, turn_orbits, face_orbits, sample_outside]
  decide +kernel
lemma sample_rim : ∃ d ∈ outside sample, ∃ F ∈ inside sample, F.card = 5 ∧ sample.flip d ∈ F := by
  refine ⟨0, ?_, {1,34,36,6,3}, ?_, ?_, ?_⟩ <;> simp only [sample_inside, sample_outside] <;> decide +kernel
lemma sample_word : ∃ d ∈ outside sample, boundaryWord sample d = boundary 2 ∨
    boundaryWord sample d = (boundary 2).reverse := by
  refine ⟨0, ?_, Or.inl ?_⟩
  · simp only [sample_outside]; decide +kernel
  · simp only [boundaryWord, sample_outside, degree, turn_orbit_table]; decide +kernel

def sampleRoots : Fin 54 → Fin 54 := fun v => (#[2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 54)).getD v.val 0

def sampleRanks : Fin 54 → Fin 54 → ℕ := fun v d => ((#[#[0, 0, 0, 1, 2, 2, 1, 4, 3, 6, 6, 5, 8, 7, 10, 9, 12, 11, 11, 13, 13, 12, 11, 12, 13, 13, 11, 12, 9, 9, 10, 7, 8, 6, 5, 6, 3, 4, 4, 8, 7, 7, 5, 6, 6, 10, 9, 10, 9, 10, 10, 7, 8, 8], #[0, 0, 0, 1, 2, 2, 1, 4, 3, 6, 6, 5, 8, 7, 10, 9, 12, 11, 11, 13, 13, 12, 11, 12, 13, 13, 11, 12, 9, 9, 10, 7, 8, 6, 5, 6, 3, 4, 4, 8, 7, 7, 5, 6, 6, 10, 9, 10, 9, 10, 10, 7, 8, 8], #[0, 1, 0, 0, 7, 6, 7, 9, 8, 11, 10, 10, 13, 12, 14, 14, 13, 12, 13, 14, 14, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 10, 11, 11, 8, 9, 8], #[0, 1, 0, 0, 7, 6, 7, 9, 8, 11, 10, 10, 13, 12, 14, 14, 13, 12, 13, 14, 14, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 10, 11, 11, 8, 9, 8], #[0, 1, 2, 1, 0, 0, 0, 12, 13, 11, 10, 11, 13, 12, 14, 14, 13, 12, 13, 14, 14, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 10, 11, 11, 8, 9, 8], #[0, 1, 2, 1, 0, 0, 0, 12, 13, 11, 10, 11, 13, 12, 14, 14, 13, 12, 13, 14, 14, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 10, 11, 11, 8, 9, 8], #[0, 1, 2, 1, 0, 0, 0, 12, 13, 11, 10, 11, 13, 12, 14, 14, 13, 12, 13, 14, 14, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 10, 11, 11, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 0, 0, 11, 10, 11, 13, 12, 14, 14, 13, 12, 13, 14, 14, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 10, 11, 11, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 0, 0, 11, 10, 11, 13, 12, 14, 14, 13, 12, 13, 14, 14, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 10, 11, 11, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 0, 0, 0, 16, 17, 14, 15, 13, 12, 13, 14, 14, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 10, 11, 11, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 0, 0, 0, 16, 17, 14, 15, 13, 12, 13, 14, 14, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 10, 11, 11, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 0, 0, 0, 16, 17, 14, 15, 13, 12, 13, 14, 14, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 10, 11, 11, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 0, 0, 14, 15, 13, 12, 13, 14, 14, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 10, 11, 11, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 0, 0, 14, 15, 13, 12, 13, 14, 14, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 10, 11, 11, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 0, 0, 13, 12, 13, 14, 14, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 10, 11, 11, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 0, 0, 13, 12, 13, 14, 14, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 10, 11, 11, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 0, 0, 0, 14, 15, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 10, 11, 11, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 0, 0, 0, 14, 15, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 10, 11, 11, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 0, 0, 0, 14, 15, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 10, 11, 11, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 13, 12, 13, 0, 0, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 10, 11, 11, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 13, 12, 13, 0, 0, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 10, 11, 11, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 13, 12, 13, 15, 14, 0, 0, 0, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 10, 11, 11, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 13, 12, 13, 15, 14, 0, 0, 0, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 10, 11, 11, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 13, 12, 13, 15, 14, 0, 0, 0, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 10, 11, 11, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 13, 12, 13, 14, 14, 13, 12, 13, 0, 0, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 10, 11, 11, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 13, 12, 13, 14, 14, 13, 12, 13, 0, 0, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 10, 11, 11, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 13, 12, 13, 14, 14, 13, 12, 13, 15, 14, 0, 0, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 10, 11, 11, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 13, 12, 13, 14, 14, 13, 12, 13, 15, 14, 0, 0, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 10, 11, 11, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 13, 12, 13, 14, 14, 13, 12, 13, 15, 14, 17, 16, 0, 0, 0, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 10, 11, 11, 8, 9, 9], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 13, 12, 13, 14, 14, 13, 12, 13, 15, 14, 17, 16, 0, 0, 0, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 10, 11, 11, 8, 9, 9], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 13, 12, 13, 14, 14, 13, 12, 13, 15, 14, 17, 16, 0, 0, 0, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 10, 11, 11, 8, 9, 9], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 13, 12, 13, 14, 14, 13, 12, 13, 14, 14, 12, 13, 11, 10, 11, 0, 0, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 10, 11, 11, 8, 9, 9], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 13, 12, 13, 14, 14, 13, 12, 13, 14, 14, 12, 13, 11, 10, 11, 0, 0, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 10, 11, 11, 8, 9, 9], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 14, 13, 13, 15, 15, 14, 13, 14, 15, 15, 13, 14, 12, 11, 12, 14, 13, 0, 0, 0, 5, 6, 6, 10, 9, 9, 7, 8, 8, 12, 11, 12, 11, 12, 12, 9, 10, 10], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 14, 13, 13, 15, 15, 14, 13, 14, 15, 15, 13, 14, 12, 11, 12, 14, 13, 0, 0, 0, 5, 6, 6, 10, 9, 9, 7, 8, 8, 12, 11, 12, 11, 12, 12, 9, 10, 10], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 14, 13, 13, 15, 15, 14, 13, 14, 15, 15, 13, 14, 12, 11, 12, 14, 13, 0, 0, 0, 5, 6, 6, 10, 9, 9, 7, 8, 8, 12, 11, 12, 11, 12, 12, 9, 10, 10], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 14, 13, 13, 14, 15, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 0, 0, 0, 10, 10, 9, 11, 11, 10, 12, 11, 12, 10, 11, 11, 9, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 14, 13, 13, 14, 15, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 0, 0, 0, 10, 10, 9, 11, 11, 10, 12, 11, 12, 10, 11, 11, 9, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 14, 13, 13, 14, 15, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 0, 0, 0, 10, 10, 9, 11, 11, 10, 12, 11, 12, 10, 11, 11, 9, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 14, 14, 13, 14, 15, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 0, 0, 0, 6, 7, 7, 12, 13, 13, 10, 11, 11, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 14, 14, 13, 14, 15, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 0, 0, 0, 6, 7, 7, 12, 13, 13, 10, 11, 11, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 14, 14, 13, 14, 15, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 0, 0, 0, 6, 7, 7, 12, 13, 13, 10, 11, 11, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 14, 13, 13, 14, 15, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 10, 10, 9, 0, 0, 0, 12, 11, 12, 10, 11, 11, 9, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 14, 13, 13, 14, 15, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 10, 10, 9, 0, 0, 0, 12, 11, 12, 10, 11, 11, 9, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 14, 13, 13, 14, 15, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 10, 10, 9, 0, 0, 0, 12, 11, 12, 10, 11, 11, 9, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 14, 14, 13, 14, 15, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 0, 0, 0, 10, 11, 11, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 14, 14, 13, 14, 15, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 0, 0, 0, 10, 11, 11, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 14, 14, 13, 14, 15, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 0, 0, 0, 10, 11, 11, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 13, 12, 13, 14, 14, 12, 13, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 0, 0, 0, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 13, 12, 13, 14, 14, 12, 13, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 0, 0, 0, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 13, 12, 13, 14, 14, 12, 13, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 0, 0, 0, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 13, 12, 13, 14, 14, 12, 13, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 13, 12, 13, 0, 0, 0], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 13, 12, 13, 14, 14, 12, 13, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 13, 12, 13, 0, 0, 0], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 13, 12, 13, 14, 14, 12, 13, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 9, 8, 9, 6, 7, 7, 11, 10, 11, 13, 12, 13, 0, 0, 0]] : Array (Array (ℕ))).getD v.val #[]).getD d.val 0

def sampleParents : Fin 54 → Fin 54 → Fin 54 := fun v d => ((#[#[0, 1, 2, 2, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 18, 47, 14, 23, 16, 22, 50, 22, 27, 21, 30, 26, 32, 53, 29, 35, 31, 34, 38, 34, 5, 36, 36, 41, 43, 10, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 51], #[0, 1, 2, 2, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 18, 47, 14, 23, 16, 22, 50, 22, 27, 21, 30, 26, 32, 53, 29, 35, 31, 34, 38, 34, 5, 36, 36, 41, 43, 10, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 51], #[0, 0, 2, 3, 5, 36, 5, 8, 4, 11, 41, 7, 13, 9, 18, 12, 17, 47, 17, 23, 16, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 29], #[0, 0, 2, 3, 5, 36, 5, 8, 4, 11, 41, 7, 13, 9, 18, 12, 17, 47, 17, 23, 16, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 29], #[0, 0, 3, 0, 4, 5, 6, 11, 7, 10, 41, 10, 13, 9, 18, 12, 17, 47, 17, 23, 16, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 29], #[0, 0, 3, 0, 4, 5, 6, 11, 7, 10, 41, 10, 13, 9, 18, 12, 17, 47, 17, 23, 16, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 29], #[0, 0, 3, 0, 4, 5, 6, 11, 7, 10, 41, 10, 13, 9, 18, 12, 17, 47, 17, 23, 16, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 29], #[0, 0, 3, 0, 6, 6, 2, 7, 8, 10, 41, 10, 13, 9, 18, 12, 17, 47, 17, 23, 16, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 29], #[0, 0, 3, 0, 6, 6, 2, 7, 8, 10, 41, 10, 13, 9, 18, 12, 17, 47, 17, 23, 16, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 9, 10, 11, 15, 12, 18, 14, 17, 47, 17, 23, 16, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 9, 10, 11, 15, 12, 18, 14, 17, 47, 17, 23, 16, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 9, 10, 11, 15, 12, 18, 14, 17, 47, 17, 23, 16, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 12, 13, 18, 14, 17, 47, 17, 23, 16, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 12, 13, 18, 14, 17, 47, 17, 23, 16, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 14, 15, 17, 47, 17, 23, 16, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 14, 15, 17, 47, 17, 23, 16, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 16, 17, 18, 23, 19, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 16, 17, 18, 23, 19, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 16, 17, 18, 23, 19, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 19, 20, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 19, 20, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 20, 16, 21, 22, 23, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 20, 16, 21, 22, 23, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 20, 16, 21, 22, 23, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 16, 22, 50, 22, 24, 25, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 16, 22, 50, 22, 24, 25, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 16, 22, 50, 22, 25, 21, 26, 27, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 16, 22, 50, 22, 25, 21, 26, 27, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 16, 22, 50, 22, 25, 21, 27, 24, 28, 29, 30, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 16, 22, 50, 22, 25, 21, 27, 24, 28, 29, 30, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 16, 22, 50, 22, 25, 21, 27, 24, 28, 29, 30, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 16, 22, 50, 22, 27, 21, 30, 26, 29, 53, 29, 31, 32, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 16, 22, 50, 22, 27, 21, 30, 26, 29, 53, 29, 31, 32, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 18, 47, 14, 23, 16, 22, 50, 22, 27, 21, 30, 26, 29, 53, 29, 32, 28, 33, 34, 35, 5, 36, 36, 41, 43, 10, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 18, 47, 14, 23, 16, 22, 50, 22, 27, 21, 30, 26, 29, 53, 29, 32, 28, 33, 34, 35, 5, 36, 36, 41, 43, 10, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 18, 47, 14, 23, 16, 22, 50, 22, 27, 21, 30, 26, 29, 53, 29, 32, 28, 33, 34, 35, 5, 36, 36, 41, 43, 10, 37, 42, 42, 46, 39, 46, 52, 48, 48, 44, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 18, 47, 14, 23, 19, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 36, 37, 38, 41, 41, 10, 44, 44, 51, 49, 39, 46, 52, 48, 48, 53, 53, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 18, 47, 14, 23, 19, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 36, 37, 38, 41, 41, 10, 44, 44, 51, 49, 39, 46, 52, 48, 48, 53, 53, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 18, 47, 14, 23, 19, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 36, 37, 38, 41, 41, 10, 44, 44, 51, 49, 39, 46, 52, 48, 48, 53, 53, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 18, 47, 14, 23, 19, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 39, 40, 41, 37, 42, 42, 49, 45, 45, 52, 48, 48, 44, 51, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 18, 47, 14, 23, 19, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 39, 40, 41, 37, 42, 42, 49, 45, 45, 52, 48, 48, 44, 51, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 18, 47, 14, 23, 19, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 39, 40, 41, 37, 42, 42, 49, 45, 45, 52, 48, 48, 44, 51, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 18, 47, 14, 23, 19, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 41, 41, 10, 42, 43, 44, 49, 39, 46, 52, 48, 48, 53, 53, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 18, 47, 14, 23, 19, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 41, 41, 10, 42, 43, 44, 49, 39, 46, 52, 48, 48, 53, 53, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 18, 47, 14, 23, 19, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 41, 41, 10, 42, 43, 44, 49, 39, 46, 52, 48, 48, 53, 53, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 18, 18, 14, 23, 19, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 45, 46, 47, 52, 48, 48, 44, 51, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 18, 18, 14, 23, 19, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 45, 46, 47, 52, 48, 48, 44, 51, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 18, 18, 14, 23, 19, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 45, 46, 47, 52, 48, 48, 44, 51, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 16, 25, 21, 21, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 48, 49, 50, 44, 51, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 16, 25, 21, 21, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 48, 49, 50, 44, 51, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 16, 25, 21, 21, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 48, 49, 50, 44, 51, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 16, 25, 21, 21, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 49, 45, 49, 51, 52, 53], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 16, 25, 21, 21, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 49, 45, 49, 51, 52, 53], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 16, 25, 21, 21, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 43, 40, 37, 42, 42, 46, 39, 46, 49, 45, 49, 51, 52, 53]] : Array (Array (Fin 54))).getD v.val #[]).getD d.val 0

lemma sample_rank_zero : ∀ v d, ¬ sampleTurn.SameCycle v d →
    sampleRanks v d = 0 → d = sampleRoots v := by
  simp_rw [turn_sameCycle]
  decide +kernel
lemma sample_rank_step : ∀ v d, ¬ sampleTurn.SameCycle v d →
    sampleRanks v d ≠ 0 →
    ¬ sampleTurn.SameCycle v (sampleParents v d) ∧
    sampleRanks v (sampleParents v d) < sampleRanks v d ∧
    avoiding sample v d (sampleParents v d) ∧
    avoiding sample v (sampleParents v d) d := by
  intro v
  fin_cases v <;> unfold avoiding adjacent <;> simp_rw [turn_sameCycle] <;> decide +kernel
lemma sample_two_connected : ∀ v d e, ¬ sampleTurn.SameCycle v d →
    ¬ sampleTurn.SameCycle v e → Relation.ReflTransGen (avoiding sample v) d e := by
  intro v d e hd he
  have h := reach_of_rank (avoiding sample v) (fun x => ¬ sampleTurn.SameCycle v x)
    (sampleRoots v) (sampleRanks v) (sampleParents v)
    (sample_rank_zero v) (sample_rank_step v)
  exact (h d hd).1.trans (h e he).2
lemma sample_spare_vertex : ∀ d e, ∃ v : Fin sample.size,
    ¬ sampleTurn.SameCycle v d ∧ ¬ sampleTurn.SameCycle v e := by
  simp_rw [turn_sameCycle]
  decide +kernel
lemma sample_connected : ∀ d e, Relation.ReflTransGen (adjacent sample) d e := by
  intro d e
  obtain ⟨v,hd,he⟩ := sample_spare_vertex d e
  have h := sample_two_connected v d e hd he
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact (ih hs.1).tail hs.2.2

end OMA.S_oeis_a197988.Two0
end

/-! Two0 -/
section
namespace OMA.S_oeis_a197988.Two0
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
lemma sample_isPatch : IsPatch (boundary 2) sample := by
  exact ⟨sample_flip, sample_no_loop, sample_no_multiple, sample_connected,
    sample_vertices, sample_two_connected, sample_euler,
    sample_faces_simple, sample_degrees, sample_face_sizes, sample_pentagons,
    sample_rim, sample_word⟩


end OMA.S_oeis_a197988.Two0
end

/-! Two1Data -/
section

namespace OMA.S_oeis_a197988.Two1
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def sampleFlip : Equiv.Perm (Fin 48) where
  toFun := fun d => (#[3, 33, 6, 0, 8, 36, 2, 11, 4, 13, 40, 7, 15, 9, 18, 12, 20, 41, 14, 23, 16, 25, 46, 19, 27, 21, 30, 24, 32, 47, 26, 35, 28, 1, 38, 31, 5, 42, 34, 43, 10, 17, 37, 39, 45, 44, 22, 29] : Array (Fin 48)).getD d.val 0
  invFun := fun d => (#[3, 33, 6, 0, 8, 36, 2, 11, 4, 13, 40, 7, 15, 9, 18, 12, 20, 41, 14, 23, 16, 25, 46, 19, 27, 21, 30, 24, 32, 47, 26, 35, 28, 1, 38, 31, 5, 42, 34, 43, 10, 17, 37, 39, 45, 44, 22, 29] : Array (Fin 48)).getD d.val 0
  left_inv := by intro d; fin_cases d <;> rfl
  right_inv := by intro d; fin_cases d <;> rfl

def sampleTurn : Equiv.Perm (Fin 48) where
  toFun := fun d => (#[1, 0, 3, 2, 5, 6, 4, 8, 7, 10, 11, 9, 13, 12, 15, 14, 17, 18, 16, 20, 19, 22, 23, 21, 25, 24, 27, 26, 29, 30, 28, 32, 31, 34, 35, 33, 37, 38, 36, 40, 41, 39, 43, 44, 42, 46, 47, 45] : Array (Fin 48)).getD d.val 0
  invFun := fun d => (#[1, 0, 3, 2, 6, 4, 5, 8, 7, 11, 9, 10, 13, 12, 15, 14, 18, 16, 17, 20, 19, 23, 21, 22, 25, 24, 27, 26, 30, 28, 29, 32, 31, 35, 33, 34, 38, 36, 37, 41, 39, 40, 44, 42, 43, 47, 45, 46] : Array (Fin 48)).getD d.val 0
  left_inv := by intro d; fin_cases d <;> rfl
  right_inv := by intro d; fin_cases d <;> rfl

abbrev sample : MapData := ⟨48, sampleFlip, sampleTurn, 0⟩


def turnOrbitTable : Fin 48 → Finset (Fin 48) := fun d => (#[ {0,1}, {0,1}, {2,3}, {2,3}, {4,5,6}, {4,5,6}, {4,5,6}, {7,8}, {7,8}, {9,10,11}, {9,10,11}, {9,10,11}, {12,13}, {12,13}, {14,15}, {14,15}, {16,17,18}, {16,17,18}, {16,17,18}, {19,20}, {19,20}, {21,22,23}, {21,22,23}, {21,22,23}, {24,25}, {24,25}, {26,27}, {26,27}, {28,29,30}, {28,29,30}, {28,29,30}, {31,32}, {31,32}, {33,34,35}, {33,34,35}, {33,34,35}, {36,37,38}, {36,37,38}, {36,37,38}, {39,40,41}, {39,40,41}, {39,40,41}, {42,43,44}, {42,43,44}, {42,43,44}, {45,46,47}, {45,46,47}, {45,46,47} ] : Array (Finset (Fin 48))).getD d.val ∅
def turnLabel (d : Fin 48) : ℕ := (#[ 0,0,1,1,2,2,2,3,3,4,4,4,5,5,6,6,7,7,7,8,8,9,9,9,10,10,11,11,12,12,12,13,13,14,14,14,15,15,15,16,16,16,17,17,17,18,18,18 ] : Array ℕ).getD d.val 0

def turnRepresentative (a : ℕ) : Fin 48 := (#[ 0,2,4,7,9,12,14,16,19,21,24,26,28,31,33,36,39,42,45 ] : Array (Fin 48)).getD a 0

def turnSteps (d : Fin 48) : ℕ := (#[ 0,1,0,1,0,2,1,0,1,0,2,1,0,1,0,1,0,2,1,0,1,0,2,1,0,1,0,1,0,2,1,0,1,0,2,1,0,2,1,0,2,1,0,2,1,0,2,1 ] : Array ℕ).getD d.val 0

lemma turn_label_invariant : ∀ d, turnLabel (sampleTurn d)=turnLabel d := by decide +kernel

lemma turn_paths : ∀ d, (sampleTurn^turnSteps d) d=turnRepresentative (turnLabel d) := by
  intro d
  fin_cases d <;> decide +kernel

lemma turn_label_membership : ∀ d e, turnLabel d=turnLabel e ↔ e∈turnOrbitTable d := by decide +kernel

lemma turn_orbit_table (d : Fin 48) : orbit sampleTurn d=turnOrbitTable d := by
  ext e
  rw [mem_orbit, sameCycle_iff_label sampleTurn turnLabel turnRepresentative turnSteps
    turn_label_invariant turn_paths, turn_label_membership]
lemma turn_sameCycle (d e : Fin 48) : sampleTurn.SameCycle d e ↔ e∈turnOrbitTable d := by
  rw [← mem_orbit, turn_orbit_table]
lemma turn_orbits : orbits sampleTurn = {{0,1},{2,3},{4,5,6},{7,8},{9,10,11},{12,13},{14,15},{16,17,18},{19,20},{21,22,23},{24,25},{26,27},{28,29,30},{31,32},{33,34,35},{36,37,38},{39,40,41},{42,43,44},{45,46,47}} := by
  unfold orbits
  rw [show orbit sampleTurn = turnOrbitTable from funext turn_orbit_table]
  decide +kernel

def faceOrbitTable : Fin 48 → Finset (Fin 48) := fun d => (#[ {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {1,3,6,34,36}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {1,3,6,34,36}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {5,8,11,37,40,43}, {1,3,6,34,36}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {5,8,11,37,40,43}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {10,13,15,18,41}, {5,8,11,37,40,43}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {10,13,15,18,41}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {10,13,15,18,41}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {17,20,23,39,44,46}, {10,13,15,18,41}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {17,20,23,39,44,46}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {22,25,27,30,47}, {17,20,23,39,44,46}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {22,25,27,30,47}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {22,25,27,30,47}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {29,32,35,38,42,45}, {22,25,27,30,47}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {29,32,35,38,42,45}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {1,3,6,34,36}, {29,32,35,38,42,45}, {1,3,6,34,36}, {5,8,11,37,40,43}, {29,32,35,38,42,45}, {17,20,23,39,44,46}, {5,8,11,37,40,43}, {10,13,15,18,41}, {29,32,35,38,42,45}, {5,8,11,37,40,43}, {17,20,23,39,44,46}, {29,32,35,38,42,45}, {17,20,23,39,44,46}, {22,25,27,30,47} ] : Array (Finset (Fin 48))).getD d.val ∅
def faceLabel (d : Fin 48) : ℕ := (#[ 0,1,0,1,0,2,1,0,2,0,3,2,0,3,0,3,0,4,3,0,4,0,5,4,0,5,0,5,0,6,5,0,6,0,1,6,1,2,6,4,2,3,6,2,4,6,4,5 ] : Array ℕ).getD d.val 0

def faceRepresentative (a : ℕ) : Fin 48 := (#[ 0,1,5,10,17,22,29 ] : Array (Fin 48)).getD a 0

def faceSteps (d : Fin 48) : ℕ := (#[ 0,0,14,1,13,0,2,12,1,11,0,2,10,1,9,2,8,0,3,7,1,6,0,2,5,1,4,2,3,0,3,2,1,1,4,2,3,5,3,5,3,4,4,4,4,5,3,4 ] : Array ℕ).getD d.val 0

lemma face_label_invariant : ∀ d, faceLabel (((sampleTurn * sampleFlip)) d)=faceLabel d := by decide +kernel

lemma face_paths : ∀ d, (((sampleTurn * sampleFlip))^faceSteps d) d=faceRepresentative (faceLabel d) := by
  intro d
  fin_cases d <;> decide +kernel

lemma face_label_membership : ∀ d e, faceLabel d=faceLabel e ↔ e∈faceOrbitTable d := by decide +kernel

lemma face_orbit_table (d : Fin 48) : orbit ((sampleTurn * sampleFlip)) d=faceOrbitTable d := by
  ext e
  rw [mem_orbit, sameCycle_iff_label ((sampleTurn * sampleFlip)) faceLabel faceRepresentative faceSteps
    face_label_invariant face_paths, face_label_membership]
lemma face_sameCycle (d e : Fin 48) : ((sampleTurn * sampleFlip)).SameCycle d e ↔ e∈faceOrbitTable d := by
  rw [← mem_orbit, face_orbit_table]
lemma face_orbits : orbits ((sampleTurn * sampleFlip)) = {{0,2,4,7,9,12,14,16,19,21,24,26,28,31,33},{1,3,6,34,36},{5,8,11,37,40,43},{10,13,15,18,41},{17,20,23,39,44,46},{22,25,27,30,47},{29,32,35,38,42,45}} := by
  unfold orbits
  rw [show orbit (sampleTurn * sampleFlip) = faceOrbitTable from funext face_orbit_table]
  decide +kernel
lemma sample_outside : outside sample = faceOrbitTable 0 := by
  exact face_orbit_table 0

lemma sample_flip : ∀ d, sample.flip (sample.flip d) = d ∧ sample.flip d ≠ d := by decide +kernel
lemma sample_no_loop : ∀ d, ¬ sampleTurn.SameCycle d (sample.flip d) := by
  simp_rw [turn_sameCycle]
  decide +kernel
lemma sample_no_multiple : ∀ d e, sampleTurn.SameCycle d e →
    sampleTurn.SameCycle (sample.flip d) (sample.flip e) → d = e := by
  simp_rw [turn_sameCycle]
  decide +kernel
lemma sample_vertices : 3 ≤ (orbits sampleTurn).card := by
  simp only [inside, face, turn_orbits, face_orbits, sample_outside]
  decide +kernel
lemma sample_euler : (orbits sampleTurn).card + (orbits ((sampleTurn * sampleFlip))).card = sample.size / 2 + 2 := by
  simp only [inside, face, turn_orbits, face_orbits, sample_outside]
  decide +kernel
lemma sample_faces_simple : ∀ d e, ((sampleTurn * sampleFlip)).SameCycle d e → sampleTurn.SameCycle d e → d = e := by
  simp_rw [turn_sameCycle, face_sameCycle]
  decide +kernel
lemma sample_degrees : ∀ d, degree sample d = 3 ∨ (degree sample d = 2 ∧
    ∃ e ∈ outside sample, sampleTurn.SameCycle d e) := by
  simp only [degree, turn_orbit_table, sample_outside, turn_sameCycle]
  decide +kernel
lemma sample_inside : inside sample = {{1,34,36,6,3},{5,37,43,40,11,8},{10,41,18,15,13},{17,39,44,46,23,20},{22,47,30,27,25},{29,45,42,38,35,32}} := by
  simp only [inside, face, turn_orbits, face_orbits, sample_outside]
  decide +kernel
lemma sample_face_sizes : ∀ F ∈ inside sample, F.card = 5 ∨ F.card = 6 := by
  rw [sample_inside]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  intro F h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
lemma sample_pentagons : ((inside sample).filter (fun F => F.card = 5)).card = 3 := by
  simp only [inside, face, turn_orbits, face_orbits, sample_outside]
  decide +kernel
lemma sample_rim : ∃ d ∈ outside sample, ∃ F ∈ inside sample, F.card = 5 ∧ sample.flip d ∈ F := by
  refine ⟨0, ?_, {1,34,36,6,3}, ?_, ?_, ?_⟩ <;> simp only [sample_inside, sample_outside] <;> decide +kernel
lemma sample_word : ∃ d ∈ outside sample, boundaryWord sample d = boundary 2 ∨
    boundaryWord sample d = (boundary 2).reverse := by
  refine ⟨0, ?_, Or.inl ?_⟩
  · simp only [sample_outside]; decide +kernel
  · simp only [boundaryWord, sample_outside, degree, turn_orbit_table]; decide +kernel

def sampleRoots : Fin 48 → Fin 48 := fun v => (#[2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 48)).getD v.val 0

def sampleRanks : Fin 48 → Fin 48 → ℕ := fun v d => ((#[#[0, 0, 0, 1, 2, 2, 1, 4, 3, 6, 6, 5, 8, 7, 10, 9, 10, 9, 10, 11, 11, 10, 9, 10, 12, 11, 11, 12, 9, 9, 10, 7, 8, 6, 5, 6, 3, 4, 4, 7, 7, 8, 5, 6, 6, 7, 8, 8], #[0, 0, 0, 1, 2, 2, 1, 4, 3, 6, 6, 5, 8, 7, 10, 9, 10, 9, 10, 11, 11, 10, 9, 10, 12, 11, 11, 12, 9, 9, 10, 7, 8, 6, 5, 6, 3, 4, 4, 7, 7, 8, 5, 6, 6, 7, 8, 8], #[0, 1, 0, 0, 7, 6, 7, 9, 8, 11, 10, 10, 13, 12, 12, 13, 11, 10, 11, 12, 12, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 8, 9, 8], #[0, 1, 0, 0, 7, 6, 7, 9, 8, 11, 10, 10, 13, 12, 12, 13, 11, 10, 11, 12, 12, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 8, 9, 8], #[0, 1, 2, 1, 0, 0, 0, 12, 13, 11, 10, 11, 13, 12, 12, 13, 11, 10, 11, 12, 12, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 8, 9, 8], #[0, 1, 2, 1, 0, 0, 0, 12, 13, 11, 10, 11, 13, 12, 12, 13, 11, 10, 11, 12, 12, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 8, 9, 8], #[0, 1, 2, 1, 0, 0, 0, 12, 13, 11, 10, 11, 13, 12, 12, 13, 11, 10, 11, 12, 12, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 0, 0, 11, 10, 11, 13, 12, 12, 13, 11, 10, 11, 12, 12, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 0, 0, 11, 10, 11, 13, 12, 12, 13, 11, 10, 11, 12, 12, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 0, 0, 0, 14, 15, 12, 13, 11, 10, 11, 12, 12, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 0, 0, 0, 14, 15, 12, 13, 11, 10, 11, 12, 12, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 0, 0, 0, 14, 15, 12, 13, 11, 10, 11, 12, 12, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 0, 0, 12, 13, 11, 10, 11, 12, 12, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 0, 0, 12, 13, 11, 10, 11, 12, 12, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 0, 0, 11, 10, 11, 12, 12, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 0, 0, 11, 10, 11, 12, 12, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 0, 0, 0, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 0, 0, 0, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 0, 0, 0, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 11, 10, 11, 0, 0, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 11, 10, 11, 0, 0, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 11, 10, 11, 13, 12, 0, 0, 0, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 11, 10, 11, 13, 12, 0, 0, 0, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 11, 10, 11, 13, 12, 0, 0, 0, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 11, 10, 11, 12, 12, 11, 10, 11, 0, 0, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 11, 10, 11, 12, 12, 11, 10, 11, 0, 0, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 11, 10, 11, 12, 12, 11, 10, 11, 13, 12, 0, 0, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 11, 10, 11, 12, 12, 11, 10, 11, 13, 12, 0, 0, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 11, 10, 11, 12, 12, 11, 10, 11, 13, 12, 15, 14, 0, 0, 0, 4, 5, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 8, 9, 9], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 11, 10, 11, 12, 12, 11, 10, 11, 13, 12, 15, 14, 0, 0, 0, 4, 5, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 8, 9, 9], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 11, 10, 11, 12, 12, 11, 10, 11, 13, 12, 15, 14, 0, 0, 0, 4, 5, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 8, 9, 9], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 11, 10, 11, 12, 12, 11, 10, 11, 13, 12, 12, 13, 11, 10, 11, 0, 0, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 8, 9, 9], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 11, 10, 11, 12, 12, 11, 10, 11, 13, 12, 12, 13, 11, 10, 11, 0, 0, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 8, 9, 9], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 13, 13, 12, 11, 12, 14, 13, 13, 14, 12, 11, 12, 14, 13, 0, 0, 0, 5, 6, 6, 9, 9, 10, 7, 8, 8, 9, 10, 10], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 13, 13, 12, 11, 12, 14, 13, 13, 14, 12, 11, 12, 14, 13, 0, 0, 0, 5, 6, 6, 9, 9, 10, 7, 8, 8, 9, 10, 10], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 13, 13, 12, 11, 12, 14, 13, 13, 14, 12, 11, 12, 14, 13, 0, 0, 0, 5, 6, 6, 9, 9, 10, 7, 8, 8, 9, 10, 10], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 0, 0, 0, 10, 9, 10, 11, 11, 10, 9, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 0, 0, 0, 10, 9, 10, 11, 11, 10, 9, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 0, 0, 0, 10, 9, 10, 11, 11, 10, 9, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 14, 14, 13, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 0, 0, 0, 6, 7, 7, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 14, 14, 13, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 0, 0, 0, 6, 7, 7, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 14, 14, 13, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 0, 0, 0, 6, 7, 7, 8, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 10, 9, 10, 0, 0, 0, 9, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 10, 9, 10, 0, 0, 0, 9, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 10, 9, 10, 0, 0, 0, 9, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 11, 10, 11, 13, 12, 12, 13, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 0, 0, 0], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 11, 10, 11, 13, 12, 12, 13, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 0, 0, 0], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 11, 10, 11, 13, 12, 12, 13, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 5, 4, 8, 9, 9, 6, 7, 7, 0, 0, 0]] : Array (Array (ℕ))).getD v.val #[]).getD d.val 0

def sampleParents : Fin 48 → Fin 48 → Fin 48 := fun v d => ((#[#[0, 1, 2, 2, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 41, 17, 23, 16, 22, 46, 22, 25, 21, 30, 26, 32, 47, 29, 35, 31, 34, 38, 34, 5, 36, 36, 43, 10, 40, 37, 42, 42, 44, 45, 45], #[0, 1, 2, 2, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 41, 17, 23, 16, 22, 46, 22, 25, 21, 30, 26, 32, 47, 29, 35, 31, 34, 38, 34, 5, 36, 36, 43, 10, 40, 37, 42, 42, 44, 45, 45], #[0, 0, 2, 3, 5, 36, 5, 8, 4, 11, 40, 7, 13, 9, 18, 14, 17, 41, 17, 23, 16, 22, 46, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 44, 45, 29], #[0, 0, 2, 3, 5, 36, 5, 8, 4, 11, 40, 7, 13, 9, 18, 14, 17, 41, 17, 23, 16, 22, 46, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 44, 45, 29], #[0, 0, 3, 0, 4, 5, 6, 11, 7, 10, 40, 10, 13, 9, 18, 14, 17, 41, 17, 23, 16, 22, 46, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 44, 45, 29], #[0, 0, 3, 0, 4, 5, 6, 11, 7, 10, 40, 10, 13, 9, 18, 14, 17, 41, 17, 23, 16, 22, 46, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 44, 45, 29], #[0, 0, 3, 0, 4, 5, 6, 11, 7, 10, 40, 10, 13, 9, 18, 14, 17, 41, 17, 23, 16, 22, 46, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 44, 45, 29], #[0, 0, 3, 0, 6, 6, 2, 7, 8, 10, 40, 10, 13, 9, 18, 14, 17, 41, 17, 23, 16, 22, 46, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 44, 45, 29], #[0, 0, 3, 0, 6, 6, 2, 7, 8, 10, 40, 10, 13, 9, 18, 14, 17, 41, 17, 23, 16, 22, 46, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 44, 45, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 9, 10, 11, 15, 12, 18, 14, 17, 41, 17, 23, 16, 22, 46, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 44, 45, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 9, 10, 11, 15, 12, 18, 14, 17, 41, 17, 23, 16, 22, 46, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 44, 45, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 9, 10, 11, 15, 12, 18, 14, 17, 41, 17, 23, 16, 22, 46, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 44, 45, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 12, 13, 18, 14, 17, 41, 17, 23, 16, 22, 46, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 44, 45, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 12, 13, 18, 14, 17, 41, 17, 23, 16, 22, 46, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 44, 45, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 14, 15, 17, 41, 17, 23, 16, 22, 46, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 44, 45, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 14, 15, 17, 41, 17, 23, 16, 22, 46, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 44, 45, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 16, 17, 18, 23, 19, 22, 46, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 44, 45, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 16, 17, 18, 23, 19, 22, 46, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 44, 45, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 16, 17, 18, 23, 19, 22, 46, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 44, 45, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 18, 12, 17, 41, 17, 19, 20, 22, 46, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 44, 45, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 18, 12, 17, 41, 17, 19, 20, 22, 46, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 44, 45, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 18, 12, 17, 41, 17, 20, 16, 21, 22, 23, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 44, 45, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 18, 12, 17, 41, 17, 20, 16, 21, 22, 23, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 44, 45, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 18, 12, 17, 41, 17, 20, 16, 21, 22, 23, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 44, 45, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 18, 12, 17, 41, 17, 23, 16, 22, 46, 22, 24, 25, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 44, 45, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 18, 12, 17, 41, 17, 23, 16, 22, 46, 22, 24, 25, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 44, 45, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 18, 12, 17, 41, 17, 23, 16, 22, 46, 22, 25, 21, 26, 27, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 44, 45, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 18, 12, 17, 41, 17, 23, 16, 22, 46, 22, 25, 21, 26, 27, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 44, 45, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 18, 12, 17, 41, 17, 23, 16, 22, 46, 22, 25, 21, 27, 24, 28, 29, 30, 35, 31, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 44, 45, 45], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 18, 12, 17, 41, 17, 23, 16, 22, 46, 22, 25, 21, 27, 24, 28, 29, 30, 35, 31, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 44, 45, 45], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 18, 12, 17, 41, 17, 23, 16, 22, 46, 22, 25, 21, 27, 24, 28, 29, 30, 35, 31, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 44, 45, 45], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 18, 12, 17, 41, 17, 23, 16, 22, 46, 22, 25, 21, 30, 26, 29, 47, 29, 31, 32, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 44, 45, 45], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 18, 12, 17, 41, 17, 23, 16, 22, 46, 22, 25, 21, 30, 26, 29, 47, 29, 31, 32, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 44, 45, 45], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 41, 17, 23, 16, 22, 46, 22, 25, 21, 30, 26, 29, 47, 29, 32, 28, 33, 34, 35, 5, 36, 36, 43, 10, 40, 37, 42, 42, 44, 45, 45], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 41, 17, 23, 16, 22, 46, 22, 25, 21, 30, 26, 29, 47, 29, 32, 28, 33, 34, 35, 5, 36, 36, 43, 10, 40, 37, 42, 42, 44, 45, 45], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 41, 17, 23, 16, 22, 46, 22, 25, 21, 30, 26, 29, 47, 29, 32, 28, 33, 34, 35, 5, 36, 36, 43, 10, 40, 37, 42, 42, 44, 45, 45], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 41, 17, 23, 19, 22, 46, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 36, 37, 38, 40, 10, 40, 44, 44, 45, 47, 47, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 41, 17, 23, 19, 22, 46, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 36, 37, 38, 40, 10, 40, 44, 44, 45, 47, 47, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 41, 17, 23, 19, 22, 46, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 36, 37, 38, 40, 10, 40, 44, 44, 45, 47, 47, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 20, 18, 14, 23, 19, 22, 46, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 39, 40, 41, 37, 42, 42, 44, 45, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 20, 18, 14, 23, 19, 22, 46, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 39, 40, 41, 37, 42, 42, 44, 45, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 20, 18, 14, 23, 19, 22, 46, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 39, 40, 41, 37, 42, 42, 44, 45, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 41, 17, 23, 19, 22, 46, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 10, 40, 42, 43, 44, 47, 47, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 41, 17, 23, 19, 22, 46, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 10, 40, 42, 43, 44, 47, 47, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 41, 17, 23, 19, 22, 46, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 40, 10, 40, 42, 43, 44, 47, 47, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 18, 12, 17, 41, 17, 20, 16, 25, 21, 21, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 45, 46, 47], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 18, 12, 17, 41, 17, 20, 16, 25, 21, 21, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 45, 46, 47], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 18, 12, 17, 41, 17, 20, 16, 25, 21, 21, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 34, 43, 39, 39, 37, 42, 42, 45, 46, 47]] : Array (Array (Fin 48))).getD v.val #[]).getD d.val 0

lemma sample_rank_zero : ∀ v d, ¬ sampleTurn.SameCycle v d →
    sampleRanks v d = 0 → d = sampleRoots v := by
  simp_rw [turn_sameCycle]
  decide +kernel
lemma sample_rank_step : ∀ v d, ¬ sampleTurn.SameCycle v d →
    sampleRanks v d ≠ 0 →
    ¬ sampleTurn.SameCycle v (sampleParents v d) ∧
    sampleRanks v (sampleParents v d) < sampleRanks v d ∧
    avoiding sample v d (sampleParents v d) ∧
    avoiding sample v (sampleParents v d) d := by
  intro v
  fin_cases v <;> unfold avoiding adjacent <;> simp_rw [turn_sameCycle] <;> decide +kernel
lemma sample_two_connected : ∀ v d e, ¬ sampleTurn.SameCycle v d →
    ¬ sampleTurn.SameCycle v e → Relation.ReflTransGen (avoiding sample v) d e := by
  intro v d e hd he
  have h := reach_of_rank (avoiding sample v) (fun x => ¬ sampleTurn.SameCycle v x)
    (sampleRoots v) (sampleRanks v) (sampleParents v)
    (sample_rank_zero v) (sample_rank_step v)
  exact (h d hd).1.trans (h e he).2
lemma sample_spare_vertex : ∀ d e, ∃ v : Fin sample.size,
    ¬ sampleTurn.SameCycle v d ∧ ¬ sampleTurn.SameCycle v e := by
  simp_rw [turn_sameCycle]
  decide +kernel
lemma sample_connected : ∀ d e, Relation.ReflTransGen (adjacent sample) d e := by
  intro d e
  obtain ⟨v,hd,he⟩ := sample_spare_vertex d e
  have h := sample_two_connected v d e hd he
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact (ih hs.1).tail hs.2.2

end OMA.S_oeis_a197988.Two1
end

/-! Two1 -/
section
namespace OMA.S_oeis_a197988.Two1
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
lemma sample_isPatch : IsPatch (boundary 2) sample := by
  exact ⟨sample_flip, sample_no_loop, sample_no_multiple, sample_connected,
    sample_vertices, sample_two_connected, sample_euler,
    sample_faces_simple, sample_degrees, sample_face_sizes, sample_pentagons,
    sample_rim, sample_word⟩


end OMA.S_oeis_a197988.Two1
end

/-! Two2Data -/
section

namespace OMA.S_oeis_a197988.Two2
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def sampleFlip : Equiv.Perm (Fin 54) where
  toFun := fun d => (#[3, 33, 6, 0, 8, 36, 2, 11, 4, 13, 44, 7, 15, 9, 18, 12, 20, 47, 14, 23, 16, 25, 50, 19, 27, 21, 30, 24, 32, 53, 26, 35, 28, 1, 41, 31, 5, 43, 39, 38, 51, 34, 46, 37, 10, 49, 42, 17, 52, 45, 22, 40, 48, 29] : Array (Fin 54)).getD d.val 0
  invFun := fun d => (#[3, 33, 6, 0, 8, 36, 2, 11, 4, 13, 44, 7, 15, 9, 18, 12, 20, 47, 14, 23, 16, 25, 50, 19, 27, 21, 30, 24, 32, 53, 26, 35, 28, 1, 41, 31, 5, 43, 39, 38, 51, 34, 46, 37, 10, 49, 42, 17, 52, 45, 22, 40, 48, 29] : Array (Fin 54)).getD d.val 0
  left_inv := by intro d; fin_cases d <;> rfl
  right_inv := by intro d; fin_cases d <;> rfl

def sampleTurn : Equiv.Perm (Fin 54) where
  toFun := fun d => (#[1, 0, 3, 2, 5, 6, 4, 8, 7, 10, 11, 9, 13, 12, 15, 14, 17, 18, 16, 20, 19, 22, 23, 21, 25, 24, 27, 26, 29, 30, 28, 32, 31, 34, 35, 33, 37, 38, 36, 40, 41, 39, 43, 44, 42, 46, 47, 45, 49, 50, 48, 52, 53, 51] : Array (Fin 54)).getD d.val 0
  invFun := fun d => (#[1, 0, 3, 2, 6, 4, 5, 8, 7, 11, 9, 10, 13, 12, 15, 14, 18, 16, 17, 20, 19, 23, 21, 22, 25, 24, 27, 26, 30, 28, 29, 32, 31, 35, 33, 34, 38, 36, 37, 41, 39, 40, 44, 42, 43, 47, 45, 46, 50, 48, 49, 53, 51, 52] : Array (Fin 54)).getD d.val 0
  left_inv := by intro d; fin_cases d <;> rfl
  right_inv := by intro d; fin_cases d <;> rfl

abbrev sample : MapData := ⟨54, sampleFlip, sampleTurn, 0⟩


def turnOrbitTable : Fin 54 → Finset (Fin 54) := fun d => (#[ {0,1}, {0,1}, {2,3}, {2,3}, {4,5,6}, {4,5,6}, {4,5,6}, {7,8}, {7,8}, {9,10,11}, {9,10,11}, {9,10,11}, {12,13}, {12,13}, {14,15}, {14,15}, {16,17,18}, {16,17,18}, {16,17,18}, {19,20}, {19,20}, {21,22,23}, {21,22,23}, {21,22,23}, {24,25}, {24,25}, {26,27}, {26,27}, {28,29,30}, {28,29,30}, {28,29,30}, {31,32}, {31,32}, {33,34,35}, {33,34,35}, {33,34,35}, {36,37,38}, {36,37,38}, {36,37,38}, {39,40,41}, {39,40,41}, {39,40,41}, {42,43,44}, {42,43,44}, {42,43,44}, {45,46,47}, {45,46,47}, {45,46,47}, {48,49,50}, {48,49,50}, {48,49,50}, {51,52,53}, {51,52,53}, {51,52,53} ] : Array (Finset (Fin 54))).getD d.val ∅
def turnLabel (d : Fin 54) : ℕ := (#[ 0,0,1,1,2,2,2,3,3,4,4,4,5,5,6,6,7,7,7,8,8,9,9,9,10,10,11,11,12,12,12,13,13,14,14,14,15,15,15,16,16,16,17,17,17,18,18,18,19,19,19,20,20,20 ] : Array ℕ).getD d.val 0

def turnRepresentative (a : ℕ) : Fin 54 := (#[ 0,2,4,7,9,12,14,16,19,21,24,26,28,31,33,36,39,42,45,48,51 ] : Array (Fin 54)).getD a 0

def turnSteps (d : Fin 54) : ℕ := (#[ 0,1,0,1,0,2,1,0,1,0,2,1,0,1,0,1,0,2,1,0,1,0,2,1,0,1,0,1,0,2,1,0,1,0,2,1,0,2,1,0,2,1,0,2,1,0,2,1,0,2,1,0,2,1 ] : Array ℕ).getD d.val 0

lemma turn_label_invariant : ∀ d, turnLabel (sampleTurn d)=turnLabel d := by decide +kernel

lemma turn_paths : ∀ d, (sampleTurn^turnSteps d) d=turnRepresentative (turnLabel d) := by
  intro d
  fin_cases d <;> decide +kernel

lemma turn_label_membership : ∀ d e, turnLabel d=turnLabel e ↔ e∈turnOrbitTable d := by decide +kernel

lemma turn_orbit_table (d : Fin 54) : orbit sampleTurn d=turnOrbitTable d := by
  ext e
  rw [mem_orbit, sameCycle_iff_label sampleTurn turnLabel turnRepresentative turnSteps
    turn_label_invariant turn_paths, turn_label_membership]
lemma turn_sameCycle (d e : Fin 54) : sampleTurn.SameCycle d e ↔ e∈turnOrbitTable d := by
  rw [← mem_orbit, turn_orbit_table]
lemma turn_orbits : orbits sampleTurn = {{0,1},{2,3},{4,5,6},{7,8},{9,10,11},{12,13},{14,15},{16,17,18},{19,20},{21,22,23},{24,25},{26,27},{28,29,30},{31,32},{33,34,35},{36,37,38},{39,40,41},{42,43,44},{45,46,47},{48,49,50},{51,52,53}} := by
  unfold orbits
  rw [show orbit sampleTurn = turnOrbitTable from funext turn_orbit_table]
  decide +kernel

def faceOrbitTable : Fin 54 → Finset (Fin 54) := fun d => (#[ {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {1,3,6,34,36,39}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {1,3,6,34,36,39}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {5,8,11,37,44}, {1,3,6,34,36,39}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {5,8,11,37,44}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {10,13,15,18,42,47}, {5,8,11,37,44}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {10,13,15,18,42,47}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {10,13,15,18,42,47}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {17,20,23,45,50}, {10,13,15,18,42,47}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {17,20,23,45,50}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {22,25,27,30,48,53}, {17,20,23,45,50}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {22,25,27,30,48,53}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {22,25,27,30,48,53}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {29,32,35,41,51}, {22,25,27,30,48,53}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {29,32,35,41,51}, {0,2,4,7,9,12,14,16,19,21,24,26,28,31,33}, {1,3,6,34,36,39}, {29,32,35,41,51}, {1,3,6,34,36,39}, {5,8,11,37,44}, {38,40,43,46,49,52}, {1,3,6,34,36,39}, {38,40,43,46,49,52}, {29,32,35,41,51}, {10,13,15,18,42,47}, {38,40,43,46,49,52}, {5,8,11,37,44}, {17,20,23,45,50}, {38,40,43,46,49,52}, {10,13,15,18,42,47}, {22,25,27,30,48,53}, {38,40,43,46,49,52}, {17,20,23,45,50}, {29,32,35,41,51}, {38,40,43,46,49,52}, {22,25,27,30,48,53} ] : Array (Finset (Fin 54))).getD d.val ∅
def faceLabel (d : Fin 54) : ℕ := (#[ 0,1,0,1,0,2,1,0,2,0,3,2,0,3,0,3,0,4,3,0,4,0,5,4,0,5,0,5,0,6,5,0,6,0,1,6,1,2,7,1,7,6,3,7,2,4,7,3,5,7,4,6,7,5 ] : Array ℕ).getD d.val 0

def faceRepresentative (a : ℕ) : Fin 54 := (#[ 0,1,5,10,17,22,29,38 ] : Array (Fin 54)).getD a 0

def faceSteps (d : Fin 54) : ℕ := (#[ 0,0,14,1,13,0,2,12,1,11,0,2,10,1,9,2,8,0,3,7,1,6,0,2,5,1,4,2,3,0,3,2,1,1,5,2,3,4,0,4,5,3,5,1,3,4,2,4,5,3,3,4,4,4 ] : Array ℕ).getD d.val 0

lemma face_label_invariant : ∀ d, faceLabel (((sampleTurn * sampleFlip)) d)=faceLabel d := by decide +kernel

lemma face_paths : ∀ d, (((sampleTurn * sampleFlip))^faceSteps d) d=faceRepresentative (faceLabel d) := by
  intro d
  fin_cases d <;> decide +kernel

lemma face_label_membership : ∀ d e, faceLabel d=faceLabel e ↔ e∈faceOrbitTable d := by decide +kernel

lemma face_orbit_table (d : Fin 54) : orbit ((sampleTurn * sampleFlip)) d=faceOrbitTable d := by
  ext e
  rw [mem_orbit, sameCycle_iff_label ((sampleTurn * sampleFlip)) faceLabel faceRepresentative faceSteps
    face_label_invariant face_paths, face_label_membership]
lemma face_sameCycle (d e : Fin 54) : ((sampleTurn * sampleFlip)).SameCycle d e ↔ e∈faceOrbitTable d := by
  rw [← mem_orbit, face_orbit_table]
lemma face_orbits : orbits ((sampleTurn * sampleFlip)) = {{0,2,4,7,9,12,14,16,19,21,24,26,28,31,33},{1,3,6,34,36,39},{5,8,11,37,44},{10,13,15,18,42,47},{17,20,23,45,50},{22,25,27,30,48,53},{29,32,35,41,51},{38,40,43,46,49,52}} := by
  unfold orbits
  rw [show orbit (sampleTurn * sampleFlip) = faceOrbitTable from funext face_orbit_table]
  decide +kernel
lemma sample_outside : outside sample = faceOrbitTable 0 := by
  exact face_orbit_table 0

lemma sample_flip : ∀ d, sample.flip (sample.flip d) = d ∧ sample.flip d ≠ d := by decide +kernel
lemma sample_no_loop : ∀ d, ¬ sampleTurn.SameCycle d (sample.flip d) := by
  simp_rw [turn_sameCycle]
  decide +kernel
lemma sample_no_multiple : ∀ d e, sampleTurn.SameCycle d e →
    sampleTurn.SameCycle (sample.flip d) (sample.flip e) → d = e := by
  simp_rw [turn_sameCycle]
  decide +kernel
lemma sample_vertices : 3 ≤ (orbits sampleTurn).card := by
  simp only [inside, face, turn_orbits, face_orbits, sample_outside]
  decide +kernel
lemma sample_euler : (orbits sampleTurn).card + (orbits ((sampleTurn * sampleFlip))).card = sample.size / 2 + 2 := by
  simp only [inside, face, turn_orbits, face_orbits, sample_outside]
  decide +kernel
lemma sample_faces_simple : ∀ d e, ((sampleTurn * sampleFlip)).SameCycle d e → sampleTurn.SameCycle d e → d = e := by
  simp_rw [turn_sameCycle, face_sameCycle]
  decide +kernel
lemma sample_degrees : ∀ d, degree sample d = 3 ∨ (degree sample d = 2 ∧
    ∃ e ∈ outside sample, sampleTurn.SameCycle d e) := by
  simp only [degree, turn_orbit_table, sample_outside, turn_sameCycle]
  decide +kernel
lemma sample_inside : inside sample = {{1,34,39,36,6,3},{5,37,44,11,8},{10,42,47,18,15,13},{17,45,50,23,20},{22,48,53,30,27,25},{29,51,41,35,32},{38,40,52,49,46,43}} := by
  simp only [inside, face, turn_orbits, face_orbits, sample_outside]
  decide +kernel
lemma sample_face_sizes : ∀ F ∈ inside sample, F.card = 5 ∨ F.card = 6 := by
  rw [sample_inside]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  intro F h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
lemma sample_pentagons : ((inside sample).filter (fun F => F.card = 5)).card = 3 := by
  simp only [inside, face, turn_orbits, face_orbits, sample_outside]
  decide +kernel
lemma sample_rim : ∃ d ∈ outside sample, ∃ F ∈ inside sample, F.card = 5 ∧ sample.flip d ∈ F := by
  refine ⟨4, ?_, {5,37,44,11,8}, ?_, ?_, ?_⟩ <;> simp only [sample_inside, sample_outside] <;> decide +kernel
lemma sample_word : ∃ d ∈ outside sample, boundaryWord sample d = boundary 2 ∨
    boundaryWord sample d = (boundary 2).reverse := by
  refine ⟨0, ?_, Or.inl ?_⟩
  · simp only [sample_outside]; decide +kernel
  · simp only [boundaryWord, sample_outside, degree, turn_orbit_table]; decide +kernel

def sampleRoots : Fin 54 → Fin 54 := fun v => (#[2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 54)).getD v.val 0

def sampleRanks : Fin 54 → Fin 54 → ℕ := fun v d => ((#[#[0, 0, 0, 1, 2, 2, 1, 4, 3, 6, 6, 5, 8, 7, 10, 9, 10, 9, 10, 12, 11, 12, 11, 12, 13, 13, 11, 12, 10, 9, 10, 9, 10, 8, 7, 8, 3, 4, 4, 5, 6, 6, 6, 5, 6, 8, 7, 8, 9, 9, 10, 7, 8, 8], #[0, 0, 0, 1, 2, 2, 1, 4, 3, 6, 6, 5, 8, 7, 10, 9, 10, 9, 10, 12, 11, 12, 11, 12, 13, 13, 11, 12, 10, 9, 10, 9, 10, 8, 7, 8, 3, 4, 4, 5, 6, 6, 6, 5, 6, 8, 7, 8, 9, 9, 10, 7, 8, 8], #[0, 1, 0, 0, 9, 8, 9, 11, 10, 11, 10, 11, 13, 12, 14, 14, 13, 12, 13, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 7, 7, 6, 5, 5, 4, 9, 8, 9, 10, 10, 11, 8, 9, 9, 6, 7, 7], #[0, 1, 0, 0, 9, 8, 9, 11, 10, 11, 10, 11, 13, 12, 14, 14, 13, 12, 13, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 7, 7, 6, 5, 5, 4, 9, 8, 9, 10, 10, 11, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 0, 0, 0, 12, 13, 11, 10, 11, 13, 12, 14, 14, 13, 12, 13, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 7, 7, 6, 5, 5, 4, 9, 8, 9, 10, 10, 11, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 0, 0, 0, 12, 13, 11, 10, 11, 13, 12, 14, 14, 13, 12, 13, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 7, 7, 6, 5, 5, 4, 9, 8, 9, 10, 10, 11, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 0, 0, 0, 12, 13, 11, 10, 11, 13, 12, 14, 14, 13, 12, 13, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 7, 7, 6, 5, 5, 4, 9, 8, 9, 10, 10, 11, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 0, 0, 10, 9, 10, 12, 11, 13, 13, 12, 11, 12, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 10, 9, 10, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 0, 0, 10, 9, 10, 12, 11, 13, 13, 12, 11, 12, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 10, 9, 10, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 0, 0, 0, 15, 16, 13, 14, 12, 11, 12, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 10, 9, 10, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 0, 0, 0, 15, 16, 13, 14, 12, 11, 12, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 10, 9, 10, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 0, 0, 0, 15, 16, 13, 14, 12, 11, 12, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 10, 9, 10, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 0, 0, 13, 14, 12, 11, 12, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 10, 9, 10, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 0, 0, 13, 14, 12, 11, 12, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 10, 9, 10, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 0, 0, 12, 11, 12, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 10, 9, 10, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 0, 0, 12, 11, 12, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 10, 9, 10, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 0, 0, 0, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 10, 9, 10, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 0, 0, 0, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 10, 9, 10, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 0, 0, 0, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 10, 9, 10, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 0, 0, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 10, 9, 10, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 0, 0, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 10, 9, 10, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 14, 13, 0, 0, 0, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 10, 9, 10, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 14, 13, 0, 0, 0, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 10, 9, 10, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 14, 13, 0, 0, 0, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 10, 9, 10, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 12, 13, 11, 10, 11, 0, 0, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 10, 9, 10, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 12, 13, 11, 10, 11, 0, 0, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 10, 9, 10, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 12, 13, 11, 10, 11, 13, 12, 0, 0, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 10, 9, 10, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 12, 13, 11, 10, 11, 13, 12, 0, 0, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 10, 9, 10, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 12, 13, 11, 10, 11, 13, 12, 15, 14, 0, 0, 0, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 10, 9, 10, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 12, 13, 11, 10, 11, 13, 12, 15, 14, 0, 0, 0, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 10, 9, 10, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 12, 13, 11, 10, 11, 13, 12, 15, 14, 0, 0, 0, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 10, 9, 10, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 12, 13, 11, 10, 11, 12, 12, 10, 11, 9, 8, 9, 0, 0, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 10, 9, 10, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 12, 13, 11, 10, 11, 12, 12, 10, 11, 9, 8, 9, 0, 0, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 10, 9, 10, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 14, 13, 14, 13, 14, 15, 15, 13, 14, 12, 11, 12, 14, 13, 0, 0, 0, 5, 6, 6, 7, 8, 8, 8, 7, 8, 10, 9, 10, 11, 11, 12, 9, 10, 10], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 14, 13, 14, 13, 14, 15, 15, 13, 14, 12, 11, 12, 14, 13, 0, 0, 0, 5, 6, 6, 7, 8, 8, 8, 7, 8, 10, 9, 10, 11, 11, 12, 9, 10, 10], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 14, 13, 14, 13, 14, 15, 15, 13, 14, 12, 11, 12, 14, 13, 0, 0, 0, 5, 6, 6, 7, 8, 8, 8, 7, 8, 10, 9, 10, 11, 11, 12, 9, 10, 10], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 13, 12, 13, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 0, 0, 0, 5, 5, 4, 10, 10, 9, 10, 11, 11, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 13, 12, 13, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 0, 0, 0, 5, 5, 4, 10, 10, 9, 10, 11, 11, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 13, 12, 13, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 0, 0, 0, 5, 5, 4, 10, 10, 9, 10, 11, 11, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 14, 13, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 0, 0, 0, 8, 7, 8, 10, 9, 10, 10, 11, 11, 9, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 14, 13, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 0, 0, 0, 8, 7, 8, 10, 9, 10, 10, 11, 11, 9, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 14, 13, 12, 12, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 0, 0, 0, 8, 7, 8, 10, 9, 10, 10, 11, 11, 9, 9, 8], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 13, 12, 13, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 0, 0, 0, 10, 11, 11, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 13, 12, 13, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 0, 0, 0, 10, 11, 11, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 13, 12, 13, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 0, 0, 0, 10, 11, 11, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 14, 14, 13, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 0, 0, 0, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 14, 14, 13, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 0, 0, 0, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 14, 14, 13, 12, 13, 11, 10, 11, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 0, 0, 0, 8, 9, 9, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 14, 13, 12, 13, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 10, 9, 10, 0, 0, 0, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 14, 13, 12, 13, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 10, 9, 10, 0, 0, 0, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 14, 13, 12, 13, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 10, 9, 10, 0, 0, 0, 6, 7, 7], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 14, 13, 12, 13, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 10, 9, 10, 12, 11, 12, 0, 0, 0], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 14, 13, 12, 13, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 10, 9, 10, 12, 11, 12, 0, 0, 0], #[0, 1, 2, 1, 4, 4, 3, 6, 5, 8, 8, 7, 10, 9, 12, 11, 12, 11, 12, 14, 13, 12, 13, 13, 10, 11, 8, 9, 6, 7, 7, 4, 5, 2, 3, 3, 5, 6, 6, 5, 5, 4, 8, 7, 8, 10, 9, 10, 12, 11, 12, 0, 0, 0]] : Array (Array (ℕ))).getD v.val #[]).getD d.val 0

def sampleParents : Fin 54 → Fin 54 → Fin 54 := fun v d => ((#[#[0, 1, 2, 2, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 20, 16, 22, 50, 22, 27, 21, 30, 26, 29, 53, 29, 35, 31, 34, 41, 34, 5, 36, 36, 38, 39, 39, 43, 37, 43, 46, 42, 46, 52, 45, 49, 40, 51, 51], #[0, 1, 2, 2, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 20, 16, 22, 50, 22, 27, 21, 30, 26, 29, 53, 29, 35, 31, 34, 41, 34, 5, 36, 36, 38, 39, 39, 43, 37, 43, 46, 42, 46, 52, 45, 49, 40, 51, 51], #[0, 0, 2, 3, 5, 36, 5, 8, 4, 10, 44, 10, 13, 9, 18, 12, 17, 47, 17, 23, 19, 22, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 39, 41, 41, 34, 43, 37, 43, 49, 42, 46, 52, 48, 48, 40, 51, 51], #[0, 0, 2, 3, 5, 36, 5, 8, 4, 10, 44, 10, 13, 9, 18, 12, 17, 47, 17, 23, 19, 22, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 39, 41, 41, 34, 43, 37, 43, 49, 42, 46, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 4, 5, 6, 11, 7, 10, 44, 10, 13, 9, 18, 12, 17, 47, 17, 23, 19, 22, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 39, 41, 41, 34, 43, 37, 43, 49, 42, 46, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 4, 5, 6, 11, 7, 10, 44, 10, 13, 9, 18, 12, 17, 47, 17, 23, 19, 22, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 39, 41, 41, 34, 43, 37, 43, 49, 42, 46, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 4, 5, 6, 11, 7, 10, 44, 10, 13, 9, 18, 12, 17, 47, 17, 23, 19, 22, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 38, 38, 39, 41, 41, 34, 43, 37, 43, 49, 42, 46, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 7, 8, 10, 44, 10, 13, 9, 18, 12, 17, 47, 17, 23, 19, 22, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 49, 42, 46, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 7, 8, 10, 44, 10, 13, 9, 18, 12, 17, 47, 17, 23, 19, 22, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 49, 42, 46, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 9, 10, 11, 15, 12, 18, 14, 17, 47, 17, 23, 19, 22, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 49, 42, 46, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 9, 10, 11, 15, 12, 18, 14, 17, 47, 17, 23, 19, 22, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 49, 42, 46, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 9, 10, 11, 15, 12, 18, 14, 17, 47, 17, 23, 19, 22, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 49, 42, 46, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 12, 13, 18, 14, 17, 47, 17, 23, 19, 22, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 49, 42, 46, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 12, 13, 18, 14, 17, 47, 17, 23, 19, 22, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 49, 42, 46, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 14, 15, 17, 47, 17, 23, 19, 22, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 49, 42, 46, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 14, 15, 17, 47, 17, 23, 19, 22, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 49, 42, 46, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 16, 17, 18, 23, 19, 22, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 49, 42, 46, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 16, 17, 18, 23, 19, 22, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 49, 42, 46, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 16, 17, 18, 23, 19, 22, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 49, 42, 46, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 19, 20, 22, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 49, 42, 46, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 19, 20, 22, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 49, 42, 46, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 20, 16, 21, 22, 23, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 49, 42, 46, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 20, 16, 21, 22, 23, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 49, 42, 46, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 20, 16, 21, 22, 23, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 49, 42, 46, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 19, 22, 50, 22, 24, 25, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 49, 42, 46, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 19, 22, 50, 22, 24, 25, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 49, 42, 46, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 19, 22, 50, 22, 25, 21, 26, 27, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 49, 42, 46, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 19, 22, 50, 22, 25, 21, 26, 27, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 49, 42, 46, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 19, 22, 50, 22, 25, 21, 27, 24, 28, 29, 30, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 49, 42, 46, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 19, 22, 50, 22, 25, 21, 27, 24, 28, 29, 30, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 49, 42, 46, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 19, 22, 50, 22, 25, 21, 27, 24, 28, 29, 30, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 49, 42, 46, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 19, 22, 50, 22, 27, 21, 30, 26, 29, 53, 29, 31, 32, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 49, 42, 46, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 19, 22, 50, 22, 27, 21, 30, 26, 29, 53, 29, 31, 32, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 49, 42, 46, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 20, 16, 22, 50, 22, 27, 21, 30, 26, 29, 53, 29, 32, 28, 33, 34, 35, 5, 36, 36, 38, 39, 39, 43, 37, 43, 46, 42, 46, 52, 45, 49, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 20, 16, 22, 50, 22, 27, 21, 30, 26, 29, 53, 29, 32, 28, 33, 34, 35, 5, 36, 36, 38, 39, 39, 43, 37, 43, 46, 42, 46, 52, 45, 49, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 20, 16, 22, 50, 22, 27, 21, 30, 26, 29, 53, 29, 32, 28, 33, 34, 35, 5, 36, 36, 38, 39, 39, 43, 37, 43, 46, 42, 46, 52, 45, 49, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 19, 22, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 36, 37, 38, 41, 41, 34, 44, 44, 10, 49, 45, 45, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 19, 22, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 36, 37, 38, 41, 41, 34, 44, 44, 10, 49, 45, 45, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 19, 22, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 36, 37, 38, 41, 41, 34, 44, 44, 10, 49, 45, 45, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 16, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 36, 39, 40, 41, 43, 37, 43, 46, 42, 46, 52, 48, 48, 53, 53, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 16, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 36, 39, 40, 41, 43, 37, 43, 46, 42, 46, 52, 48, 48, 53, 53, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 16, 25, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 36, 39, 40, 41, 43, 37, 43, 46, 42, 46, 52, 48, 48, 53, 53, 29], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 19, 22, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 42, 43, 44, 49, 45, 45, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 19, 22, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 42, 43, 44, 49, 45, 45, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 19, 22, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 42, 43, 44, 49, 45, 45, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 20, 18, 14, 23, 19, 22, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 45, 46, 47, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 20, 18, 14, 23, 19, 22, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 45, 46, 47, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 20, 18, 14, 23, 19, 22, 50, 22, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 45, 46, 47, 52, 48, 48, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 16, 25, 21, 21, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 46, 42, 46, 48, 49, 50, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 16, 25, 21, 21, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 46, 42, 46, 48, 49, 50, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 16, 25, 21, 21, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 46, 42, 46, 48, 49, 50, 40, 51, 51], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 16, 25, 21, 21, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 46, 42, 46, 49, 45, 49, 51, 52, 53], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 16, 25, 21, 21, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 46, 42, 46, 49, 45, 49, 51, 52, 53], #[0, 0, 3, 0, 6, 6, 2, 8, 4, 11, 11, 7, 13, 9, 15, 12, 17, 47, 17, 23, 16, 25, 21, 21, 27, 24, 30, 26, 32, 28, 28, 35, 31, 1, 33, 33, 5, 36, 39, 41, 41, 34, 43, 37, 43, 46, 42, 46, 49, 45, 49, 51, 52, 53]] : Array (Array (Fin 54))).getD v.val #[]).getD d.val 0

lemma sample_rank_zero : ∀ v d, ¬ sampleTurn.SameCycle v d →
    sampleRanks v d = 0 → d = sampleRoots v := by
  simp_rw [turn_sameCycle]
  decide +kernel
lemma sample_rank_step : ∀ v d, ¬ sampleTurn.SameCycle v d →
    sampleRanks v d ≠ 0 →
    ¬ sampleTurn.SameCycle v (sampleParents v d) ∧
    sampleRanks v (sampleParents v d) < sampleRanks v d ∧
    avoiding sample v d (sampleParents v d) ∧
    avoiding sample v (sampleParents v d) d := by
  intro v
  fin_cases v <;> unfold avoiding adjacent <;> simp_rw [turn_sameCycle] <;> decide +kernel
lemma sample_two_connected : ∀ v d e, ¬ sampleTurn.SameCycle v d →
    ¬ sampleTurn.SameCycle v e → Relation.ReflTransGen (avoiding sample v) d e := by
  intro v d e hd he
  have h := reach_of_rank (avoiding sample v) (fun x => ¬ sampleTurn.SameCycle v x)
    (sampleRoots v) (sampleRanks v) (sampleParents v)
    (sample_rank_zero v) (sample_rank_step v)
  exact (h d hd).1.trans (h e he).2
lemma sample_spare_vertex : ∀ d e, ∃ v : Fin sample.size,
    ¬ sampleTurn.SameCycle v d ∧ ¬ sampleTurn.SameCycle v e := by
  simp_rw [turn_sameCycle]
  decide +kernel
lemma sample_connected : ∀ d e, Relation.ReflTransGen (adjacent sample) d e := by
  intro d e
  obtain ⟨v,hd,he⟩ := sample_spare_vertex d e
  have h := sample_two_connected v d e hd he
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact (ih hs.1).tail hs.2.2

end OMA.S_oeis_a197988.Two2
end

/-! Two2 -/
section
namespace OMA.S_oeis_a197988.Two2
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
lemma sample_isPatch : IsPatch (boundary 2) sample := by
  exact ⟨sample_flip, sample_no_loop, sample_no_multiple, sample_connected,
    sample_vertices, sample_two_connected, sample_euler,
    sample_faces_simple, sample_degrees, sample_face_sizes, sample_pentagons,
    sample_rim, sample_word⟩


end OMA.S_oeis_a197988.Two2
end

/-! SmallCounts -/
section

namespace OMA.S_oeis_a197988
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

lemma two0_pentagonEdges : pentagonEdgeCount Two0.sample=2 := by
  unfold pentagonEdgeCount
  change (Finset.univ.filter (fun d => (orbit (Two0.sampleTurn*Two0.sampleFlip) d).card=5 ∧
    (orbit (Two0.sampleTurn*Two0.sampleFlip) (Two0.sampleFlip d)).card=5)).card=2
  simp_rw [Two0.face_orbit_table]
  decide +kernel

lemma two2_pentagonEdges : pentagonEdgeCount Two2.sample=0 := by
  unfold pentagonEdgeCount
  change (Finset.univ.filter (fun d => (orbit (Two2.sampleTurn*Two2.sampleFlip) d).card=5 ∧
    (orbit (Two2.sampleTurn*Two2.sampleFlip) (Two2.sampleFlip d)).card=5)).card=0
  simp_rw [Two2.face_orbit_table]
  decide +kernel

def threeTwoClasses : Fin 3 → Classes (boundary 2) :=
  ![Quot.mk _ ⟨Two0.sample,Two0.sample_isPatch⟩,
    Quot.mk _ ⟨Two1.sample,Two1.sample_isPatch⟩,
    Quot.mk _ ⟨Two2.sample,Two2.sample_isPatch⟩]

lemma threeTwoClasses_injective : Function.Injective threeTwoClasses := by
  have h01 : threeTwoClasses 0≠threeTwoClasses 1 := by
    intro h
    have hh := congrArg (classSize (boundary 2)) h
    change (54:ℕ)=48 at hh
    omega
  have h12 : threeTwoClasses 1≠threeTwoClasses 2 := by
    intro h
    have hh := congrArg (classSize (boundary 2)) h
    change (48:ℕ)=54 at hh
    omega
  have h02 : threeTwoClasses 0≠threeTwoClasses 2 := by
    intro h
    have hh := congrArg (classPentagonEdgeCount (boundary 2)) h
    change pentagonEdgeCount Two0.sample=pentagonEdgeCount Two2.sample at hh
    rw [two0_pentagonEdges,two2_pentagonEdges] at hh
    omega
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    first
    | rfl
    | exact False.elim (h01 hab)
    | exact False.elim (h01 hab.symm)
    | exact False.elim (h12 hab)
    | exact False.elim (h12 hab.symm)
    | exact False.elim (h02 hab)
    | exact False.elim (h02 hab.symm)

lemma three_le_card_classes_two [Finite (Classes (boundary 2))] :
    3≤Nat.card (Classes (boundary 2)) := by
  simpa using Nat.card_le_card_of_injective threeTwoClasses threeTwoClasses_injective

end OMA.S_oeis_a197988
end

/-! CubeModel -/
section

namespace OMA.S_oeis_a197988

def residueLine (n t : ℕ) : ℕ := ∑ c ∈ Finset.range n, if (t+c)%3=1 then 1 else 0
def residuePlane (n t : ℕ) : ℕ := ∑ b ∈ Finset.range n, residueLine n (t+b)
def excludedCube (n : ℕ) : ℕ := ∑ a ∈ Finset.range n, residuePlane n a

lemma residue_three (t : ℕ) : residueLine 3 t=1 := by
  have ht : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
  rcases ht with ht | ht | ht <;>
    norm_num [residueLine,Finset.sum_range_succ,Nat.add_mod,ht] <;> decide

lemma residueLine_add_three (n t : ℕ) : residueLine (n+3) t=residueLine n t+1 := by
  unfold residueLine
  rw [Finset.sum_range_add]
  congr 1
  simpa only [residueLine,Nat.add_assoc] using residue_three (t+n)

lemma three_residueLines (n t : ℕ) : (∑ b ∈ Finset.range 3, residueLine n (t+b))=n := by
  unfold residueLine
  rw [Finset.sum_comm]
  have hh (c) : (∑ b ∈ Finset.range 3, if (t+b+c)%3=1 then 1 else 0)=1 := by
    simpa only [residueLine,Nat.add_right_comm] using residue_three (t+c)
  simp_rw [hh]
  simp

lemma residuePlane_add_three (n t : ℕ) : residuePlane (n+3) t=residuePlane n t+2*n+3 := by
  unfold residuePlane
  rw [Finset.sum_range_add]
  simp_rw [residueLine_add_three]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  have hh : (∑ b ∈ Finset.range 3, residueLine n (t+(n+b)))=n := by
    simpa only [Nat.add_assoc] using three_residueLines n (t+n)
  rw [hh]
  simp
  omega

lemma three_residuePlanes (n t : ℕ) : (∑ a ∈ Finset.range 3, residuePlane n (t+a))=n^2 := by
  unfold residuePlane
  rw [Finset.sum_comm]
  have hh (b) : (∑ a ∈ Finset.range 3, residueLine n (t+a+b))=n := by
    simpa only [Nat.add_right_comm] using three_residueLines n (t+b)
  simp_rw [hh]
  simp [pow_two]

lemma excludedCube_add_three (n : ℕ) :
    excludedCube (n+3)=excludedCube n+3*n^2+9*n+9 := by
  unfold excludedCube
  rw [Finset.sum_range_add]
  simp_rw [residuePlane_add_three]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_add_distrib,Finset.sum_add_distrib,three_residuePlanes]
  simp
  ring

lemma markedCount_add_three (n : ℕ) :
    markedCount (n+3)=markedCount n+6*n^2+18*n+18 := by
  unfold markedCount
  have he : 2*(n+3)^3+1=(2*n^3+1)+3*(6*n^2+18*n+18) := by ring
  rw [he,Nat.add_mul_div_left]
  · omega
  · omega

lemma excludedCube_add_markedCount (n : ℕ) : excludedCube n+markedCount n=n^3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<3
    · interval_cases n <;> norm_num [excludedCube,residuePlane,residueLine,markedCount,Finset.sum_range_succ] <;> decide
    · obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3,by omega⟩
      have hh := ih k (by omega)
      rw [excludedCube_add_three,markedCount_add_three]
      nlinarith [hh]

def cubeBox (n : ℕ) : Finset (ℕ×ℕ×ℕ) :=
  (Finset.range n) ×ˢ ((Finset.range n) ×ˢ (Finset.range n))

def cubeModel (n : ℕ) : Finset (ℕ×ℕ×ℕ) :=
  (cubeBox n).filter (fun t => (t.1+t.2.1+t.2.2)%3≠1)

lemma card_excludedCube (n : ℕ) :
    ((cubeBox n).filter (fun t => (t.1+t.2.1+t.2.2)%3=1)).card=excludedCube n := by
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  unfold cubeBox excludedCube residuePlane residueLine
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_product]

lemma card_cubeModel (n : ℕ) : (cubeModel n).card=markedCount n := by
  have hh := Finset.card_filter_add_card_filter_not (s:=cubeBox n)
    (p:=fun t => (t.1+t.2.1+t.2.2)%3=1)
  rw [card_excludedCube] at hh
  change excludedCube n+(cubeModel n).card=(cubeBox n).card at hh
  have hc : (cubeBox n).card=n^3 := by simp [cubeBox,pow_succ,Nat.mul_assoc]
  have hm := excludedCube_add_markedCount n
  omega

def cubeRotation (t : ℕ×ℕ×ℕ) : ℕ×ℕ×ℕ := (t.2.1,t.2.2,t.1)

lemma cubeRotation_mem {n : ℕ} {t : ℕ×ℕ×ℕ} (ht : t ∈ cubeModel n) :
    cubeRotation t ∈ cubeModel n := by
  rcases t with ⟨a,b,c⟩
  simp only [cubeModel,cubeBox,Finset.mem_filter,Finset.mem_product,Finset.mem_range,cubeRotation] at ht ⊢
  obtain ⟨⟨ha,hb,hc⟩,hs⟩ := ht
  refine ⟨⟨hb,hc,ha⟩,?_⟩
  simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hs

lemma cubeRotation_cube (t : ℕ×ℕ×ℕ) : cubeRotation (cubeRotation (cubeRotation t))=t := by
  rcases t with ⟨a,b,c⟩
  rfl

lemma card_cubeRotation_fixed (n : ℕ) :
    ((cubeModel n).filter (fun t => cubeRotation t=t)).card=n := by
  symm
  calc
    n = (Finset.range n).card := by simp
    _ = ((cubeModel n).filter (fun t => cubeRotation t=t)).card := by
      apply Finset.card_nbij (fun a => (a,a,a))
      · intro a ha
        apply Finset.mem_filter.mpr
        refine ⟨?_,rfl⟩
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_product.mpr ⟨ha,Finset.mem_product.mpr ⟨ha,ha⟩⟩,?_⟩
        change (a+a+a)%3≠1
        omega
      · intro a _ b _ hab
        exact congrArg Prod.fst hab
      · rintro ⟨a,b,c⟩ ht
        obtain ⟨ht,hfix⟩ := Finset.mem_filter.mp ht
        obtain ⟨hbounds,_⟩ := Finset.mem_filter.mp ht
        have ha := (Finset.mem_product.mp hbounds).1
        simp only [cubeRotation,Prod.mk.injEq] at hfix
        obtain ⟨hba,hcb,hac⟩ := hfix
        exact ⟨a,ha,by subst b; subst c; rfl⟩

lemma cube_naive_reflection_three :
    ((cubeModel 3).filter (fun t => (t.1,t.2.2,t.2.1)=t)).card=6 := by decide

lemma true_reflection_formula_three : reflectionCount 3=2 := by decide

end OMA.S_oeis_a197988
end

/-! Reflections -/
section

namespace OMA.S_oeis_a197988

structure RimReverseIsomorphism (M N : MapData) where
  equiv : Fin M.size ≃ Fin N.size
  flip_eq : ∀ d, equiv (M.flip d)=N.flip (equiv d)
  turn_eq : ∀ d, equiv (M.turn d)=N.turn.symm (equiv d)
  root_cycle : (face N).SameCycle (N.flip (equiv M.root)) N.root

namespace RimReverseIsomorphism
variable {M N : MapData} (f : RimReverseIsomorphism M N)

lemma preserves_degree (d : Fin M.size) : degree M d=degree N (f.equiv d) := by
  have hh := orbit_card_transport M.turn N.turn.symm f.equiv f.turn_eq d
  rw [orbit_inverse] at hh
  exact hh

lemma conjugates_face {word : List ℕ} (hN : IsPatch word N) (d : Fin M.size) :
    N.flip (f.equiv (face M d))=(face N).symm (N.flip (f.equiv d)) := by
  change N.flip (f.equiv (M.turn (M.flip d)))=N.flip.symm (N.turn.symm (N.flip (f.equiv d)))
  rw [f.turn_eq,f.flip_eq,flip_inverse hN]

lemma maps_outside {word : List ℕ} (hN : IsPatch word N)
    {d : Fin M.size} (hd : d ∈ outside M) : N.flip (f.equiv d) ∈ outside N := by
  have hh := map_perm_sameCycle (face M) (face N).symm (fun d => N.flip (f.equiv d))
    (f.conjugates_face hN) ((mem_orbit _ _ _).1 hd)
  have hh' : (face N).SameCycle (N.flip (f.equiv M.root)) (N.flip (f.equiv d)) :=
    Equiv.Perm.sameCycle_inv.mp hh
  exact (mem_orbit _ _ _).2 (f.root_cycle.symm.trans hh')

lemma maps_breaks {word : List ℕ} (hN : IsPatch word N)
    {d : Fin M.size} (hd : d ∈ breaks M) : N.flip (f.equiv d) ∈ breaks N := by
  obtain ⟨ho,h2,hnext⟩ := Finset.mem_filter.mp hd
  apply Finset.mem_filter.mpr
  refine ⟨f.maps_outside hN ho,?_,?_⟩
  · have hh := f.preserves_degree (face M d)
    have he : f.equiv (face M d)=N.turn.symm (N.flip (f.equiv d)) := by
      simp only [face,Equiv.Perm.mul_apply,f.turn_eq,f.flip_eq]
    rw [he] at hh
    have hdg := degree_sameCycle ((Equiv.Perm.SameCycle.refl N.turn (N.flip (f.equiv d))).symm_apply_right)
    omega
  · have he : face N (N.flip (f.equiv d))=N.turn (f.equiv d) := by
      simp only [face,Equiv.Perm.mul_apply,(hN.1 (f.equiv d)).1]
    rw [he]
    have hdg := degree_sameCycle ((Equiv.Perm.SameCycle.refl N.turn (f.equiv d)).apply_right)
    have hh := f.preserves_degree d
    omega

lemma ext {word : List ℕ} (hM : IsPatch word M)
    (g : RimReverseIsomorphism M N) (d : Fin M.size) (hd : f.equiv d=g.equiv d) : f=g := by
  let K : MapData := ⟨N.size,N.flip,N.turn.symm,N.root⟩
  have he := connected_maps_equal (N:=K) hM.2.2.2.1 f.equiv g.equiv
    f.turn_eq g.turn_eq f.flip_eq g.flip_eq d hd
  have hh : f.equiv=g.equiv := Equiv.ext (congrFun he)
  cases f
  cases g
  cases hh
  rfl

end RimReverseIsomorphism

lemma rim_reverse_count_le_three {n : ℕ} {M N : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (hN : IsPatch (boundary n) N) :
    Nat.card (RimReverseIsomorphism M N) ≤ 3 := by
  have hcM := card_breaks hn hM
  have hcN := card_breaks hn hN
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0<(breaks M).card by omega)
  let f : RimReverseIsomorphism M N → {e // e ∈ breaks N} :=
    fun g => ⟨N.flip (g.equiv d),g.maps_breaks hN hd⟩
  have hi : Function.Injective f := by
    intro g h he
    exact g.ext hM h d (N.flip.injective (congrArg Subtype.val he))
  have hh := Nat.card_le_card_of_injective f hi
  simpa [Nat.card_eq_fintype_card,hcN] using hh

lemma finite_rim_direct {word : List ℕ} {M N : MapData} (hM : IsPatch word M) :
    Finite (RimDirectIsomorphism M N) := by
  apply Finite.of_injective (fun f : RimDirectIsomorphism M N => f.equiv M.root)
  intro f g h
  exact f.ext hM g M.root h

lemma finite_rim_reverse {word : List ℕ} {M N : MapData} (hM : IsPatch word M) :
    Finite (RimReverseIsomorphism M N) := by
  apply Finite.of_injective (fun f : RimReverseIsomorphism M N => f.equiv M.root)
  intro f g h
  exact f.ext hM g M.root h

lemma signed_isomorphism_count_le_six {n : ℕ} {M N : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (hN : IsPatch (boundary n) N) :
    Nat.card (RimDirectIsomorphism M N ⊕ RimReverseIsomorphism M N) ≤ 6 := by
  let := finite_rim_direct hM (N:=N)
  let := finite_rim_reverse hM (N:=N)
  rw [Nat.card_sum]
  have hd := rim_direct_count_le_three hn hM hN
  have hr := rim_reverse_count_le_three hn hM hN
  omega

lemma isomorphic_iff_signed {M N : MapData} :
    Isomorphic M N ↔ Nonempty (RimDirectIsomorphism M N ⊕ RimReverseIsomorphism M N) := by
  constructor
  · rintro ⟨e,hf,⟨ht,hr⟩|⟨ht,hr⟩⟩
    · exact ⟨Sum.inl ⟨⟨e,hf,ht⟩,hr⟩⟩
    · exact ⟨Sum.inr ⟨e,hf,ht,hr⟩⟩
  · rintro ⟨f|f⟩
    · exact ⟨f.equiv,f.flip_eq,Or.inl ⟨f.turn_eq,f.root_cycle⟩⟩
    · exact ⟨f.equiv,f.flip_eq,Or.inr ⟨f.turn_eq,f.root_cycle⟩⟩

end OMA.S_oeis_a197988
end

/-! ReflectionSquare -/
section

namespace OMA.S_oeis_a197988

lemma reversing_square_at {A : Type*} [Finite A] (p : Equiv.Perm A) (f : A → A)
    (h : ∀ a, f (p a)=p.symm (f a)) {a : A} (ha : p.SameCycle a (f a)) :
    f (f a)=a := by
  obtain ⟨j,hj⟩ := ha.exists_nat_pow_eq
  rw [← hj,map_perm_pow p p.symm f h]
  rw [← hj]
  change (p⁻¹^j) ((p^j) a)=a
  rw [← Equiv.Perm.mul_apply,inv_pow,inv_mul_cancel]
  rfl

lemma rim_reverse_square {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    (f : RimReverseIsomorphism M M) (d : Fin M.size) : f.equiv (f.equiv d)=d := by
  have hr := reversing_square_at (face M) (fun a => M.flip (f.equiv a))
    (f.conjugates_face hM) f.root_cycle.symm
  have hroot : f.equiv (f.equiv M.root)=M.root := by
    simpa only [f.flip_eq,(hM.1 _).1] using hr
  have ht (a) : f.equiv (M.turn.symm a)=M.turn (f.equiv a) := by
    have hh := f.turn_eq (M.turn.symm a)
    rw [M.turn.apply_symm_apply] at hh
    simpa only [M.turn.apply_symm_apply] using (congrArg M.turn hh).symm
  have he := connected_maps_equal hM.2.2.2.1
    (fun a => f.equiv (f.equiv a)) (fun a => a)
    (fun a => by rw [f.turn_eq,ht]) (fun _ => rfl)
    (fun a => by rw [f.flip_eq,f.flip_eq]) (fun _ => rfl)
    M.root hroot
  exact congrFun he d

lemma exists_degree_three {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) : ∃ d : Fin M.size, degree M d=3 := by
  have hb : 3 ∈ boundary n := by
    cases n with
    | zero => omega
    | succ k => simp [boundary,side,List.replicate_succ]
  obtain ⟨d,_,hd⟩ := hM.2.2.2.2.2.2.2.2.2.2.2.2
  have hh : 3 ∈ boundaryWord M d := by
    rcases hd with hd | hd
    · rw [hd]; exact hb
    · rw [hd]; exact List.mem_reverse.mpr hb
  obtain ⟨j,_,hj⟩ := List.mem_map.mp hh
  exact ⟨(face M^j) d,hj⟩

lemma rim_reverse_not_direct {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (f : RimReverseIsomorphism M M) :
    ¬ (∀ d, f.equiv (M.turn d)=M.turn (f.equiv d)) := by
  intro hh
  obtain ⟨d,hd⟩ := exists_degree_three hn hM
  have hg := f.preserves_degree d
  have he := (hh d).symm.trans (f.turn_eq d)
  exact degree_three_inverse_ne (hg.symm.trans hd) he

end OMA.S_oeis_a197988
end

/-! ReflectionPentagons -/
section

namespace OMA.S_oeis_a197988

lemma involutive_card_three_fixed {A : Type*} [Fintype A] (hc : Fintype.card A=3)
    (p : Equiv.Perm A) (hi : Function.Involutive p) : ∃ a, p a=a := by
  by_contra! hf
  have h3 := fixedPointFree_perm_card_three hc p hf
  have h2 : p^2=1 := by ext a; exact hi a
  have he : p=1 := by
    calc
      p = p^3 := by rw [show (3:ℕ)=2+1 by rfl,pow_succ,h2,one_mul]
      _ = 1 := h3
  have hpos : 0<Fintype.card A := by omega
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp hpos
  exact hf a (by rw [he]; rfl)

namespace RimReverseIsomorphism
variable {M : MapData} {word : List ℕ} (f : RimReverseIsomorphism M M) (hM : IsPatch word M)

def onFaces : Equiv.Perm (Fin M.size) := f.equiv.trans M.flip

include hM

lemma onFaces_involutive : Function.Involutive f.onFaces := by
  intro d
  change M.flip (f.equiv (M.flip (f.equiv d)))=d
  rw [f.flip_eq,(hM.1 _).1,rim_reverse_square hM]

lemma onFaces_image_orbit (d : Fin M.size) :
    (orbit (face M) d).image f.onFaces=orbit (face M) (f.onFaces d) := by
  ext e
  simp only [Finset.mem_image,mem_orbit]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact Equiv.Perm.sameCycle_inv.mp (map_perm_sameCycle (face M) (face M).symm
      f.onFaces (f.conjugates_face hM) ha)
  · intro he
    refine ⟨f.onFaces e,?_,f.onFaces_involutive hM e⟩
    have hh := Equiv.Perm.sameCycle_inv.mp (map_perm_sameCycle (face M) (face M).symm
      f.onFaces (f.conjugates_face hM) he)
    change (face M).SameCycle (f.onFaces (f.onFaces d)) (f.onFaces e) at hh
    rw [f.onFaces_involutive hM] at hh
    exact hh

lemma onFaces_maps_inside {F : Finset (Fin M.size)} (hF : F ∈ inside M) :
    F.image f.onFaces ∈ inside M := by
  obtain ⟨hne,hF⟩ := Finset.mem_erase.mp hF
  obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hF
  rw [f.onFaces_image_orbit hM]
  apply Finset.mem_erase.mpr
  refine ⟨?_,orbit_mem_orbits _ _⟩
  intro he
  have hd : f.onFaces d ∈ outside M := he ▸ mem_own_orbit _ _
  have hh := f.maps_outside hM hd
  change f.onFaces (f.onFaces d) ∈ outside M at hh
  rw [f.onFaces_involutive hM] at hh
  exact hne (orbit_eq_of_mem (face M) M.root d hh)

end RimReverseIsomorphism

lemma reflection_fixed_pentagon {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    (f : RimReverseIsomorphism M M) :
    ∃ F ∈ inside M, F.card=5 ∧ F.image f.onFaces=F := by
  classical
  let S := (inside M).filter (fun F => F.card=5)
  let A := {F // F ∈ S}
  let g : A → A := fun F => ⟨F.val.image f.onFaces,Finset.mem_filter.mpr
    ⟨f.onFaces_maps_inside hM (Finset.mem_filter.mp F.property).1,
      (Finset.card_image_of_injective F.val f.onFaces.injective).trans (Finset.mem_filter.mp F.property).2⟩⟩
  have hg : Function.Involutive g := by
    intro F
    apply Subtype.ext
    change (F.val.image f.onFaces).image f.onFaces=F.val
    rw [Finset.image_image]
    have he : (f.onFaces ∘ f.onFaces)=id := funext (f.onFaces_involutive hM)
    rw [he]
    exact Finset.image_id
  let p : Equiv.Perm A := Equiv.ofBijective g hg.bijective
  have hc : Fintype.card A=3 := by
    change Fintype.card S=3
    rw [Fintype.card_coe]
    exact hM.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨F,hF⟩ := involutive_card_three_fixed hc p hg
  exact ⟨F.val,(Finset.mem_filter.mp F.property).1,(Finset.mem_filter.mp F.property).2,
    congrArg Subtype.val hF⟩

end OMA.S_oeis_a197988
end

/-! ReflectionAxis -/
section

namespace OMA.S_oeis_a197988

lemma reversing_boundary_fixed_unique {n : ℕ} {M : MapData}
    (hM : IsPatch (boundary n) M) (f : RimReverseIsomorphism M M)
    {a b : Fin M.size} (ha : a ∈ outside M) (hb : b ∈ outside M)
    (hfa : f.onFaces a=a) (hfb : f.onFaces b=b) : a=b := by
  have hc := BoundaryAudit.isCycleOn_orbit (face M) M.root
  obtain ⟨j,hj,hjb⟩ := hc.exists_pow_eq ha hb
  have hh : (face M^j) a=((face M).symm^j) a := by
    calc
      (face M^j) a = b := hjb
      _ = f.onFaces b := hfb.symm
      _ = f.onFaces ((face M^j) a) := congrArg f.onFaces hjb.symm
      _ = ((face M).symm^j) (f.onFaces a) :=
        map_perm_pow _ _ _ (f.conjugates_face hM) _ _
      _ = ((face M).symm^j) a := by rw [hfa]
  have h2 : (face M^(2*j)) a=a := by
    have he := congrArg (fun d => (face M^j) d) hh
    change (face M^j) ((face M^j) a)=(face M^j) (((face M)⁻¹^j) a) at he
    rw [← Equiv.Perm.mul_apply,← pow_add,← Equiv.Perm.mul_apply,inv_pow,mul_inv_cancel] at he
    simpa only [two_mul,Equiv.Perm.one_apply] using he
  have hdiv := (hc.pow_apply_eq ha).1 h2
  change (outside M).card ∣ 2*j at hdiv
  change j < (outside M).card at hj
  rw [outside_card hM] at hdiv hj
  have hcop : (6*n+3).Coprime 2 := Nat.coprime_two_right.mpr ⟨3*n+1,by omega⟩
  have hd : 6*n+3 ∣ j := hcop.dvd_of_dvd_mul_left hdiv
  have hz : j=0 := Nat.eq_zero_of_dvd_of_lt hd hj
  simpa [hz] using hjb

lemma reflection_unique_axis {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) (f : RimReverseIsomorphism M M) :
    ∃! d : {d // d ∈ breaks M}, f.onFaces d.val=d.val := by
  classical
  let A := {d // d ∈ breaks M}
  let g : A → A := fun d => ⟨f.onFaces d.val,f.maps_breaks hM d.property⟩
  have hg : Function.Involutive g := by
    intro d
    apply Subtype.ext
    exact f.onFaces_involutive hM d.val
  let p : Equiv.Perm A := Equiv.ofBijective g hg.bijective
  have hc : Fintype.card A=3 := by simpa [A] using card_breaks hn hM
  obtain ⟨d,hd⟩ := involutive_card_three_fixed hc p hg
  refine ⟨d,congrArg Subtype.val hd,?_⟩
  intro e he
  apply Subtype.ext
  exact reversing_boundary_fixed_unique hM f (Finset.mem_filter.mp e.property).1
    (Finset.mem_filter.mp d.property).1 he (congrArg Subtype.val hd)

end OMA.S_oeis_a197988
end

/-! InteriorCounts -/
section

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
end

/-! ReflectionStrips -/
section

namespace OMA.S_oeis_a197988
set_option maxHeartbeats 2000000

def reflectionPairs (n h : ℕ) : Finset ℕ :=
  (Finset.range (n+h+1)).filter fun y =>
    2*y+1≤n+h ∧ y+(n-h)≤n+h ∧ n+h+1≤2*y+2*(n-h)

lemma reflectionPairs_early {n h : ℕ} (hh : h<n) (he : 3*h<n) :
    (reflectionPairs n h).card=2*h+1 := by
  have hs : reflectionPairs n h=Finset.range (2*h+1) := by
    ext y
    simp only [reflectionPairs,Finset.mem_filter,Finset.mem_range]
    omega
  rw [hs,Finset.card_range]

lemma reflectionPairs_late {n h : ℕ} (hh : h<n) (he : n≤3*h) :
    (reflectionPairs n h).card=n-h-(if (n+h)%2=0 then 1 else 0) := by
  have hs : reflectionPairs n h=Finset.Icc ((3*h-n+2)/2) ((n+h-1)/2) := by
    ext y
    simp only [reflectionPairs,Finset.mem_filter,Finset.mem_range,Finset.mem_Icc]
    omega
  rw [hs,Nat.card_Icc]
  split_ifs <;> omega

def firstReflectionCount (n h : ℕ) : ℕ := (reflectionPairs n h).card+
  if (n+h)%2=0 then
    2*min ((n+h)/2) (n-h-1)+(if n-h≤(n+h)/2 then 1 else 0)
  else 0

lemma firstReflectionCount_early {n h : ℕ} (hh : h<n) (he : 3*h<n) :
    firstReflectionCount n h=2*h+1+(if (n+h)%2=0 then n+h else 0) := by
  unfold firstReflectionCount
  rw [reflectionPairs_early hh he]
  split_ifs with hp hbound <;> (try simp_all only [min_def]) <;> (try split_ifs) <;> omega

lemma firstReflectionCount_late {n h : ℕ} (hh : h<n) (he : n≤3*h) :
    firstReflectionCount n h=n-h+(if (n+h)%2=0 then 2*(n-h-1) else 0) := by
  unfold firstReflectionCount
  rw [reflectionPairs_late hh he]
  split_ifs with hp hbound <;> (try simp_all only [min_def]) <;> (try split_ifs) <;> omega

def allReflectionStrips (n : ℕ) : ℕ := ∑ h ∈ Finset.range n, firstReflectionCount n h

lemma sum_odds_range (k : ℕ) : (∑ h ∈ Finset.range k, (2*h+1))=k^2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ,ih]; ring

lemma even_prefix_sum (m : ℕ) :
    (∑ i ∈ Finset.range m, if i%2=0 then i else 0)=((m-1)/2)*((m-1)/2+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih]
    by_cases hm : m=0
    · subst m; simp
    · split_ifs with hp
      · have he : m=2*(m/2) := by omega
        have ho : (m-1)/2=m/2-1 := by omega
        have hb : 1 ≤ m/2 := by omega
        simp only [Nat.add_sub_cancel]
        rw [ho]
        nlinarith [Nat.sub_add_cancel hb]
      · have ho : (m-1)/2=m/2 := by omega
        simp only [Nat.add_sub_cancel,ho,Nat.add_zero]

lemma descending_sum (m : ℕ) : 2*(∑ h ∈ Finset.range m, (m-h))=m*(m+1) := by
  have he : (∑ h ∈ Finset.range m, (m-h))=(∑ h ∈ Finset.range m, (h+1)) := by
    rw [← Finset.sum_range_reflect (fun h => h+1)]
    apply Finset.sum_congr rfl
    intro h hh
    have ht := Finset.mem_range.mp hh
    omega
  rw [he]
  clear he
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ]; nlinarith

lemma even_descending_sum (m : ℕ) :
    (∑ h ∈ Finset.range m, if (m-h)%2=0 then 2*(m-h-1) else 0)=2*(m/2)^2 := by
  have he : (∑ h ∈ Finset.range m, if (m-h)%2=0 then 2*(m-h-1) else 0)=
      (∑ h ∈ Finset.range m, if (h+1)%2=0 then 2*h else 0) := by
    rw [← Finset.sum_range_reflect (fun h => if (h+1)%2=0 then 2*h else 0)]
    apply Finset.sum_congr rfl
    intro h hh
    have ht := Finset.mem_range.mp hh
    have h1 : m-1-h+1=m-h := by omega
    have h2 : m-1-h=m-h-1 := by omega
    rw [h1,h2]
  rw [he]
  clear he
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih]
    split_ifs with hp
    · have he : (m+1)/2=m/2+1 := by omega
      have hm : m=2*(m/2)+1 := by omega
      rw [he]
      nlinarith [hm]
    · have he : (m+1)/2=m/2 := by omega
      simp [he]

lemma allReflectionStrips_sum {n : ℕ} (hn : 0<n) :
    let k := (n+2)/3
    let L := n-k
    let A := (n+k-1)/2
    let B := (n-1)/2
    2*allReflectionStrips n+2*B*(B+1)=
      2*k^2+2*A*(A+1)+L*(L+1)+4*(L/2)^2 := by
  dsimp only
  let k := (n+2)/3
  let L := n-k
  have hk : k≤n := by dsimp [k]; omega
  have hn3 : n≤3*k := by dsimp [k]; omega
  have hsplit := Finset.sum_range_add (f:=firstReflectionCount n) k L
  rw [show k+L=n by dsimp [L]; omega] at hsplit
  have hearly : (∑ h ∈ Finset.range k, firstReflectionCount n h)=
      k^2+(∑ h ∈ Finset.range k, if (n+h)%2=0 then n+h else 0) := by
    have he (h) (hh : h ∈ Finset.range k) : firstReflectionCount n h=
        (2*h+1)+(if (n+h)%2=0 then n+h else 0) := by
      have hlt := Finset.mem_range.mp hh
      apply firstReflectionCount_early (by omega)
      dsimp [k] at hlt
      omega
    rw [Finset.sum_congr rfl he,Finset.sum_add_distrib,sum_odds_range]
  have hlate : (∑ h ∈ Finset.range L, firstReflectionCount n (k+h))=
      (∑ h ∈ Finset.range L, (L-h))+2*(L/2)^2 := by
    have he (h) (hh : h ∈ Finset.range L) : firstReflectionCount n (k+h)=
        (L-h)+(if (L-h)%2=0 then 2*(L-h-1) else 0) := by
      have hlt := Finset.mem_range.mp hh
      have hkh : k+h<n := by dsimp [L] at hlt; omega
      rw [firstReflectionCount_late hkh (by omega)]
      have ht : n-(k+h)=L-h := by dsimp [L]; omega
      have hp : (n+(k+h))%2=(L-h)%2 := by dsimp [L]; omega
      rw [ht,hp]
    rw [Finset.sum_congr rfl he,Finset.sum_add_distrib,even_descending_sum]
  have hprefix := Finset.sum_range_add (f:=fun i => if i%2=0 then i else 0) n k
  rw [even_prefix_sum,even_prefix_sum] at hprefix
  rw [hearly,hlate] at hsplit
  have hdesc := descending_sum L
  change allReflectionStrips n=_ at hsplit
  dsimp [L,k] at hsplit hprefix hdesc ⊢
  nlinarith

lemma allReflectionStrips_closed (n : ℕ) :
    2*allReflectionStrips n+2*(n/3)=n*(n+1)+2*(n/2)^2 := by
  by_cases hn : n=0
  · subst n; simp [allReflectionStrips]
  have hs := allReflectionStrips_sum (show 0<n by omega)
  dsimp only at hs
  let q := n/6
  have hcases : n=6*q ∨ n=6*q+1 ∨ n=6*q+2 ∨ n=6*q+3 ∨ n=6*q+4 ∨ n=6*q+5 := by
    dsimp [q]
    omega
  rcases hcases with hn0|hn1|hn2|hn3|hn4|hn5
  · have hk : (n+2)/3=2*q+0 := by omega
    have hl : n-(n+2)/3=4*q+0 := by omega
    have ha : (n+(n+2)/3-1)/2+1=4*q+0 := by omega
    have hb : (n-1)/2+1=3*q+0 := by omega
    have hc : (n-(n+2)/3)/2=2*q+0 := by omega
    have hd : n/2=3*q+0 := by omega
    have he : n/3=2*q+0 := by omega
    nlinarith
  · have hk : (n+2)/3=2*q+1 := by omega
    have hl : n-(n+2)/3=4*q+0 := by omega
    have ha : (n+(n+2)/3-1)/2+1=4*q+1 := by omega
    have hb : (n-1)/2+1=3*q+1 := by omega
    have hc : (n-(n+2)/3)/2=2*q+0 := by omega
    have hd : n/2=3*q+0 := by omega
    have he : n/3=2*q+0 := by omega
    nlinarith
  · have hk : (n+2)/3=2*q+1 := by omega
    have hl : n-(n+2)/3=4*q+1 := by omega
    have ha : (n+(n+2)/3-1)/2+1=4*q+2 := by omega
    have hb : (n-1)/2+1=3*q+1 := by omega
    have hc : (n-(n+2)/3)/2=2*q+0 := by omega
    have hd : n/2=3*q+1 := by omega
    have he : n/3=2*q+0 := by omega
    nlinarith
  · have hk : (n+2)/3=2*q+1 := by omega
    have hl : n-(n+2)/3=4*q+2 := by omega
    have ha : (n+(n+2)/3-1)/2+1=4*q+2 := by omega
    have hb : (n-1)/2+1=3*q+2 := by omega
    have hc : (n-(n+2)/3)/2=2*q+1 := by omega
    have hd : n/2=3*q+1 := by omega
    have he : n/3=2*q+1 := by omega
    nlinarith
  · have hk : (n+2)/3=2*q+2 := by omega
    have hl : n-(n+2)/3=4*q+2 := by omega
    have ha : (n+(n+2)/3-1)/2+1=4*q+3 := by omega
    have hb : (n-1)/2+1=3*q+2 := by omega
    have hc : (n-(n+2)/3)/2=2*q+1 := by omega
    have hd : n/2=3*q+2 := by omega
    have he : n/3=2*q+1 := by omega
    nlinarith
  · have hk : (n+2)/3=2*q+2 := by omega
    have hl : n-(n+2)/3=4*q+3 := by omega
    have ha : (n+(n+2)/3-1)/2+1=4*q+4 := by omega
    have hb : (n-1)/2+1=3*q+3 := by omega
    have hc : (n-(n+2)/3)/2=2*q+1 := by omega
    have hd : n/2=3*q+2 := by omega
    have he : n/3=2*q+1 := by omega
    nlinarith

lemma allReflectionStrips_step (n : ℕ) :
    allReflectionStrips (n+1)=allReflectionStrips n+reflectionCount (n+1) := by
  have ha := allReflectionStrips_closed n
  have hb := allReflectionStrips_closed (n+1)
  have h3 : (n+1)/3=n/3+(if (n+1)%3=0 then 1 else 0) := by split_ifs <;> omega
  have hr : reflectionCount (n+1)+(if (n+1)%3=0 then 1 else 0)=
      n+1+(if (n+1)%2=0 then n else 0) := by
    clear ha hb h3
    by_cases h3 : (n+1)%3=0 <;> by_cases h2 : (n+1)%2=0 <;>
      simp [reflectionCount,h3,h2] <;> omega
  by_cases he : (n+1)%2=0
  · have h2 : (n+1)/2=n/2+1 := by omega
    have hn : n=2*(n/2)+1 := by omega
    rw [if_pos he] at hr
    rw [h2] at hb
    nlinarith only [ha,hb,h3,hr,hn]
  · have h2 : (n+1)/2=n/2 := by omega
    rw [if_neg he] at hr
    rw [h2] at hb
    nlinarith only [ha,hb,h3,hr]

lemma reflectionCount_from_strip_rules {n : ℕ} (hn : 0<n) :
    allReflectionStrips n-allReflectionStrips (n-1)=reflectionCount n := by
  have hs := allReflectionStrips_step (n-1)
  rw [Nat.sub_add_cancel hn] at hs
  omega

end OMA.S_oeis_a197988
end

/-! MarkedStrips -/
section

namespace OMA.S_oeis_a197988
open PowerSeries
set_option maxHeartbeats 2000000

def triangularCount (n : ℕ) : ℕ := (n+1).choose 2
def compositionCount (n : ℕ) : ℕ := 2*(n+2).choose 3
def tailTriangleCount (n : ℕ) : ℕ :=
  ∑ u ∈ Finset.range ((n+2)/3), triangularCount (n-3*u)

lemma triangularCount_step (n : ℕ) : triangularCount (n+1)=triangularCount n+n+1 := by
  simpa only [triangularCount,Nat.choose_one_right,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    using Nat.choose_succ_succ (n+1) 1

lemma compositionCount_step (n : ℕ) :
    compositionCount (n+1)=compositionCount n+2*triangularCount (n+1) := by
  unfold compositionCount triangularCount
  rw [show n+1+2=(n+2)+1 by omega,Nat.choose_succ_succ]
  ring

lemma tailTriangleCount_step (n : ℕ) :
    tailTriangleCount (n+3)=tailTriangleCount n+triangularCount (n+3) := by
  unfold tailTriangleCount
  rw [show (n+3+2)/3=(n+2)/3+1 by omega,Finset.sum_range_succ']
  simp only [Nat.mul_zero,Nat.sub_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  congr 1
  omega

def triangularSeries : PowerSeries ℚ := mk fun n => (triangularCount n : ℚ)
def compositionSeries : PowerSeries ℚ := mk fun n => (compositionCount n : ℚ)
def tailTriangleSeries : PowerSeries ℚ := mk fun n => (tailTriangleCount n : ℚ)

lemma triangularSeries_step : triangularSeries*(1-X)=linearSeries := by
  rw [mul_sub,mul_one]
  ext n
  have hx := coeff_mul_X_pow' triangularSeries 1 n
  simp only [pow_one] at hx
  rw [map_sub,hx]
  simp only [triangularSeries,linearSeries,coeff_mk]
  cases n with
  | zero => norm_num [triangularCount]
  | succ n =>
    simp only [show 1≤n+1 by omega,if_true,Nat.add_sub_cancel,triangularCount_step]
    push_cast
    ring

lemma triangularSeries_gf : triangularSeries*(1-X)^3=X := by
  calc
    triangularSeries*(1-X)^3 = (triangularSeries*(1-X))*(1-X)^2 := by ring
    _ = X := by rw [triangularSeries_step,linearSeries_gf]

lemma compositionSeries_step : compositionSeries*(1-X)=2*triangularSeries := by
  rw [mul_sub,mul_one]
  ext n
  have hx := coeff_mul_X_pow' compositionSeries 1 n
  simp only [pow_one] at hx
  have hc := coeff_nat_mul 2 n triangularSeries
  norm_num at hc
  rw [map_sub,hx,hc]
  simp only [compositionSeries,triangularSeries,coeff_mk]
  cases n with
  | zero => norm_num [compositionCount,triangularCount]
  | succ n =>
    simp only [show 1≤n+1 by omega,if_true,Nat.add_sub_cancel,compositionCount_step]
    push_cast
    ring

lemma compositionSeries_gf : compositionSeries*(1-X)^4=2*X := by
  calc
    compositionSeries*(1-X)^4 = (compositionSeries*(1-X))*(1-X)^3 := by ring
    _ = 2*X := by rw [compositionSeries_step, mul_assoc,triangularSeries_gf]

lemma tailTriangleSeries_step : tailTriangleSeries*(1-X^3)=triangularSeries := by
  rw [mul_sub,mul_one]
  ext n
  simp only [map_sub,coeff_mul_X_pow',tailTriangleSeries,triangularSeries,coeff_mk]
  rcases n with _|_|_|n
  · norm_num [tailTriangleCount,triangularCount,Finset.sum_range_succ]
  · norm_num [tailTriangleCount,triangularCount,Finset.sum_range_succ]
  · norm_num [tailTriangleCount,triangularCount,Finset.sum_range_succ]
  · simp only [show 3≤n+3 by omega,if_true,Nat.add_sub_cancel,tailTriangleCount_step]
    push_cast
    ring

lemma tailTriangleSeries_gf : tailTriangleSeries*((1-X)^4*(1+X+X^2))=X := by
  calc
    tailTriangleSeries*((1-X)^4*(1+X+X^2)) =
        (tailTriangleSeries*(1-X^3))*(1-X)^3 := by ring
    _ = X := by rw [tailTriangleSeries_step,triangularSeries_gf]

lemma markedSeries_from_strip_sums :
    markedSeries+(1+2*X+2*X^3+X^4)*tailTriangleSeries=
      (1+X+X^2)*compositionSeries := by
  have hm := markedSeries_gf
  have ht := tailTriangleSeries_gf
  have hc := compositionSeries_gf
  have hd : ((1-X)^4*(1+X+X^2) : PowerSeries ℚ)≠0 := by
    intro hz
    have hh := congrArg (coeff 0) hz
    norm_num [map_mul] at hh
  apply mul_right_cancel₀ hd
  calc
    (markedSeries+(1+2*X+2*X^3+X^4)*tailTriangleSeries)*((1-X)^4*(1+X+X^2)) =
      markedSeries*((1-X)^4*(1+X+X^2))+
        (1+2*X+2*X^3+X^4)*(tailTriangleSeries*((1-X)^4*(1+X+X^2))) := by ring
    _ = (1+X+X^2)*(2*X)*(1+X+X^2) := by rw [hm,ht]; ring
    _ = ((1+X+X^2)*compositionSeries)*((1-X)^4*(1+X+X^2)) := by
      rw [← hc]
      ring

lemma coeff_tailTriangle_shift (n k : ℕ) :
    coeff n (tailTriangleSeries*X^k)=(tailTriangleCount (n-k) : ℚ) := by
  rw [coeff_mul_X_pow']
  split_ifs with h
  · simp only [tailTriangleSeries,compositionSeries,coeff_mk]
  · have he : n-k=0 := by omega
    simp [he,tailTriangleCount]

lemma coeff_composition_shift (n k : ℕ) :
    coeff n (compositionSeries*X^k)=(compositionCount (n-k) : ℚ) := by
  rw [coeff_mul_X_pow']
  split_ifs with h
  · simp only [tailTriangleSeries,compositionSeries,coeff_mk]
  · have he : n-k=0 := by omega
    simp [he,compositionCount]

lemma markedCount_from_strip_sums (n : ℕ) :
    markedCount n+tailTriangleCount n+2*tailTriangleCount (n-1)+
        2*tailTriangleCount (n-3)+tailTriangleCount (n-4)=
      compositionCount n+compositionCount (n-1)+compositionCount (n-2) := by
  have hs : markedSeries+tailTriangleSeries+(2:ℕ)•(tailTriangleSeries*X^1)+
      (2:ℕ)•(tailTriangleSeries*X^3)+tailTriangleSeries*X^4=
      compositionSeries+compositionSeries*X^1+compositionSeries*X^2 := by
    convert markedSeries_from_strip_sums using 1 <;> (try simp only [nsmul_eq_mul]) <;> ring
  have hc := congrArg (coeff n) hs
  simp only [map_add,map_nsmul,coeff_markedSeries,coeff_tailTriangle_shift,
    coeff_composition_shift] at hc
  simp only [tailTriangleSeries,compositionSeries,coeff_mk] at hc
  simp only [nsmul_eq_mul,Nat.cast_ofNat] at hc
  exact_mod_cast hc

lemma weighted_pair_line_count (m : ℕ) :
    ((Finset.range (m+1)).filter (fun k => 0<k ∧ 2*k≤ m)).card+
      ((Finset.range (m+1)).filter (fun k => 2*k< m)).card=m := by
  have h1 : (Finset.range (m+1)).filter (fun k => 0<k ∧ 2*k≤ m)=Finset.Icc 1 (m/2) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Icc]
    omega
  have h2 : (Finset.range (m+1)).filter (fun k => 2*k< m)=Finset.range ((m+1)/2) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [h1,h2,Nat.card_Icc,Finset.card_range]
  omega

lemma rectangle_coordinates (N A B k l : ℕ) (hAB : A+B=3*N) :
    (2*k+l≤A ∧ k+2*l≤B ∧ (2*k+l)%3=A%3) ↔
      ∃! t : ℕ×ℕ, k+l+t.1+t.2=N ∧ 2*k+l+3*t.1=A := by
  constructor
  · rintro ⟨ha,hb,hm⟩
    refine ⟨((A-(2*k+l))/3,(B-(k+2*l))/3),?_,?_⟩
    · dsimp only
      constructor <;> omega
    · rintro ⟨u,v⟩ ⟨hs,ht⟩
      apply Prod.ext <;> dsimp only at hs ht ⊢ <;> omega
  · rintro ⟨⟨u,v⟩,⟨hs,ht⟩,_⟩
    dsimp only at hs ht
    omega

end OMA.S_oeis_a197988
end

/-! IsomorphismEquivalence -/
section

namespace OMA.S_oeis_a197988

lemma reverse_turn_inverse {M N : MapData} (e : Fin M.size ≃ Fin N.size)
    (ht : ∀ d, e (M.turn d)=N.turn.symm (e d)) (d : Fin M.size) :
    e (M.turn.symm d)=N.turn (e d) := by
  have hh := ht (M.turn.symm d)
  rw [M.turn.apply_symm_apply] at hh
  simpa only [N.turn.apply_symm_apply] using (congrArg N.turn hh).symm

lemma reverse_face_map {M N : MapData} {word : List ℕ} (hN : IsPatch word N)
    (e : Fin M.size ≃ Fin N.size)
    (hf : ∀ d, e (M.flip d)=N.flip (e d))
    (ht : ∀ d, e (M.turn d)=N.turn.symm (e d)) (d : Fin M.size) :
    N.flip (e (face M d))=(face N).symm (N.flip (e d)) := by
  change N.flip (e (M.turn (M.flip d)))=N.flip.symm (N.turn.symm (N.flip (e d)))
  rw [ht,hf,flip_inverse hN]

namespace RimReverseIsomorphism

def symm {M N : MapData} {word : List ℕ} (f : RimReverseIsomorphism M N)
    (hM : IsPatch word M) : RimReverseIsomorphism N M where
  equiv := f.equiv.symm
  flip_eq d := by
    apply f.equiv.injective
    rw [f.equiv.apply_symm_apply,f.flip_eq,f.equiv.apply_symm_apply]
  turn_eq d := by
    apply f.equiv.injective
    rw [f.equiv.apply_symm_apply,reverse_turn_inverse f.equiv f.turn_eq,
      f.equiv.apply_symm_apply]
  root_cycle := by
    have hf (d) : f.equiv.symm (N.flip d)=M.flip (f.equiv.symm d) := by
      apply f.equiv.injective
      rw [f.equiv.apply_symm_apply,f.flip_eq,f.equiv.apply_symm_apply]
    have ht (d) : f.equiv.symm (N.turn d)=M.turn.symm (f.equiv.symm d) := by
      apply f.equiv.injective
      rw [f.equiv.apply_symm_apply,reverse_turn_inverse f.equiv f.turn_eq,
        f.equiv.apply_symm_apply]
    have hh := map_perm_sameCycle (face N) (face M).symm
      (fun d => M.flip (f.equiv.symm d)) (reverse_face_map hM f.equiv.symm hf ht) f.root_cycle
    have hh' := Equiv.Perm.sameCycle_inv.mp hh
    rw [hf,f.equiv.symm_apply_apply,(hM.1 M.root).1] at hh'
    exact hh'.symm

end RimReverseIsomorphism

lemma isomorphic_refl (M : MapData) : Isomorphic M M := by
  exact ⟨Equiv.refl _,fun _ => rfl,Or.inl ⟨fun _ => rfl,Equiv.Perm.SameCycle.refl _ _⟩⟩

lemma isomorphic_symm {word : List ℕ} {M N : MapData} (hM : IsPatch word M)
    (h : Isomorphic M N) : Isomorphic N M := by
  obtain ⟨f|f⟩ := isomorphic_iff_signed.mp h
  · exact isomorphic_iff_signed.mpr ⟨Sum.inl f.symm⟩
  · exact isomorphic_iff_signed.mpr ⟨Sum.inr (f.symm hM)⟩

lemma isomorphic_trans {word : List ℕ} {M N P : MapData}
    (hP : IsPatch word P) (hMN : Isomorphic M N) (hNP : Isomorphic N P) :
    Isomorphic M P := by
  obtain ⟨f|f⟩ := isomorphic_iff_signed.mp hMN
  all_goals obtain ⟨g|g⟩ := isomorphic_iff_signed.mp hNP
  · refine ⟨f.equiv.trans g.equiv,?_,Or.inl ⟨?_,?_⟩⟩
    · intro d; exact (congrArg g.equiv (f.flip_eq d)).trans (g.flip_eq _)
    · intro d; exact (congrArg g.equiv (f.turn_eq d)).trans (g.turn_eq _)
    · exact (map_perm_sameCycle _ _ _ (directIsomorphism_preserves_face g.toDirectIsomorphism)
        f.root_cycle).trans g.root_cycle
  · refine ⟨f.equiv.trans g.equiv,?_,Or.inr ⟨?_,?_⟩⟩
    · intro d; exact (congrArg g.equiv (f.flip_eq d)).trans (g.flip_eq _)
    · intro d; exact (congrArg g.equiv (f.turn_eq d)).trans (g.turn_eq _)
    · have hh := map_perm_sameCycle (face N) (face P).symm
        (fun d => P.flip (g.equiv d)) (g.conjugates_face hP) f.root_cycle
      exact (Equiv.Perm.sameCycle_inv.mp hh).trans g.root_cycle
  · refine ⟨f.equiv.trans g.equiv,?_,Or.inr ⟨?_,?_⟩⟩
    · intro d; exact (congrArg g.equiv (f.flip_eq d)).trans (g.flip_eq _)
    · intro d
      change g.equiv (f.equiv (M.turn d))=P.turn.symm (g.equiv (f.equiv d))
      rw [f.turn_eq]
      apply P.turn.injective
      rw [P.turn.apply_symm_apply,← g.turn_eq,N.turn.apply_symm_apply]
    · have hh := map_perm_sameCycle _ _ _ (directIsomorphism_preserves_face g.toDirectIsomorphism)
        f.root_cycle
      rw [g.flip_eq] at hh
      exact hh.trans g.root_cycle
  · refine ⟨f.equiv.trans g.equiv,?_,Or.inl ⟨?_,?_⟩⟩
    · intro d; exact (congrArg g.equiv (f.flip_eq d)).trans (g.flip_eq _)
    · intro d
      change g.equiv (f.equiv (M.turn d))=P.turn (g.equiv (f.equiv d))
      rw [f.turn_eq,reverse_turn_inverse g.equiv g.turn_eq]
    · have hh := map_perm_sameCycle (face N) (face P).symm
        (fun d => P.flip (g.equiv d)) (g.conjugates_face hP) f.root_cycle
      have hh' := Equiv.Perm.sameCycle_inv.mp hh
      rw [g.flip_eq,(hP.1 _).1] at hh'
      exact hh'.trans g.root_cycle

lemma patch_isomorphic_equivalence (word : List ℕ) :
    Equivalence (fun M N : {M // IsPatch word M} => Isomorphic M.val N.val) := by
  refine ⟨fun M => isomorphic_refl M.val,fun {M N} h => isomorphic_symm M.property h,
    fun {M N P} h1 h2 => isomorphic_trans P.property h1 h2⟩

lemma class_eq_iff_isomorphic {word : List ℕ} (M N : {M // IsPatch word M}) :
    (Quot.mk _ M : Classes word)=Quot.mk _ N ↔ Isomorphic M.val N.val := by
  exact Quot.eq.trans (patch_isomorphic_equivalence word).eqvGen_iff

end OMA.S_oeis_a197988
end

/-! AutomorphismCounts -/
section

namespace OMA.S_oeis_a197988

namespace RimDirectIsomorphism

def refl (M : MapData) : RimDirectIsomorphism M M where
  equiv := Equiv.refl _
  flip_eq _ := rfl
  turn_eq _ := rfl
  root_cycle := Equiv.Perm.SameCycle.refl _ _

def trans {M N P : MapData} (f : RimDirectIsomorphism M N)
    (g : RimDirectIsomorphism N P) : RimDirectIsomorphism M P where
  equiv := f.equiv.trans g.equiv
  flip_eq d := (congrArg g.equiv (f.flip_eq d)).trans (g.flip_eq _)
  turn_eq d := (congrArg g.equiv (f.turn_eq d)).trans (g.turn_eq _)
  root_cycle := (map_perm_sameCycle _ _ _ (directIsomorphism_preserves_face g.toDirectIsomorphism)
    f.root_cycle).trans g.root_cycle

end RimDirectIsomorphism

namespace RimReverseIsomorphism

def transDirect {M N P : MapData} (f : RimReverseIsomorphism M N)
    (g : RimDirectIsomorphism N P) : RimReverseIsomorphism M P where
  equiv := f.equiv.trans g.equiv
  flip_eq d := (congrArg g.equiv (f.flip_eq d)).trans (g.flip_eq _)
  turn_eq d := by
    change g.equiv (f.equiv (M.turn d))=P.turn.symm (g.equiv (f.equiv d))
    rw [f.turn_eq]
    apply P.turn.injective
    rw [P.turn.apply_symm_apply,← g.turn_eq,N.turn.apply_symm_apply]
  root_cycle := by
    have hh := map_perm_sameCycle _ _ _ (directIsomorphism_preserves_face g.toDirectIsomorphism)
      f.root_cycle
    rw [g.flip_eq] at hh
    exact hh.trans g.root_cycle

def transReverse {M N P : MapData} {word : List ℕ} (f : RimReverseIsomorphism M N)
    (g : RimReverseIsomorphism N P) (hP : IsPatch word P) : RimDirectIsomorphism M P where
  equiv := f.equiv.trans g.equiv
  flip_eq d := (congrArg g.equiv (f.flip_eq d)).trans (g.flip_eq _)
  turn_eq d := by
    change g.equiv (f.equiv (M.turn d))=P.turn (g.equiv (f.equiv d))
    rw [f.turn_eq,reverse_turn_inverse g.equiv g.turn_eq]
  root_cycle := by
    have hh := map_perm_sameCycle (face N) (face P).symm
      (fun d => P.flip (g.equiv d)) (g.conjugates_face hP) f.root_cycle
    have hh' := Equiv.Perm.sameCycle_inv.mp hh
    rw [g.flip_eq,(hP.1 _).1] at hh'
    exact hh'.trans g.root_cycle

end RimReverseIsomorphism

lemma direct_aut_count_one_or_three {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) :
    Nat.card (RimDirectIsomorphism M M)=1 ∨ Nat.card (RimDirectIsomorphism M M)=3 := by
  classical
  let := finite_rim_direct hM (N:=M)
  by_cases he : ∃ f : RimDirectIsomorphism M M, f.equiv≠1
  · right
    obtain ⟨f,hf⟩ := he
    have h3 := rim_direct_cube hn hM f
    have h2 : f.equiv^2≠1 := by
      intro hh
      apply hf
      calc
        f.equiv = f.equiv^3 := by rw [show (3:ℕ)=2+1 by rfl,pow_succ,hh,one_mul]
        _ = 1 := h3
    have h21 : f.equiv^2≠f.equiv := by
      intro hh
      have heq : f.equiv*f.equiv=f.equiv*1 := by simpa only [pow_two,mul_one] using hh
      exact hf (mul_left_cancel heq)
    let q : Fin 3 → RimDirectIsomorphism M M :=
      ![RimDirectIsomorphism.refl M,f,f.trans f]
    have h01 : q 0≠q 1 := by
      intro hh
      have hd := congrArg (fun a : RimDirectIsomorphism M M => a.equiv) hh
      exact hf hd.symm
    have h02 : q 0≠q 2 := by
      intro hh
      have hd := congrArg (fun a : RimDirectIsomorphism M M => a.equiv) hh
      apply h2
      exact Equiv.ext (fun d => (congrArg (fun e : Equiv.Perm (Fin M.size) => e d) hd).symm)
    have h12 : q 1≠q 2 := by
      intro hh
      have hd := congrArg (fun a : RimDirectIsomorphism M M => a.equiv) hh
      apply h21
      exact Equiv.ext (fun d => (congrArg (fun e : Equiv.Perm (Fin M.size) => e d) hd).symm)
    have hi : Function.Injective q := by
      intro a b hab
      fin_cases a <;> fin_cases b <;>
        first
        | rfl
        | exact False.elim (h01 hab)
        | exact False.elim (h01 hab.symm)
        | exact False.elim (h02 hab)
        | exact False.elim (h02 hab.symm)
        | exact False.elim (h12 hab)
        | exact False.elim (h12 hab.symm)
    have hl := Nat.card_le_card_of_injective q hi
    have hu := rim_direct_count_le_three hn hM hM
    norm_num at hl
    omega
  · left
    have hall : ∀ f : RimDirectIsomorphism M M, f.equiv=1 := by simpa using he
    have hs : Subsingleton (RimDirectIsomorphism M M) := by
      constructor
      intro f g
      apply f.ext hM g M.root
      rw [hall f,hall g]
    let := hs
    let : Nonempty (RimDirectIsomorphism M M) := ⟨RimDirectIsomorphism.refl M⟩
    exact Nat.card_eq_one_iff_unique.mpr ⟨hs,⟨RimDirectIsomorphism.refl M⟩⟩

lemma reverse_aut_count_if_nonempty {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    (f : RimReverseIsomorphism M M) :
    Nat.card (RimReverseIsomorphism M M)=Nat.card (RimDirectIsomorphism M M) := by
  let := finite_rim_direct hM (N:=M)
  let := finite_rim_reverse hM (N:=M)
  apply Nat.le_antisymm
  · apply Nat.card_le_card_of_injective (fun g => f.transReverse g hM)
    intro g h he
    apply g.ext hM h M.root
    have hh := congrArg (fun a : RimDirectIsomorphism M M => a.equiv (f.equiv.symm M.root)) he
    simpa [RimReverseIsomorphism.transReverse] using hh
  · apply Nat.card_le_card_of_injective (fun g => f.transDirect g)
    intro g h he
    apply g.ext hM h M.root
    have hh := congrArg (fun a : RimReverseIsomorphism M M => a.equiv (f.equiv.symm M.root)) he
    simpa [RimReverseIsomorphism.transDirect] using hh

lemma signed_aut_count_cases {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) :
    let c := Nat.card (RimDirectIsomorphism M M ⊕ RimReverseIsomorphism M M)
    c=1 ∨ c=2 ∨ c=3 ∨ c=6 := by
  classical
  let := finite_rim_direct hM (N:=M)
  let := finite_rim_reverse hM (N:=M)
  dsimp only
  rw [Nat.card_sum]
  have hd := direct_aut_count_one_or_three hn hM
  by_cases hr : Nonempty (RimReverseIsomorphism M M)
  · obtain ⟨f⟩ := hr
    rw [reverse_aut_count_if_nonempty hM f]
    omega
  · let : IsEmpty (RimReverseIsomorphism M M) := not_nonempty_iff.mp hr
    rw [Nat.card_of_isEmpty (α:=RimReverseIsomorphism M M)]
    omega

lemma automorphism_profile_cases {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) :
    let d := Nat.card (RimDirectIsomorphism M M)
    let r := Nat.card (RimReverseIsomorphism M M)
    (d=1 ∧ r=0) ∨ (d=1 ∧ r=1) ∨ (d=3 ∧ r=0) ∨ (d=3 ∧ r=3) := by
  classical
  dsimp only
  have hd := direct_aut_count_one_or_three hn hM
  by_cases hr : Nonempty (RimReverseIsomorphism M M)
  · obtain ⟨f⟩ := hr
    rw [reverse_aut_count_if_nonempty hM f]
    omega
  · let : IsEmpty (RimReverseIsomorphism M M) := not_nonempty_iff.mp hr
    rw [Nat.card_of_isEmpty (α:=RimReverseIsomorphism M M)]
    omega

lemma automorphism_weight_balance {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) :
    let d := Nat.card (RimDirectIsomorphism M M)
    let r := Nat.card (RimReverseIsomorphism M M)
    6/(d+r)+3*(2*r/(d+r))+2*(3*(d-1)/(d+r))=6 := by
  have hp := automorphism_profile_cases hn hM
  dsimp only at hp ⊢
  rcases hp with ⟨hd,hr⟩|⟨hd,hr⟩|⟨hd,hr⟩|⟨hd,hr⟩ <;> rw [hd,hr] <;> decide

end OMA.S_oeis_a197988
end

/-! WeightedReduction -/
section

namespace OMA.S_oeis_a197988

noncomputable def classAutProfile (n : ℕ) (c : Classes (boundary n)) : ℕ×ℕ :=
  (Nat.card (RimDirectIsomorphism c.out.val c.out.val),
   Nat.card (RimReverseIsomorphism c.out.val c.out.val))

noncomputable def markedWeight (n : ℕ) (c : Classes (boundary n)) : ℕ :=
  6/((classAutProfile n c).1+(classAutProfile n c).2)

noncomputable def reflectionWeight (n : ℕ) (c : Classes (boundary n)) : ℕ :=
  2*(classAutProfile n c).2/((classAutProfile n c).1+(classAutProfile n c).2)

noncomputable def rotationWeight (n : ℕ) (c : Classes (boundary n)) : ℕ :=
  3*((classAutProfile n c).1-1)/((classAutProfile n c).1+(classAutProfile n c).2)

noncomputable def weightedMarkedTotal (n : ℕ) [Finite (Classes (boundary n))] : ℕ := by
  classical
  letI := Fintype.ofFinite (Classes (boundary n))
  exact ∑ c, markedWeight n c

noncomputable def weightedReflectionTotal (n : ℕ) [Finite (Classes (boundary n))] : ℕ := by
  classical
  letI := Fintype.ofFinite (Classes (boundary n))
  exact ∑ c, reflectionWeight n c

noncomputable def weightedRotationTotal (n : ℕ) [Finite (Classes (boundary n))] : ℕ := by
  classical
  letI := Fintype.ofFinite (Classes (boundary n))
  exact ∑ c, rotationWeight n c

lemma class_weight_balance {n : ℕ} (hn : 0<n) (c : Classes (boundary n)) :
    markedWeight n c+3*reflectionWeight n c+2*rotationWeight n c=6 := by
  exact automorphism_weight_balance hn c.out.property

lemma weighted_class_count {n : ℕ} (hn : 0<n) [Finite (Classes (boundary n))] :
    6*Nat.card (Classes (boundary n))=
      weightedMarkedTotal n+3*weightedReflectionTotal n+2*weightedRotationTotal n := by
  classical
  letI := Fintype.ofFinite (Classes (boundary n))
  have hs := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl
    (fun c _ => class_weight_balance hn c)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hs
  simpa [weightedMarkedTotal,weightedReflectionTotal,weightedRotationTotal,
    Nat.card_eq_fintype_card,Nat.mul_comm] using hs.symm

lemma main_of_symmetry_sums
    (hfinite : ∀ n : ℕ, 0<n → Finite (Classes (boundary n)))
    (hm : ∀ n (hn : 0<n), letI := hfinite n hn; weightedMarkedTotal n=markedCount n)
    (hr : ∀ n (hn : 0<n), letI := hfinite n hn; weightedReflectionTotal n=reflectionCount n)
    (hz : ∀ n (hn : 0<n), letI := hfinite n hn; weightedRotationTotal n=n) :
    (∀ n : ℕ, 0<n → Finite (Classes (boundary n))) ∧
    series * ((1-PowerSeries.X)^4 * (1+PowerSeries.X)^2 * (1+PowerSeries.X+PowerSeries.X^2)) =
      (PowerSeries.X^7+PowerSeries.X^5+PowerSeries.X^4+2*PowerSeries.X^3+2*PowerSeries.X+1)*PowerSeries.X := by
  apply main_of_integer_counts
  intro n hn
  letI := hfinite n hn
  have hs := weighted_class_count hn
  rw [hm n hn,hr n hn,hz n hn] at hs
  exact hs

end OMA.S_oeis_a197988
end

/-! GeneralCurvature -/
section

namespace OMA.S_oeis_a197988
open BoundaryAudit

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9c78af60dc77f888606d0b5edc810fc1c735f783/proofs/oeis-a198016.lean (via LTS Wiki)
lemma boundary_curvature (p : ℕ) (word : List ℕ) (M : MapData)
    (hflip : ∀ d, M.flip (M.flip d)=d ∧ M.flip d≠d)
    (heuler : (orbits M.turn).card+(orbits (face M)).card=M.size/2+2)
    (hsimple : ∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d=e)
    (hdegree : ∀ d, degree M d=3 ∨ (degree M d=2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e))
    (hfaces : ∀ F ∈ inside M, F.card=5 ∨ F.card=6)
    (hpent : ((inside M).filter (fun F => F.card=5)).card=p)
    (d : Fin M.size) (hd : d ∈ outside M)
    (hword : boundaryWord M d=word ∨ boundaryWord M d=word.reverse) :
    2*word.count 2+p=word.length+6 := by
  have hdegreeBoundary (e : Fin M.size) (he : degree M e = 2) :
      ∃ f ∈ outside M, M.turn.SameCycle e f := by
    rcases hdegree e with h₃ | ⟨_, hf⟩
    · omega
    · exact hf
  have hcount := (count_boundaryWord M d hd).trans (count_degreeTwo M hsimple hdegreeBoundary)
  have hcountWord : word.count 2 = ((orbits M.turn).filter (fun V => V.card = 2)).card := by
    rcases hword with hword | hword <;> simpa [hword] using hcount
  have hlength : word.length = (outside M).card := by
    have hlength' : (boundaryWord M d).length = (outside M).card := by simp [boundaryWord]
    rcases hword with hword | hword <;> simpa [hword] using hlength'
  have hvertexSizes (V : Finset (Fin M.size)) (hV : V ∈ orbits M.turn) :
      V.card = 2 ∨ V.card = 2 + 1 := by
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hV
    rcases hdegree e with he | ⟨he, _⟩
    · exact Or.inr he
    · exact Or.inl he
  have hvertices := sum_card_add_filter (orbits M.turn) 2 hvertexSizes
  rw [sum_card_orbits, ← hcountWord] at hvertices
  have hinside := sum_card_add_filter (inside M) 5 hfaces
  rw [hpent] at hinside
  have houtside : outside M ∈ orbits (face M) := orbit_mem_orbits _ _
  have hfaceDarts : (∑ F ∈ inside M, F.card) + (outside M).card = M.size := by
    rw [inside, Finset.sum_erase_add _ _ houtside, sum_card_orbits]
  have hfaceCount : (inside M).card + 1 = (orbits (face M)).card :=
    Finset.card_erase_add_one houtside
  have hflipPow : M.flip ^ 2 = 1 := by
    apply Equiv.ext
    intro e
    simpa [pow_two, Equiv.Perm.mul_apply] using (hflip e).1
  have hsupp : M.flip.support = Finset.univ := by
    ext e
    simp [(hflip e).2]
  have heven := Equiv.Perm.two_dvd_card_support hflipPow
  rw [hsupp, Finset.card_univ, Fintype.card_fin] at heven
  obtain ⟨edges, hedges⟩ := heven
  omega

lemma side_degree_excess (s : ℕ) : 2*(side s).count 2=(side s).length+1 := by
  simp [side,List.count_flatten,List.count_replicate,List.length_flatten,List.map_replicate]
  omega

lemma sides_degree_excess (ss : List ℕ) :
    2*(ss.flatMap side).count 2=(ss.flatMap side).length+ss.length := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.flatMap_cons,List.count_append,List.length_append,List.length_cons]
    have hh := side_degree_excess s
    omega

lemma pentagons_plus_sides (p : ℕ) (ss : List ℕ)
    (h : 2*(ss.flatMap side).count 2+p=(ss.flatMap side).length+6) :
    p+ss.length=6 := by
  have hh := sides_degree_excess ss
  omega

end OMA.S_oeis_a197988
end

/-! ReflectionFace -/
section

namespace OMA.S_oeis_a197988

lemma involutive_odd_fixed {A : Type*} [Fintype A] (p : Equiv.Perm A)
    (hi : Function.Involutive p) (hc : Odd (Fintype.card A)) : ∃ a, p a=a := by
  classical
  by_contra! hf
  have h2 : p^2=1 := by ext a; exact hi a
  have hs : p.support=Finset.univ := by ext a; simp [hf a]
  have hh := Equiv.Perm.two_dvd_card_support h2
  rw [hs,Finset.card_univ] at hh
  exact (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr hh)

lemma reversing_odd_cycle_fixed_unique {A : Type*} [Fintype A] [DecidableEq A]
    (p q : Equiv.Perm A) (S : Finset A)
    (hp : p.IsCycleOn (S:Set A)) (hq : Function.Involutive q)
    (hcomm : ∀ a, q (p a)=p.symm (q a))
    (hmap : ∀ a ∈ S, q a ∈ S) (hodd : Odd S.card) :
    ∃! a : {a // a ∈ S}, q a.val=a.val := by
  classical
  let f : {a // a ∈ S} → {a // a ∈ S} := fun a => ⟨q a.val,hmap a.val a.property⟩
  have hf : Function.Involutive f := by intro a; apply Subtype.ext; exact hq a.val
  let r := Equiv.ofBijective f hf.bijective
  have hr : Odd (Fintype.card {a // a ∈ S}) := by simpa using hodd
  obtain ⟨a,ha⟩ := involutive_odd_fixed r hf hr
  have hqa : q a.val=a.val := congrArg Subtype.val ha
  refine ⟨a,hqa,?_⟩
  intro b hb
  obtain ⟨j,hj,hjb⟩ := hp.exists_pow_eq a.property b.property
  have hh : (p^j) a.val=(p.symm^j) a.val := by
    calc
      (p^j) a.val = b.val := hjb
      _ = q b.val := hb.symm
      _ = q ((p^j) a.val) := congrArg q hjb.symm
      _ = (p.symm^j) (q a.val) := map_perm_pow _ _ _ hcomm _ _
      _ = (p.symm^j) a.val := by rw [hqa]
  have h2 : (p^(2*j)) a.val=a.val := by
    have he := congrArg (fun d => (p^j) d) hh
    change (p^j) ((p^j) a.val)=(p^j) ((p⁻¹^j) a.val) at he
    rw [← Equiv.Perm.mul_apply,← pow_add,← Equiv.Perm.mul_apply,inv_pow,mul_inv_cancel] at he
    simpa only [two_mul,Equiv.Perm.one_apply] using he
  have hdiv := (hp.pow_apply_eq a.property).1 h2
  have hc : S.card.Coprime 2 := Nat.coprime_two_right.mpr hodd
  have hd : S.card ∣ j := hc.dvd_of_dvd_mul_left hdiv
  have hz : j=0 := Nat.eq_zero_of_dvd_of_lt hd hj
  apply Subtype.ext
  simpa [hz] using hjb.symm

lemma reflection_pentagon_unique_axis_dart {word : List ℕ} {M : MapData}
    (hM : IsPatch word M) (f : RimReverseIsomorphism M M)
    {F : Finset (Fin M.size)} (hF : F ∈ inside M) (h5 : F.card=5)
    (hfix : F.image f.onFaces=F) :
    ∃! d : {d // d ∈ F}, f.onFaces d.val=d.val := by
  have hm (d) (hd : d ∈ F) : f.onFaces d ∈ F := by
    rw [← hfix]
    exact Finset.mem_image.mpr ⟨d,hd,rfl⟩
  have ho : F ∈ orbits (face M) := (Finset.mem_erase.mp hF).2
  obtain ⟨d,_,he⟩ := Finset.mem_image.mp ho
  have hp : (face M).IsCycleOn (F : Set (Fin M.size)) :=
    he ▸ BoundaryAudit.isCycleOn_orbit (face M) d
  exact reversing_odd_cycle_fixed_unique (face M) f.onFaces F hp
    (f.onFaces_involutive hM) (f.conjugates_face hM) hm (by rw [h5]; decide)

end OMA.S_oeis_a197988
end
