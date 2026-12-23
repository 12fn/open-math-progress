import Mathlib

/-!
# The domination number of benzenoids

Let `G` be the graph formed by the vertices and edges of a finite set of `h` hexagons of the
hexagonal lattice. Let `m` be the number of edges of `G`, let `e` be the number of external edges
with both ends of degree 3, and let `γ` be the domination number.

* `six_mul_dominationNumber_le`: `6 γ ≤ 3 m - 6 h - e`.
* `dominationNumber_le`: `γ ≤ m/2 - h`. This was asked for benzenoids by L. Hutchinson, V. Kamat,
  C. E. Larson, S. Mehta, D. Muncy and N. Van Cleemput, *Automated Conjecturing VI: Domination
  Number of Benzenoids*, MATCH Commun. Math. Comput. Chem. 80 (2018), p. 832.
* `comb_ten`, `comb_counterexample`, `number_three_false`, `number_five_false`: the bounds no. 3,
  `γ ≤ m/2 - e`, and no. 5, `γ ≤ max(h, n₂₃) + 1`, of the list on p. 833 of the same paper are
  false for a catacondensed benzenoid with 22 hexagons, and for infinitely many others.

The theorems about the upper bound hold for every finite set of hexagons, connected or not, with
or without holes. Benzenoids (connected, without holes) are a special case.

The proof averages over twelve copies of a perfect code of the lattice: three labellings of the
vertices with four labels, and one of the four labels. All sums are turned into sums over the
hexagons and their six corners. The identity that remains concerns one hexagon and the
`2^6` possible sets of its neighbours.

The definitions that are needed to read the statements come first.
-/

namespace Benzenoid

open Finset

/-! ## Definitions -/

/-- A hexagon of the hexagonal lattice, given by its centre `(q, r)`. The hexagon `(q, r)` has a
common side with `(q ± 1, r)`, `(q, r ± 1)`, `(q + 1, r - 1)` and `(q - 1, r + 1)`. In the plane,
with sides of length 1, the centre can be drawn at the point `(√3 q + (√3/2) r, (3/2) r)`. -/
abbrev Hex := ℤ × ℤ

/-- A vertex of the hexagonal lattice. There are two kinds: `u q r` is the common corner of the
hexagons `(q, r)`, `(q + 1, r)`, `(q, r + 1)`, and `d q r` is the common corner of the hexagons
`(q + 1, r)`, `(q, r + 1)`, `(q + 1, r + 1)`. -/
inductive Vertex
  | u (q r : ℤ)
  | d (q r : ℤ)
  deriving DecidableEq

open Vertex

/-- The edges of the hexagonal lattice: `u q r` is joined to `d q r`, `d (q-1) r`, `d q (r-1)`. -/
def LatticeAdj : Vertex → Vertex → Prop
  | u q r, d q' r' => (q' = q ∧ r' = r) ∨ (q' = q - 1 ∧ r' = r) ∨ (q' = q ∧ r' = r - 1)
  | d q' r', u q r => (q' = q ∧ r' = r) ∨ (q' = q - 1 ∧ r' = r) ∨ (q' = q ∧ r' = r - 1)
  | u _ _, u _ _ => False
  | d _ _, d _ _ => False

/-- The six corners of a hexagon, in cyclic order. -/
def corner (H : Hex) : Fin 6 → Vertex :=
  ![u H.1 H.2, d (H.1 - 1) H.2, u (H.1 - 1) H.2, d (H.1 - 1) (H.2 - 1), u H.1 (H.2 - 1),
    d H.1 (H.2 - 1)]

/-- The set of the six corners of a hexagon. -/
def corners (H : Hex) : Finset Vertex := univ.image (corner H)

/-- All corners of a finite set `S` of hexagons. -/
def vertices (S : Finset Hex) : Finset Vertex := S.biUnion corners

/-- The graph formed by the vertices and edges of a finite set `S` of hexagons: the vertices are
the corners of the hexagons in `S`, and the edges are the edges of the lattice that are sides of a
hexagon in `S`. -/
def graph (S : Finset Hex) : SimpleGraph (vertices S) where
  Adj v w := LatticeAdj v w ∧ ∃ H ∈ S, (v : Vertex) ∈ corners H ∧ (w : Vertex) ∈ corners H
  symm := ⟨by
    rintro ⟨v, _⟩ ⟨w, _⟩ ⟨h, H, hH, h1, h2⟩
    refine ⟨?_, H, hH, h2, h1⟩
    cases v <;> cases w <;> exact h⟩
  loopless := ⟨by
    rintro ⟨v, _⟩ ⟨h, _⟩
    cases v <;> exact h⟩

instance : DecidableRel LatticeAdj := fun v w => by
  cases v <;> cases w <;> unfold LatticeAdj <;> infer_instance

instance (S : Finset Hex) : DecidableRel (graph S).Adj := fun v w => by
  unfold graph; infer_instance

/-- A set `D` of vertices is dominating if every vertex is in `D` or has a neighbour in `D`. -/
def IsDominating {α : Type*} (G : SimpleGraph α) (D : Finset α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- The domination number: the least size of a dominating set. -/
noncomputable def dominationNumber {α : Type*} (G : SimpleGraph α) : ℕ :=
  sInf {k | ∃ D : Finset α, IsDominating G D ∧ D.card = k}

/-- An edge (or any pair of vertices) is external if it lies in exactly one hexagon of `S`. -/
def IsExternal (S : Finset Hex) (s : Sym2 (vertices S)) : Prop :=
  (S.filter fun H => ∀ v ∈ s, (v : Vertex) ∈ corners H).card = 1

open Classical in
/-- `e`: the number of external edges with both ends of degree 3. -/
noncomputable def numExternal33 (S : Finset Hex) : ℕ :=
  ((graph S).edgeFinset.filter fun s => IsExternal S s ∧ ∀ v ∈ s, (graph S).degree v = 3).card

/-- The number of edges with one end of degree 2 and the other of degree 3 (`n₂₃`). -/
noncomputable def numEdges23 (S : Finset Hex) : ℕ :=
  open Classical in
  ((graph S).edgeFinset.filter fun s =>
    ∃ v w, s = s(v, w) ∧ (graph S).degree v = 2 ∧ (graph S).degree w = 3).card

/-- Two hexagons are neighbours if they have a common side. -/
def hexGraph : SimpleGraph Hex where
  Adj H K := (K.1 - H.1, K.2 - H.2) ∈
    ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)} : Finset (ℤ × ℤ))
  symm := ⟨by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h ⊢
    omega⟩
  loopless := ⟨by rintro ⟨a, b⟩ h; simp at h⟩

/-- A benzenoid: a finite set of hexagons that is connected (by common sides; in particular it is
not empty) and has no holes, that is, the hexagons that are not in the set are connected too. -/
def IsBenzenoid (S : Finset Hex) : Prop :=
  (hexGraph.induce {H | H ∈ S}).Connected ∧ (hexGraph.induce {H | H ∉ S}).Connected

/-- Catacondensed: no vertex lies in three hexagons of the set. -/
def IsCatacondensed (S : Finset Hex) : Prop :=
  ∀ v : Vertex, (S.filter fun H => v ∈ corners H).card ≤ 2

/-- The spine of the comb: the hexagons `(0,0), (1,0), (1,1), (2,1), (2,2), …`, a zigzag row. -/
def spine (j : ℕ) : Hex := ((j + 1) / 2, j / 2)

/-- The hexagon added to the inner hexagon `spine j` of the spine: `(k-1, k+1)` for
`spine j = (k, k)`, and `(k+2, k-1)` for `spine j = (k+1, k)`. -/
def added (j : ℕ) : Hex :=
  if j % 2 = 0 then (j / 2 - 1, j / 2 + 1) else (j / 2 + 2, j / 2 - 1)

/-- The comb `B(s)`: a zigzag row of `s + 2` hexagons, and one more hexagon at each of the `s`
inner ones. -/
def comb (s : ℕ) : Finset Hex := (range (s + 2)).image spine ∪ (Icc 1 s).image added

/-! ## Local geometry of one hexagon -/

/-- The hexagon on the other side of the side `corner H i, corner H (i+1)`. -/
def nb (H : Hex) : Fin 6 → Hex :=
  ![(H.1, H.2 + 1), (H.1 - 1, H.2 + 1), (H.1 - 1, H.2), (H.1, H.2 - 1), (H.1 + 1, H.2 - 1),
    (H.1 + 1, H.2)]

/-- The neighbour of `corner H i` in the lattice that is not a corner of `H`. -/
def outer (H : Hex) : Fin 6 → Vertex :=
  ![d H.1 H.2, u (H.1 - 1) (H.2 + 1), d (H.1 - 2) H.2, u (H.1 - 1) (H.2 - 1), d H.1 (H.2 - 2),
    u (H.1 + 1) (H.2 - 1)]

lemma LatticeAdj.symm {v w : Vertex} (h : LatticeAdj v w) : LatticeAdj w v := by
  cases v <;> cases w <;> exact h

lemma mem_corners {v : Vertex} {H : Hex} : v ∈ corners H ↔ ∃ i, corner H i = v := by
  simp [corners]

lemma corner_mem (H : Hex) (i : Fin 6) : corner H i ∈ corners H := mem_corners.2 ⟨i, rfl⟩

lemma corner_injective (H : Hex) : Function.Injective (corner H) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [corner] <;> omega

lemma mem_vertices {v : Vertex} {S : Finset Hex} :
    v ∈ vertices S ↔ ∃ H ∈ S, ∃ i, corner H i = v := by
  simp [vertices, mem_corners]

lemma corner_mem_vertices {S : Finset Hex} {H : Hex} (hH : H ∈ S) (i : Fin 6) :
    corner H i ∈ vertices S := mem_vertices.2 ⟨H, hH, i, rfl⟩

/-- The three hexagons at a corner. -/
lemma corner_mem_corners (H K : Hex) (i : Fin 6) :
    corner H i ∈ corners K ↔ K = H ∨ K = nb H (i - 1) ∨ K = nb H i := by
  obtain ⟨q, r⟩ := H
  obtain ⟨q', r'⟩ := K
  rw [mem_corners]
  fin_cases i <;>
    simp [corner, nb, Fin.exists_fin_succ, Prod.ext_iff] <;> omega

/-- The three neighbours of a corner. -/
lemma latticeAdj_corner (H : Hex) (i : Fin 6) (w : Vertex) :
    LatticeAdj (corner H i) w ↔ w = corner H (i + 1) ∨ w = corner H (i - 1) ∨ w = outer H i := by
  obtain ⟨q, r⟩ := H
  cases w <;> fin_cases i <;> simp [corner, outer, LatticeAdj] <;> omega

/-- The edge from a corner of `H` to the outside lies in the two other hexagons at the corner. -/
lemma outer_edge (H K : Hex) (i : Fin 6) :
    (corner H i ∈ corners K ∧ outer H i ∈ corners K) ↔ K = nb H (i - 1) ∨ K = nb H i := by
  rw [corner_mem_corners, mem_corners]
  obtain ⟨q, r⟩ := H
  obtain ⟨q', r'⟩ := K
  fin_cases i <;>
    simp [corner, nb, outer, Fin.exists_fin_succ, Prod.ext_iff] <;> omega

/-- A side of `H` lies in `H` and in the hexagon on the other side. -/
lemma side_edge (H K : Hex) (i : Fin 6) :
    (corner H i ∈ corners K ∧ corner H (i + 1) ∈ corners K) ↔ K = H ∨ K = nb H i := by
  rw [corner_mem_corners, corner_mem_corners]
  obtain ⟨q, r⟩ := H
  obtain ⟨q', r'⟩ := K
  fin_cases i <;> simp [nb, Prod.ext_iff] <;> omega

lemma nb_ne (H : Hex) (i : Fin 6) : nb H i ≠ H := by
  obtain ⟨q, r⟩ := H
  fin_cases i <;> simp [nb]

lemma nb_ne_nb (H : Hex) (i : Fin 6) : nb H (i - 1) ≠ nb H i := by
  obtain ⟨q, r⟩ := H
  fin_cases i <;> simp [nb]; omega

lemma outer_ne (H : Hex) (i : Fin 6) :
    outer H i ≠ corner H (i + 1) ∧ outer H i ≠ corner H (i - 1) := by
  obtain ⟨q, r⟩ := H
  fin_cases i <;> simp [corner, outer]; omega

/-! ## Two checks of the definitions -/

lemma u_mem_corners (q r : ℤ) (H : Hex) :
    u q r ∈ corners H ↔ H = (q, r) ∨ H = (q + 1, r) ∨ H = (q, r + 1) := by
  have := corner_mem_corners (q, r) H 0
  simpa [corner, nb, or_comm, or_left_comm] using this

lemma d_mem_corners (q r : ℤ) (H : Hex) :
    d q r ∈ corners H ↔ H = (q + 1, r) ∨ H = (q, r + 1) ∨ H = (q + 1, r + 1) := by
  have := corner_mem_corners (q + 1, r) H 1
  simpa [corner, nb, or_comm, or_left_comm] using this

/-- Two vertices of the lattice are adjacent exactly if they are different and have two common
hexagons. -/
lemma latticeAdj_iff (v w : Vertex) :
    LatticeAdj v w ↔ v ≠ w ∧ ∃ H K, H ≠ K ∧ v ∈ corners H ∧ w ∈ corners H ∧
      v ∈ corners K ∧ w ∈ corners K := by
  constructor
  · intro h
    refine ⟨fun hvw => ?_, ?_⟩
    · subst hvw; cases v <;> exact h
    · have key : ∀ q r q' r', LatticeAdj (u q r) (d q' r') → ∃ H K, H ≠ K ∧ u q r ∈ corners H ∧
          d q' r' ∈ corners H ∧ u q r ∈ corners K ∧ d q' r' ∈ corners K := by
        rintro q r q' r' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨(q' + 1, r'), (q', r' + 1), by simp, by simp [u_mem_corners, d_mem_corners]⟩
        · exact ⟨(q, r'), (q, r' + 1), by simp, by simp [u_mem_corners, d_mem_corners]⟩
        · exact ⟨(q', r), (q' + 1, r), by simp, by simp [u_mem_corners, d_mem_corners]⟩
      cases v with
      | u q r => cases w with
        | u _ _ => exact h.elim
        | d q' r' => exact key _ _ _ _ h
      | d q' r' => cases w with
        | d _ _ => exact h.elim
        | u q r =>
          obtain ⟨H, K, h0, h1, h2, h3, h4⟩ := key q r q' r' h
          exact ⟨H, K, h0, h2, h1, h4, h3⟩
  · rintro ⟨hne, ⟨a, b⟩, ⟨a', b'⟩, h0, h1, h2, h3, h4⟩
    cases v <;> cases w <;>
      simp only [u_mem_corners, d_mem_corners, Prod.mk.injEq, ne_eq, Vertex.u.injEq,
        Vertex.d.injEq, LatticeAdj] at * <;> omega

/-! ## Sums over the corners of the hexagons -/

/-- The number of hexagons of `S` at a vertex. -/
def mult (S : Finset Hex) (v : Vertex) : ℕ := (S.filter fun H => v ∈ corners H).card

lemma sum_corners (S : Finset Hex) (g : Vertex → ℤ) :
    ∑ H ∈ S, ∑ i, g (corner H i) = ∑ v ∈ vertices S, (mult S v : ℤ) * g v := by
  have h1 : ∀ H ∈ S, ∑ i, g (corner H i) = ∑ v ∈ vertices S, if v ∈ corners H then g v else 0 := by
    intro H hH
    rw [← Finset.sum_filter]
    have : (vertices S).filter (fun v => v ∈ corners H) = corners H := by
      ext v
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun h => mem_biUnion.2 ⟨H, hH, h⟩
    rw [this, corners, Finset.sum_image fun i _ j _ h => corner_injective H h]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, mult, nsmul_eq_mul]

/-- `true` if the hexagon on the other side of side `i` of `H` is in `S`. -/
def x (S : Finset Hex) (H : Hex) (i : Fin 6) : Bool := decide (nb H i ∈ S)

lemma mult_corner {S : Finset Hex} {H : Hex} (hH : H ∈ S) (i : Fin 6) :
    mult S (corner H i) = 1 + (x S H (i - 1)).toNat + (x S H i).toNat := by
  have : S.filter (fun K => corner H i ∈ corners K)
      = {H} ∪ (if nb H (i - 1) ∈ S then {nb H (i - 1)} else ∅)
        ∪ (if nb H i ∈ S then {nb H i} else ∅) := by
    ext K
    simp only [mem_filter, corner_mem_corners, mem_union, mem_singleton]
    constructor
    · rintro ⟨h, rfl | rfl | rfl⟩ <;> simp [h]
    · rintro ((rfl | h) | h)
      · simp [hH]
      · split_ifs at h with h'
        · rw [mem_singleton] at h; subst h; simp [h']
        · simp at h
      · split_ifs at h with h'
        · rw [mem_singleton] at h; subst h; simp [h']
        · simp at h
  have a := nb_ne H (i - 1)
  have b := nb_ne H i
  have c := nb_ne_nb H i
  rw [mult, this, x, x]
  by_cases h1 : nb H (i - 1) ∈ S <;> by_cases h2 : nb H i ∈ S
  · simp only [h1, h2, if_true, decide_true, Bool.toNat_true]
    rw [card_union_of_disjoint, card_union_of_disjoint] <;>
      simp [a.symm, b, c.symm]
  · simp [h1, h2, a.symm]
  · simp [h1, h2, b.symm]
  · simp [h1, h2]

/-- The degree of a corner of a hexagon of `S`: two sides of the hexagon, and the edge to the
outside if one of the two other hexagons at the corner is in `S`. -/
lemma degree_corner {S : Finset Hex} {H : Hex} (hH : H ∈ S) (i : Fin 6) (hv) :
    (graph S).degree ⟨corner H i, hv⟩ = 2 + (x S H (i - 1) || x S H i).toNat := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_map (Function.Embedding.subtype _)]
  have key : ((graph S).neighborFinset ⟨corner H i, hv⟩).map (Function.Embedding.subtype _)
      = {corner H (i + 1), corner H (i - 1)}
        ∪ if (x S H (i - 1) || x S H i) then {outer H i} else ∅ := by
    ext w
    simp only [mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.subtype_apply,
      Subtype.exists, exists_and_right, exists_eq_right, mem_union, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hw, h, K, hK, h1, h2⟩
      rcases (latticeAdj_corner H i w).1 h with rfl | rfl | rfl
      · simp
      · simp
      · right
        rcases (outer_edge H K i).1 ⟨h1, h2⟩ with rfl | rfl <;> simp [x, hK]
    · have hadj := latticeAdj_corner H i w
      rintro ((rfl | rfl) | h)
      · exact ⟨corner_mem_vertices hH _, hadj.2 (by simp), H, hH, corner_mem H i, corner_mem H (i + 1)⟩
      · exact ⟨corner_mem_vertices hH _, hadj.2 (by simp), H, hH, corner_mem H i, corner_mem H (i - 1)⟩
      · split_ifs at h with h'
        · rw [mem_singleton] at h
          subst h
          have : ∃ K ∈ S, K = nb H (i - 1) ∨ K = nb H i := by
            simp only [x, Bool.or_eq_true, decide_eq_true_eq] at h'
            rcases h' with h' | h'
            · exact ⟨_, h', by simp⟩
            · exact ⟨_, h', by simp⟩
          obtain ⟨K, hK, hK'⟩ := this
          obtain ⟨h1, h2⟩ := (outer_edge H K i).2 hK'
          exact ⟨mem_biUnion.2 ⟨K, hK, h2⟩, hadj.2 (by simp), K, hK, h1, h2⟩
        · simp at h
  rw [key]
  have h1 : corner H (i + 1) ≠ corner H (i - 1) := by
    intro h
    have := corner_injective H h
    clear * - this; revert i; decide
  obtain ⟨h2, h3⟩ := outer_ne H i
  cases (x S H (i - 1) || x S H i)
  · simp [h1]
  · simp only [if_true, Bool.toNat_true]
    rw [card_union_of_disjoint (by simp [h2, h3])]
    simp [h1]

lemma mult_pos_le {S : Finset Hex} {v : Vertex} (hv : v ∈ vertices S) :
    mult S v = 1 ∨ mult S v = 2 ∨ mult S v = 3 := by
  obtain ⟨H, hH, i, rfl⟩ := mem_vertices.1 hv
  rw [mult_corner hH]
  cases x S H (i - 1) <;> cases x S H i <;> simp

lemma degree_eq {S : Finset Hex} (v : vertices S) :
    (graph S).degree v = if mult S v = 1 then 2 else 3 := by
  obtain ⟨v, hv⟩ := v
  obtain ⟨H, hH, i, rfl⟩ := mem_vertices.1 hv
  rw [degree_corner hH, mult_corner hH]
  cases x S H (i - 1) <;> cases x S H i <;> simp

/-- Six times the number of vertices, as a sum over the corners of the hexagons. -/
lemma six_mul_card_vertices (S : Finset Hex) :
    6 * ((vertices S).card : ℤ) = ∑ H ∈ S, ∑ i,
      (if x S H (i - 1) then (if x S H i then 2 else 3) else (if x S H i then 3 else 6)) := by
  have h := sum_corners S (fun v => if mult S v = 1 then 6 else if mult S v = 2 then 3 else 2)
  have h2 : ∑ v ∈ vertices S, (mult S v : ℤ) *
      (if mult S v = 1 then 6 else if mult S v = 2 then 3 else 2) = ∑ v ∈ vertices S, 6 := by
    refine Finset.sum_congr rfl fun v hv => ?_
    rcases mult_pos_le hv with h | h | h <;> simp [h]
  rw [h2, Finset.sum_const, nsmul_eq_mul, mul_comm] at h
  rw [← h]
  refine Finset.sum_congr rfl fun H hH => Finset.sum_congr rfl fun i _ => ?_
  rw [mult_corner hH]
  cases x S H (i - 1) <;> cases x S H i <;> simp

/-- Twelve times the number of edges, as a sum over the corners of the hexagons. -/
lemma twelve_mul_card_edges (S : Finset Hex) :
    12 * ((graph S).edgeFinset.card : ℤ) = ∑ H ∈ S, ∑ i,
      (if x S H (i - 1) then (if x S H i then 6 else 9) else (if x S H i then 9 else 12)) := by
  have h := sum_corners S (fun v => if mult S v = 1 then 12 else if mult S v = 2 then 9 else 6)
  have h2 : ∑ v ∈ vertices S, (mult S v : ℤ) *
      (if mult S v = 1 then 12 else if mult S v = 2 then 9 else 6)
      = ∑ v ∈ vertices S, 6 * (if mult S v = 1 then 2 else 3 : ℤ) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    rcases mult_pos_le hv with h | h | h <;> simp [h]
  have h3 := (graph S).sum_degrees_eq_twice_card_edges
  have h4 : ∑ v ∈ vertices S, (if mult S v = 1 then 2 else 3 : ℤ)
      = 2 * ((graph S).edgeFinset.card : ℤ) := by
    rw [← Finset.sum_coe_sort (vertices S)]
    have : (2 * ((graph S).edgeFinset.card : ℤ)) = ((2 * (graph S).edgeFinset.card : ℕ) : ℤ) := by
      push_cast; ring
    rw [this, ← h3, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [degree_eq]; split_ifs <;> simp
  rw [h2, ← Finset.mul_sum, h4] at h
  have : 12 * ((graph S).edgeFinset.card : ℤ) = 6 * (2 * ((graph S).edgeFinset.card : ℤ)) := by ring
  rw [this, ← h]
  refine Finset.sum_congr rfl fun H hH => Finset.sum_congr rfl fun i _ => ?_
  rw [mult_corner hH]
  cases x S H (i - 1) <;> cases x S H i <;> simp

/-! ## External edges -/

/-- The external edges with a property `P` are the sides of hexagons of `S` whose other hexagon is
not in `S`, each counted once. -/
lemma card_external (S : Finset Hex) (P : Sym2 (vertices S) → Prop) [DecidablePred P]
    [DecidablePred (IsExternal S)] (p : Hex → Fin 6 → Bool)
    (hp : ∀ H (hH : H ∈ S) i, P s(⟨corner H i, corner_mem_vertices hH i⟩,
      ⟨corner H (i + 1), corner_mem_vertices hH (i + 1)⟩) ↔ p H i) :
    (((graph S).edgeFinset.filter fun s => IsExternal S s ∧ P s).card : ℤ)
      = ∑ H ∈ S, ∑ i, if (!x S H i && p H i) then 1 else 0 := by
  have hfil : ∀ H ∈ S, ∀ i, (S.filter fun K => corner H i ∈ corners K ∧ corner H (i + 1) ∈ corners K)
      = {H} ∪ if x S H i then {nb H i} else ∅ := by
    intro H hH i
    ext K
    simp only [mem_filter, side_edge, mem_union, mem_singleton]
    constructor
    · rintro ⟨h, rfl | rfl⟩ <;> simp [h, x]
    · rintro (rfl | h)
      · simp [hH]
      · split_ifs at h with h'
        · rw [mem_singleton] at h; subst h; simpa [x] using h'
        · simp at h
  have hext : ∀ H (hH : H ∈ S) i, IsExternal S s(⟨corner H i, corner_mem_vertices hH i⟩,
      ⟨corner H (i + 1), corner_mem_vertices hH (i + 1)⟩) ↔ x S H i = false := by
    intro H hH i
    unfold IsExternal
    simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
    rw [hfil H hH i]
    cases x S H i
    · simp
    · simp only [if_true, Bool.true_eq_false, iff_false]
      rw [card_union_of_disjoint (by simp [(nb_ne H i).symm])]
      simp
  rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    Nat.cast_inj]
  symm
  refine Finset.card_bij (fun a ha => s(⟨corner a.1 a.2, corner_mem_vertices (by
      simp only [mem_filter, mem_product] at ha; exact ha.1.1) _⟩,
      ⟨corner a.1 (a.2 + 1), corner_mem_vertices (by
      simp only [mem_filter, mem_product] at ha; exact ha.1.1) _⟩)) ?_ ?_ ?_
  · rintro ⟨H, i⟩ ha
    simp only [mem_filter, mem_product, mem_univ, and_true, Bool.and_eq_true,
      Bool.not_eq_true'] at ha
    obtain ⟨hH, h1, h2⟩ := ha
    simp only [mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact ⟨⟨(latticeAdj_corner _ _ _).2 (by simp), H, hH, corner_mem H i, corner_mem H (i + 1)⟩,
      (hext H hH i).2 h1, (hp H hH i).2 h2⟩
  · rintro ⟨H, i⟩ ha ⟨K, j⟩ hb hab
    simp only [mem_filter, mem_product, mem_univ, and_true, Bool.and_eq_true,
      Bool.not_eq_true'] at ha hb
    simp only [Sym2.eq_iff, Subtype.mk.injEq] at hab
    have hK : K = H := by
      have : corner H i ∈ corners K ∧ corner H (i + 1) ∈ corners K := by
        rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp [corner_mem]
      rcases (side_edge H K i).1 this with h | h
      · exact h
      · have := ha.2.1
        simp only [x, decide_eq_false_iff_not] at this
        exact absurd (h ▸ hb.1) this
    subst hK
    have hij : i = j := by
      rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact corner_injective _ h1
      · have h1 := corner_injective _ h1
        have h2 := corner_injective _ h2
        revert h1 h2; clear * -; revert i j; decide
    rw [hij]
  · intro s hs
    simp only [mem_filter, SimpleGraph.mem_edgeFinset] at hs
    obtain ⟨he, hE, hP⟩ := hs
    induction s using Sym2.ind with
    | _ v w =>
    obtain ⟨hvw, H, hH, h1, h2⟩ := he
    obtain ⟨v, hv⟩ := v
    obtain ⟨w, hw⟩ := w
    simp only at hvw h1 h2
    obtain ⟨i, rfl⟩ := mem_corners.1 h1
    obtain ⟨j, rfl⟩ := mem_corners.1 h2
    rcases (latticeAdj_corner H i _).1 hvw with h | h | h
    · have := corner_injective _ h
      subst this
      refine ⟨(H, i), ?_, rfl⟩
      simp only [mem_filter, mem_product, mem_univ, and_true, Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨hH, (hext H hH i).1 hE, (hp H hH i).1 hP⟩
    · have := corner_injective _ h
      have hi : i = j + 1 := by rw [this, sub_add_cancel]
      subst hi
      rw [Sym2.eq_swap] at hE hP
      refine ⟨(H, j), ?_, Sym2.eq_swap⟩
      simp only [mem_filter, mem_product, mem_univ, and_true, Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨hH, (hext H hH j).1 hE, (hp H hH j).1 hP⟩
    · exfalso
      have h3 := (outer_edge H H i).1 ⟨h1, h ▸ h2⟩
      rcases h3 with h3 | h3
      · exact nb_ne _ _ h3.symm
      · exact nb_ne _ _ h3.symm

/-- `e` as a sum over the sides of the hexagons. -/
lemma numExternal33_eq (S : Finset Hex) :
    (numExternal33 S : ℤ) = ∑ H ∈ S, ∑ i,
      if (!x S H i && (x S H (i - 1) && x S H (i + 1))) then 1 else 0 := by
  classical
  have := card_external S (fun s => ∀ v ∈ s, (graph S).degree v = 3)
    (fun H i => (x S H (i - 1) || x S H i) && (x S H i || x S H (i + 1))) (by
      intro H hH i
      simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
      rw [degree_corner hH, degree_corner hH, add_sub_cancel_right]
      cases x S H (i - 1) <;> cases x S H i <;> cases x S H (i + 1) <;> simp)
  rw [numExternal33]
  convert this using 5 with H hH i
  cases x S H (i - 1) <;> cases x S H i <;> cases x S H (i + 1) <;> simp

/-! ## Three labellings of the lattice with four labels -/

def al : Fin 3 → ZMod 4 := ![1, 1, 2]
def be : Fin 3 → ZMod 4 := ![2, 3, 3]
def de : Fin 3 → ZMod 4 := ![3, 2, 1]

/-- The three labellings. For `a = 0` it is `q + 2r` on `u q r` and `q + 2r + 3` on `d q r`; the
other two are `q + 3r`, `q + 3r + 2` and `2q + 3r`, `2q + 3r + 1`, all modulo 4. -/
def label (a : Fin 3) : Vertex → ZMod 4
  | u q r => al a * q + be a * r
  | d q r => al a * q + be a * r + de a

def offCorner (a : Fin 3) : Fin 6 → ZMod 4 :=
  ![0, de a - al a, -al a, de a - al a - be a, -be a, de a - be a]

def offOuter (a : Fin 3) : Fin 6 → ZMod 4 :=
  ![de a, be a - al a, de a - 2 * al a, -al a - be a, de a - 2 * be a, al a - be a]

lemma label_corner (a : Fin 3) (H : Hex) (i : Fin 6) :
    label a (corner H i) = al a * H.1 + be a * H.2 + offCorner a i := by
  fin_cases i <;> simp [corner, label, offCorner] <;> ring

lemma label_outer (a : Fin 3) (H : Hex) (i : Fin 6) :
    label a (outer H i) = al a * H.1 + be a * H.2 + offOuter a i := by
  fin_cases i <;> simp [outer, label, offOuter] <;> ring

/-- Each label occurs at a vertex or at one of its neighbours. -/
lemma label_exists (a : Fin 3) (j : ZMod 4) (H : Hex) (i : Fin 6) :
    label a (corner H i) = j ∨ label a (corner H (i + 1)) = j ∨ label a (corner H (i - 1)) = j ∨
      label a (outer H i) = j := by
  simp only [label_corner, label_outer]
  generalize al a * (H.1 : ZMod 4) + be a * (H.2 : ZMod 4) = t
  revert a j i t
  decide

/-- Three consecutive corners of a hexagon have no outer neighbour with the label `j`. (The middle
one of them has the label `j`.) -/
lemma label_gap (a : Fin 3) (j : ZMod 4) (H : Hex) :
    ∃ i, label a (outer H i) ≠ j ∧ label a (outer H (i + 1)) ≠ j ∧
      label a (outer H (i - 1)) ≠ j := by
  simp only [label_outer]
  generalize al a * (H.1 : ZMod 4) + be a * (H.2 : ZMod 4) = t
  revert a j t
  decide

/-- The outer neighbours of two consecutive corners have equal labels in two of the three
labellings. -/
lemma label_pair (H : Hex) (i : Fin 6) :
    ∑ a : Fin 3, (if label a (outer H i) = label a (outer H (i + 1)) then 1 else 0 : ℤ) = 2 := by
  simp only [label_outer, add_right_inj]
  revert i
  decide

/-! ## The dominating sets -/

/-- Gaps in a hexagon: if `f` marks some corners of a hexagon and three consecutive ones are not
marked, then the marked corners can be dominated by (marked corners) - (marked sides) corners. -/
lemma gap_lemma : ∀ f : Fin 6 → Bool,
    (∃ i, f i = false ∧ f (i + 1) = false ∧ f (i - 1) = false) →
    ∃ R : Finset (Fin 6), (∀ i, f i = true → i ∈ R ∨ i + 1 ∈ R ∨ i - 1 ∈ R) ∧
      R.card + (univ.filter fun i => f i = true ∧ f (i + 1) = true).card
        ≤ (univ.filter fun i => f i = true).card := by
  decide +kernel

lemma dominationNumber_le_card {α : Type*} {G : SimpleGraph α} {D : Finset α}
    (h : IsDominating G D) : dominationNumber G ≤ D.card :=
  Nat.sInf_le ⟨D, h, rfl⟩

/-- A set of lattice vertices gives a bound for the domination number. -/
lemma dominationNumber_le_of_subset (S : Finset Hex) (D : Finset Vertex)
    (h : ∀ v ∈ vertices S, v ∈ D ∨ ∃ w ∈ D, LatticeAdj v w ∧
      ∃ H ∈ S, v ∈ corners H ∧ w ∈ corners H) :
    dominationNumber (graph S) ≤ D.card := by
  have h1 : IsDominating (graph S) (D.subtype (· ∈ vertices S)) := by
    rintro ⟨v, hv⟩
    rcases h v hv with h | ⟨w, hw, hvw, H, hH, h1, h2⟩
    · left; simpa using h
    · exact Or.inr ⟨⟨w, mem_biUnion.2 ⟨H, hH, h2⟩⟩, by simpa using hw, hvw, H, hH, h1, h2⟩
  refine (dominationNumber_le_card h1).trans ?_
  rw [Finset.card_subtype]
  exact Finset.card_filter_le _ _

/-- The corner `i` of `H` has degree 2 and its missing neighbour has the label `j`. -/
def gap (S : Finset Hex) (a : Fin 3) (j : ZMod 4) (H : Hex) (i : Fin 6) : Bool :=
  !x S H (i - 1) && !x S H i && decide (label a (outer H i) = j)

/-- The bound from one of the twelve choices. -/
lemma dominationNumber_le_choice (S : Finset Hex) (a : Fin 3) (j : ZMod 4) :
    (dominationNumber (graph S) : ℤ) ≤ ((vertices S).filter fun v => label a v = j).card +
      ∑ H ∈ S, ((univ.filter fun i => gap S a j H i = true).card -
        (univ.filter fun i => gap S a j H i = true ∧ gap S a j H (i + 1) = true).card : ℤ) := by
  have hR : ∀ H, ∃ R : Finset (Fin 6),
      (∀ i, gap S a j H i = true → i ∈ R ∨ i + 1 ∈ R ∨ i - 1 ∈ R) ∧
      R.card + (univ.filter fun i => gap S a j H i = true ∧ gap S a j H (i + 1) = true).card
        ≤ (univ.filter fun i => gap S a j H i = true).card := by
    intro H
    refine gap_lemma (gap S a j H) ?_
    obtain ⟨i, h1, h2, h3⟩ := label_gap a j H
    exact ⟨i, by simp [gap, h1], by simp [gap, h2], by simp [gap, h3]⟩
  choose R hR1 hR2 using hR
  have h := dominationNumber_le_of_subset S
    (((vertices S).filter fun v => label a v = j) ∪ S.biUnion fun H => (R H).image (corner H)) (by
      intro v hv
      obtain ⟨H, hH, i, rfl⟩ := mem_vertices.1 hv
      have hin : ∀ k ∈ R H, corner H k ∈ (((vertices S).filter fun v => label a v = j) ∪
          S.biUnion fun H => (R H).image (corner H)) := fun k hk =>
        mem_union_right _ (mem_biUnion.2 ⟨H, hH, mem_image_of_mem _ hk⟩)
      have hadj := fun w => latticeAdj_corner H i w
      rcases label_exists a j H i with h | h | h | h
      · exact Or.inl (mem_union_left _ (mem_filter.2 ⟨hv, h⟩))
      · exact Or.inr ⟨corner H (i + 1),
          mem_union_left _ (mem_filter.2 ⟨corner_mem_vertices hH _, h⟩),
          (hadj _).2 (by simp), H, hH, corner_mem _ _, corner_mem _ _⟩
      · exact Or.inr ⟨corner H (i - 1),
          mem_union_left _ (mem_filter.2 ⟨corner_mem_vertices hH _, h⟩),
          (hadj _).2 (by simp), H, hH, corner_mem _ _, corner_mem _ _⟩
      · by_cases hx : ∃ K ∈ S, K = nb H (i - 1) ∨ K = nb H i
        · obtain ⟨K, hK, hK'⟩ := hx
          obtain ⟨h1, h2⟩ := (outer_edge H K i).2 hK'
          exact Or.inr ⟨outer H i,
            mem_union_left _ (mem_filter.2 ⟨mem_biUnion.2 ⟨K, hK, h2⟩, h⟩),
            (hadj _).2 (by simp), K, hK, h1, h2⟩
        · have h1 : nb H (i - 1) ∉ S := fun h => hx ⟨_, h, Or.inl rfl⟩
          have h2 : nb H i ∉ S := fun h => hx ⟨_, h, Or.inr rfl⟩
          rcases hR1 H i (by simp [gap, x, h1, h2, h]) with h | h | h
          · exact Or.inl (hin _ h)
          · exact Or.inr ⟨_, hin _ h, (hadj _).2 (by simp), H, hH, corner_mem _ _, corner_mem _ _⟩
          · exact Or.inr ⟨_, hin _ h, (hadj _).2 (by simp), H, hH, corner_mem _ _, corner_mem _ _⟩)
  have h1 : (S.biUnion fun H => (R H).image (corner H)).card ≤ ∑ H ∈ S, (R H).card :=
    card_biUnion_le.trans (Finset.sum_le_sum fun H _ => card_image_le)
  have h2 := h.trans ((card_union_le _ _).trans (Nat.add_le_add_left h1 _))
  have h3 : ((∑ H ∈ S, (R H).card : ℕ) : ℤ) ≤
      ∑ H ∈ S, ((univ.filter fun i => gap S a j H i = true).card -
        (univ.filter fun i => gap S a j H i = true ∧ gap S a j H (i + 1) = true).card : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun H _ => ?_
    have := hR2 H
    omega
  zify at h2
  push_cast at h2 h3
  linarith

/-- Two consecutive gaps, summed over the four labels. -/
lemma pair_count : ∀ (b c d : Bool) (s t : ZMod 4),
    ∑ j : ZMod 4, (((if (!b && !c && decide (s = j)) = true then 1 else 0 : ℕ) : ℤ)) -
      ∑ j : ZMod 4, (((if (!b && !c && decide (s = j)) = true ∧
        (!c && !d && decide (t = j)) = true then 1 else 0 : ℕ) : ℤ))
    = (if (!b && !c) = true then 1 else 0) -
        (if (!b && !c && !d) = true then 1 else 0) * (if s = t then 1 else 0) := by
  decide +kernel

/-- The sum over the twelve choices. -/
lemma twelve_mul_dominationNumber_le (S : Finset Hex) :
    12 * (dominationNumber (graph S) : ℤ) ≤ 3 * (vertices S).card +
      ∑ H ∈ S, ∑ i, (3 * (if (!x S H (i - 1) && !x S H i) then 1 else 0) -
        2 * (if (!x S H (i - 1) && !x S H i && !x S H (i + 1)) then 1 else 0) : ℤ) := by
  have h := Finset.sum_le_sum fun (a : Fin 3) (_ : a ∈ univ) =>
    Finset.sum_le_sum fun (j : ZMod 4) (_ : j ∈ univ) => dominationNumber_le_choice S a j
  have hl : ∑ _a : Fin 3, ∑ _j : ZMod 4, (dominationNumber (graph S) : ℤ)
      = 12 * (dominationNumber (graph S) : ℤ) := by
    simp only [Finset.sum_const, card_univ, Fintype.card_fin, ZMod.card, nsmul_eq_mul]
    push_cast; ring
  rw [hl] at h
  refine h.trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib]
  congr 1
  · have : ∀ a : Fin 3, ∑ j : ZMod 4, (((vertices S).filter fun v => label a v = j).card : ℤ)
        = (vertices S).card := by
      intro a
      rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)]
    simp [this]
  · have h1 : ∀ a : Fin 3, ∑ j : ZMod 4, ∑ H ∈ S,
        ((univ.filter fun i => gap S a j H i = true).card -
        (univ.filter fun i => gap S a j H i = true ∧ gap S a j H (i + 1) = true).card : ℤ)
        = ∑ H ∈ S, ∑ i, ((if (!x S H (i - 1) && !x S H i) then 1 else 0) -
          (if (!x S H (i - 1) && !x S H i && !x S H (i + 1)) then 1 else 0) *
            (if label a (outer H i) = label a (outer H (i + 1)) then 1 else 0) : ℤ) := by
      intro a
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun H _ => ?_
      simp only [Finset.card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_sub_distrib]
      simp only [gap, add_sub_cancel_right]
      exact pair_count _ _ _ _ _
    rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_comm]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, label_pair]
    simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring

/-! ## The main theorem -/

/-- The counting, hexagon by hexagon. -/
lemma local_identity : ∀ y : Fin 6 → Bool, ∑ i,
    ((if y (i - 1) then (if y i then 2 else 3) else (if y i then 3 else 6)) +
      2 * (3 * (if (!y (i - 1) && !y i) then 1 else 0) -
        2 * (if (!y (i - 1) && !y i && !y (i + 1)) then 1 else 0)) -
      (if y (i - 1) then (if y i then 6 else 9) else (if y i then 9 else 12)) + 4 +
      4 * (if (!y i && (y (i - 1) && y (i + 1))) then 1 else 0) : ℤ) = 0 := by
  decide +kernel

/-- **Main theorem.** For the graph of any finite set of `h` hexagons with `m` edges and `e`
external edges with both ends of degree 3, `6 γ ≤ 3 m - 6 h - e`. -/
theorem six_mul_dominationNumber_le (S : Finset Hex) :
    6 * (dominationNumber (graph S) : ℤ)
      ≤ 3 * (graph S).edgeFinset.card - 6 * S.card - numExternal33 S := by
  have h1 := twelve_mul_dominationNumber_le S
  have h2 := six_mul_card_vertices S
  have h3 := twelve_mul_card_edges S
  have h4 := numExternal33_eq S
  have h5 := Finset.sum_congr rfl fun H (_ : H ∈ S) => local_identity (x S H)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h1 h5
  simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero] at h5
  rw [← h2, ← h3, ← h4] at h5
  push_cast at h5
  linarith

/-- The question of Hutchinson, Kamat, Larson, Mehta, Muncy and Van Cleemput (MATCH 80 (2018),
p. 832): `γ ≤ m/2 - h`. It was asked for benzenoids; here it is proved for every finite set of
hexagons, connected or not, with or without holes, so benzenoids are a special case. -/
theorem dominationNumber_le (S : Finset Hex) :
    (dominationNumber (graph S) : ℚ) ≤ (graph S).edgeFinset.card / 2 - S.card := by
  have h : (6 * (dominationNumber (graph S) : ℤ) : ℚ)
      ≤ ((3 * (graph S).edgeFinset.card - 6 * S.card - numExternal33 S : ℤ) : ℚ) := by
    exact_mod_cast six_mul_dominationNumber_le S
  push_cast at h
  have : (0 : ℚ) ≤ numExternal33 S := Nat.cast_nonneg _
  linarith

/-- The main theorem as printed in the paper: `γ ≤ m/2 - h - e/6`. -/
theorem dominationNumber_le_strong (S : Finset Hex) :
    (dominationNumber (graph S) : ℚ)
      ≤ (graph S).edgeFinset.card / 2 - S.card - numExternal33 S / 6 := by
  have h : (6 * (dominationNumber (graph S) : ℤ) : ℚ)
      ≤ ((3 * (graph S).edgeFinset.card - 6 * S.card - numExternal33 S : ℤ) : ℚ) := by
    exact_mod_cast six_mul_dominationNumber_le S
  push_cast at h
  linarith

/-- The question in its original form, for benzenoids. The hypothesis is not used. -/
theorem benzenoid_dominationNumber_le (S : Finset Hex) (_ : IsBenzenoid S) :
    (dominationNumber (graph S) : ℚ) ≤ (graph S).edgeFinset.card / 2 - S.card :=
  dominationNumber_le S

/-! ## A lower bound -/

lemma exists_dominating {α : Type*} [Fintype α] (G : SimpleGraph α) :
    ∃ D : Finset α, IsDominating G D ∧ D.card = dominationNumber G :=
  Nat.sInf_mem (s := {k | ∃ D : Finset α, IsDominating G D ∧ D.card = k})
    ⟨_, univ, fun v => Or.inl (mem_univ v), rfl⟩

/-- A vertex of degree `k` dominates `k + 1` vertices. -/
lemma card_le_sum_degree {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (D : Finset α) (h : IsDominating G D) :
    Fintype.card α ≤ ∑ v ∈ D, (G.degree v + 1) := by
  have h1 : (univ : Finset α) ⊆ D.biUnion fun v => insert v (G.neighborFinset v) := by
    intro v _
    rcases h v with h | ⟨w, hw, hvw⟩
    · exact mem_biUnion.2 ⟨v, h, mem_insert_self _ _⟩
    · exact mem_biUnion.2 ⟨w, hw, mem_insert_of_mem (by simpa using hvw.symm)⟩
  rw [← card_univ]
  refine (card_le_card h1).trans (card_biUnion_le.trans (Finset.sum_le_sum fun v _ => ?_))
  exact (card_insert_le _ _).trans (by simp)

/-- `one i` marks the side `i` only. -/
def one (i : Fin 6) : Fin 6 → Bool := fun k => decide (k = i)

/-- The end hexagons: those with exactly one neighbour in `S`. -/
def ends (S : Finset Hex) : Finset Hex := S.filter fun H => ∃ i, x S H = one i

/-- The two-line count: `n + (number of end hexagons) ≤ 4 γ`. -/
lemma card_add_ends_le (S : Finset Hex) :
    (vertices S).card + (ends S).card ≤ 4 * dominationNumber (graph S) := by
  obtain ⟨D, hD, hc⟩ := exists_dominating (graph S)
  have h1 := card_le_sum_degree _ D hD
  rw [Fintype.card_coe] at h1
  have h2 : ∀ H ∈ ends S, ∃ v : vertices S, v ∈ D ∧ (v : Vertex) ∈ corners H ∧
      mult S v = 1 := by
    intro H hH
    obtain ⟨hH, i, hi⟩ := mem_filter.1 hH
    have hm : ∀ k : Fin 6, k = i + 2 ∨ k = i + 3 ∨ k = i + 4 ∨ k = i + 5 →
        x S H (k - 1) = false ∧ x S H k = false := by
      rw [hi]; unfold one; clear * -; revert i; decide
    have hm' : ∀ k : Fin 6, k = i + 2 ∨ k = i + 3 ∨ k = i + 4 ∨ k = i + 5 →
        mult S (corner H k) = 1 := by
      intro k hk
      rw [mult_corner hH, (hm k hk).1, (hm k hk).2]; rfl
    rcases hD ⟨corner H (i + 3), corner_mem_vertices hH _⟩ with h | ⟨⟨w, hw⟩, hwD, h, K, hK, h3, h4⟩
    · exact ⟨_, h, corner_mem H (i + 3), hm' (i + 3) (Or.inr (Or.inl rfl))⟩
    · rcases (latticeAdj_corner H (i + 3) w).1 h with rfl | rfl | rfl
      · exact ⟨_, hwD, corner_mem H (i + 3 + 1), hm' (i + 3 + 1) (by clear * -; revert i; decide)⟩
      · exact ⟨_, hwD, corner_mem H (i + 3 - 1), hm' (i + 3 - 1) (by clear * -; revert i; decide)⟩
      · exfalso
        have h5 := hm (i + 3) (Or.inr (Or.inl rfl))
        simp only [x, decide_eq_false_iff_not] at h5
        rcases (outer_edge H K (i + 3)).1 ⟨h3, h4⟩ with rfl | rfl
        · exact h5.1 hK
        · exact h5.2 hK
  have h3 : (ends S).card ≤ (D.filter fun v : vertices S => mult S v = 1).card := by
    refine card_le_card_of_forall_subsingleton
      (fun (H : Hex) (v : vertices S) => (v : Vertex) ∈ corners H) (fun H hH => ?_) ?_
    · obtain ⟨v, h1, h2, h3⟩ := h2 H hH
      exact ⟨v, mem_filter.2 ⟨h1, h3⟩, h2⟩
    · rintro v hv H ⟨hH, hvH⟩ K ⟨hK, hvK⟩
      have h4 := (mem_filter.1 hv).2
      rw [mult, card_eq_one] at h4
      obtain ⟨L, hL⟩ := h4
      have h5 : H ∈ ({L} : Finset Hex) := hL ▸ mem_filter.2 ⟨(mem_filter.1 hH).1, hvH⟩
      have h6 : K ∈ ({L} : Finset Hex) := hL ▸ mem_filter.2 ⟨(mem_filter.1 hK).1, hvK⟩
      rw [mem_singleton.1 h5, mem_singleton.1 h6]
  have h4 : ∑ v ∈ D, ((graph S).degree v + 1) + (D.filter fun v : vertices S => mult S v = 1).card
      = 4 * D.card := by
    rw [card_filter, ← Finset.sum_add_distrib, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [degree_eq]; split_ifs <;> rfl
  rw [← hc]
  omega

/-- `n₂₃` as a sum over the sides of the hexagons. -/
lemma numEdges23_eq (S : Finset Hex) :
    (numEdges23 S : ℤ) = ∑ H ∈ S, ∑ i,
      if (!x S H i && (x S H (i - 1) ^^ x S H (i + 1))) then 1 else 0 := by
  classical
  have := card_external S
    (fun s => ∃ v w, s = s(v, w) ∧ (graph S).degree v = 2 ∧ (graph S).degree w = 3)
    (fun H i => ((x S H (i - 1) || x S H i) ^^ (x S H i || x S H (i + 1)))) (by
      intro H hH i
      have h1 := degree_corner hH i (corner_mem_vertices hH i)
      have h2 := degree_corner hH (i + 1) (corner_mem_vertices hH (i + 1))
      rw [add_sub_cancel_right] at h2
      constructor
      · rintro ⟨v, w, h, hv, hw⟩
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert hv hw <;> rw [h1, h2] <;>
          cases x S H (i - 1) <;> cases x S H i <;> cases x S H (i + 1) <;> simp
      · intro h
        by_cases h3 : (x S H (i - 1) || x S H i) = true
        · refine ⟨_, _, Sym2.eq_swap, ?_, ?_⟩
          · rw [h2]; revert h h3
            cases x S H (i - 1) <;> cases x S H i <;> cases x S H (i + 1) <;> simp
          · rw [h1]; revert h h3
            cases x S H (i - 1) <;> cases x S H i <;> cases x S H (i + 1) <;> simp
        · refine ⟨_, _, rfl, ?_, ?_⟩
          · rw [h1]; revert h h3
            cases x S H (i - 1) <;> cases x S H i <;> cases x S H (i + 1) <;> simp
          · rw [h2]; revert h h3
            cases x S H (i - 1) <;> cases x S H i <;> cases x S H (i + 1) <;> simp)
  rw [numEdges23]
  have hE : ((graph S).edgeFinset.filter fun s => IsExternal S s ∧
        ∃ v w, s = s(v, w) ∧ (graph S).degree v = 2 ∧ (graph S).degree w = 3)
      = (graph S).edgeFinset.filter fun s =>
        ∃ v w, s = s(v, w) ∧ (graph S).degree v = 2 ∧ (graph S).degree w = 3 := by
    refine Finset.filter_congr fun s hs => and_iff_right_iff_imp.2 ?_
    rintro ⟨v, w, rfl, hv, _⟩
    rw [SimpleGraph.mem_edgeFinset] at hs
    obtain ⟨_, H, hH, h1, h2⟩ := hs
    have hv1 : mult S v = 1 := by
      rw [degree_eq] at hv; by_contra h; simp [h] at hv
    have h3 : 0 < (S.filter fun H => ∀ z ∈ s(v, w), (z : Vertex) ∈ corners H).card :=
      card_pos.2 ⟨H, mem_filter.2 ⟨hH, by simp [h1, h2]⟩⟩
    have h4 : (S.filter fun H => ∀ z ∈ s(v, w), (z : Vertex) ∈ corners H).card ≤ mult S v :=
      card_le_card fun K hK => mem_filter.2
        ⟨(mem_filter.1 hK).1, (mem_filter.1 hK).2 v (by simp)⟩
    unfold IsExternal
    omega
  rw [← hE]
  convert this using 5 with H hH i
  cases x S H (i - 1) <;> cases x S H i <;> cases x S H (i + 1) <;> simp

/-- A check of the definitions: one hexagon has domination number 2. -/
lemma dominationNumber_one_hexagon : dominationNumber (graph {(0, 0)}) = 2 := by
  apply le_antisymm
  · have h := six_mul_dominationNumber_le {(0, 0)}
    have h2 := twelve_mul_card_edges {(0, 0)}
    have h3 : (∑ H ∈ ({(0, 0)} : Finset Hex), ∑ i,
      (if x {(0, 0)} H (i - 1) then (if x {(0, 0)} H i then 6 else 9)
        else (if x {(0, 0)} H i then 9 else 12)) : ℤ) = 72 := by decide
    rw [h3] at h2
    rw [card_singleton] at h
    omega
  · have h := card_add_ends_le {(0, 0)}
    have h2 : (vertices {(0, 0)}).card = 6 := by decide
    omega

/-! ## The combs `B(s)` -/

lemma mem_comb (s : ℕ) (q r : ℤ) : (q, r) ∈ comb s ↔
    (q = r ∧ 0 ≤ 2 * r ∧ 2 * r ≤ s + 1) ∨ (q = r + 1 ∧ 0 ≤ 2 * r + 1 ∧ 2 * r + 1 ≤ s + 1) ∨
    (q = r - 2 ∧ 1 ≤ 2 * r - 2 ∧ 2 * r - 2 ≤ s) ∨ (q = r + 3 ∧ 1 ≤ 2 * r + 3 ∧ 2 * r + 3 ≤ s) := by
  simp only [comb, mem_union, mem_image, mem_range, mem_Icc, spine, added]
  constructor
  · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
    · rw [Prod.mk.injEq] at h; omega
    · split_ifs at h <;> rw [Prod.mk.injEq] at h <;> omega
  · rintro (h | h | h | h)
    · exact Or.inl ⟨(2 * r).toNat, by omega, by rw [Prod.mk.injEq]; omega⟩
    · exact Or.inl ⟨(2 * r + 1).toNat, by omega, by rw [Prod.mk.injEq]; omega⟩
    · refine Or.inr ⟨(2 * r - 2).toNat, by omega, ?_⟩
      rw [if_pos (by omega), Prod.mk.injEq]; omega
    · refine Or.inr ⟨(2 * r + 3).toNat, by omega, ?_⟩
      rw [if_neg (by omega), Prod.mk.injEq]; omega

/-- The neighbours of the hexagons of the comb. -/
lemma x_spine_zero (s : ℕ) : x (comb s) (spine 0) = one 5 := by
  funext i
  fin_cases i <;> simp [x, nb, spine, one, mem_comb]

lemma x_spine_last (s : ℕ) : ∃ i, x (comb s) (spine (s + 1)) = one i := by
  rcases Nat.even_or_odd' s with ⟨k, rfl | rfl⟩
  · refine ⟨2, ?_⟩
    funext i
    fin_cases i <;> simp [x, nb, spine, one, mem_comb] <;> omega
  · refine ⟨3, ?_⟩
    funext i
    fin_cases i <;> simp [x, nb, spine, one, mem_comb] <;> omega

lemma x_spine_inner (s j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ s) :
    x (comb s) (spine j) = (fun i => decide (i.val % 2 = 1)) ∨
    x (comb s) (spine j) = (fun i => decide (i.val % 2 = 0)) := by
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · left
    funext i
    fin_cases i <;> simp [x, nb, spine, mem_comb] <;> omega
  · right
    funext i
    fin_cases i <;> simp [x, nb, spine, mem_comb] <;> omega

lemma x_added (s j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ s) :
    ∃ i, x (comb s) (added j) = one i := by
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · refine ⟨4, ?_⟩
    funext i
    fin_cases i <;> simp [x, nb, added, one, mem_comb] <;> omega
  · refine ⟨1, ?_⟩
    funext i
    fin_cases i <;> simp [x, nb, added, one, mem_comb] <;> omega

lemma spine_injective : Function.Injective spine := by
  intro i j h
  simp only [spine, Prod.mk.injEq] at h
  omega

lemma added_injective : Function.Injective added := by
  intro i j h
  simp only [added] at h
  split_ifs at h <;> rw [Prod.mk.injEq] at h <;> omega

/-- A sum over the comb: `s` inner hexagons and `s + 2` end hexagons. -/
lemma sum_comb (s : ℕ) (F : (Fin 6 → Bool) → ℤ) (a b : ℤ)
    (h1 : F (fun i => decide (i.val % 2 = 1)) = a) (h2 : F (fun i => decide (i.val % 2 = 0)) = a)
    (h3 : ∀ i, F (one i) = b) :
    ∑ H ∈ comb s, F (x (comb s) H) = s * a + (s + 2) * b := by
  have hd : Disjoint ((range (s + 2)).image spine) ((Icc 1 s).image added) := by
    rw [Finset.disjoint_left]
    rintro ⟨q, r⟩ h h'
    simp only [mem_image, spine, added] at h h'
    obtain ⟨i, _, h⟩ := h
    obtain ⟨j, _, h'⟩ := h'
    split_ifs at h' <;> rw [Prod.mk.injEq] at h h' <;> omega
  have e1 : ∑ H ∈ comb s, F (x (comb s) H) = ∑ H ∈ (range (s + 2)).image spine, F (x (comb s) H)
      + ∑ H ∈ (Icc 1 s).image added, F (x (comb s) H) := by
    rw [← Finset.sum_union hd]; rfl
  rw [e1, Finset.sum_image fun i _ j _ h => spine_injective h,
    Finset.sum_image fun i _ j _ h => added_injective h, Finset.sum_range_succ,
    Finset.sum_range_succ']
  have e2 : ∀ j ∈ range s, F (x (comb s) (spine (j + 1))) = a := by
    intro j hj
    have := mem_range.1 hj
    rcases x_spine_inner s (j + 1) (by omega) (by omega) with h | h <;> rw [h] <;> assumption
  have e3 : ∀ j ∈ Icc 1 s, F (x (comb s) (added j)) = b := by
    intro j hj
    obtain ⟨i, hi⟩ := x_added s j (mem_Icc.1 hj).1 (mem_Icc.1 hj).2
    rw [hi, h3]
  obtain ⟨i, hi⟩ := x_spine_last s
  rw [Finset.sum_congr rfl e2, Finset.sum_congr rfl e3, x_spine_zero, hi, h3, h3]
  simp
  ring

/-- `h = 2s + 2`. -/
lemma card_comb (s : ℕ) : (comb s).card = 2 * s + 2 := by
  have := sum_comb s (fun _ => 1) 1 1 rfl rfl fun _ => rfl
  simp at this
  omega

/-- `n = 8s + 10`. -/
lemma card_vertices_comb (s : ℕ) : (vertices (comb s)).card = 8 * s + 10 := by
  have h := six_mul_card_vertices (comb s)
  rw [sum_comb s (fun y => ∑ i, (if y (i - 1) then (if y i then 2 else 3) else
    (if y i then 3 else 6))) 18 30 (by decide) (by decide) (by decide)] at h
  omega

/-- `m = 10s + 11`. -/
lemma card_edges_comb (s : ℕ) : (graph (comb s)).edgeFinset.card = 10 * s + 11 := by
  have h := twelve_mul_card_edges (comb s)
  rw [sum_comb s (fun y => ∑ i, (if y (i - 1) then (if y i then 6 else 9) else
    (if y i then 9 else 12))) 54 66 (by decide) (by decide) (by decide)] at h
  omega

/-- `e = 3s`. -/
lemma numExternal33_comb (s : ℕ) : numExternal33 (comb s) = 3 * s := by
  have h := numExternal33_eq (comb s)
  rw [sum_comb s (fun y => ∑ i, if (!y i && (y (i - 1) && y (i + 1))) then 1 else 0) 3 0
    (by decide) (by decide) (by decide)] at h
  omega

/-- `n₂₃ = 2s + 4`. -/
lemma numEdges23_comb (s : ℕ) : numEdges23 (comb s) = 2 * s + 4 := by
  have h := numEdges23_eq (comb s)
  rw [sum_comb s (fun y => ∑ i, if (!y i && (y (i - 1) ^^ y (i + 1))) then 1 else 0) 0 2
    (by decide) (by decide) (by decide)] at h
  omega

lemma card_ends_comb (s : ℕ) : (ends (comb s)).card = s + 2 := by
  have h := sum_comb s (fun y => if ∃ i, y = one i then 1 else 0) 0 1
    (by decide) (by decide) (by decide)
  rw [ends, card_filter]
  zify
  rw [h]
  ring

/-- `4 γ(B(s)) ≥ 9s + 12`. -/
theorem comb_lower_bound (s : ℕ) : 9 * s + 12 ≤ 4 * dominationNumber (graph (comb s)) := by
  have h := card_add_ends_le (comb s)
  rw [card_vertices_comb, card_ends_comb] at h
  omega

theorem comb_isCatacondensed (s : ℕ) : IsCatacondensed (comb s) := by
  intro v
  change mult (comb s) v ≤ 2
  by_cases hv : v ∈ vertices (comb s)
  · obtain ⟨H, hH, i, rfl⟩ := mem_vertices.1 hv
    rw [mult_corner hH]
    have key : x (comb s) H (i - 1) = false ∨ x (comb s) H i = false := by
      have h1 : ∀ k i : Fin 6, one k (i - 1) = false ∨ one k i = false := by decide
      have h2 : ∀ i : Fin 6, decide ((i - 1).val % 2 = 1) = false ∨ decide (i.val % 2 = 1) = false := by
        decide
      have h3 : ∀ i : Fin 6, decide ((i - 1).val % 2 = 0) = false ∨ decide (i.val % 2 = 0) = false := by
        decide
      rcases mem_union.1 hH with h | h
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 h
        have hj := mem_range.1 hj
        rcases Nat.eq_zero_or_pos j with rfl | h0
        · rw [x_spine_zero]; exact h1 _ _
        · rcases Nat.lt_or_ge j (s + 1) with h' | h'
          · rcases x_spine_inner s j h0 (by omega) with h | h <;> rw [h]
            · exact h2 i
            · exact h3 i
          · obtain rfl : j = s + 1 := by omega
            obtain ⟨k, hk⟩ := x_spine_last s
            rw [hk]; exact h1 _ _
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 h
        obtain ⟨k, hk⟩ := x_added s j (mem_Icc.1 hj).1 (mem_Icc.1 hj).2
        rw [hk]; exact h1 _ _
    rcases key with h | h <;> rw [h]
    · cases x (comb s) H i <;> simp
    · cases x (comb s) H (i - 1) <;> simp
  · have : mult (comb s) v = 0 := by
      rw [mult, card_eq_zero, filter_eq_empty_iff]
      exact fun H hH h => hv (mem_biUnion.2 ⟨H, hH, h⟩)
    omega

/-! ### The combs are connected and have no holes -/

/-- `H` and `K` are joined by a path of hexagons in `T`. -/
def Joined (T : Set Hex) (H K : Hex) : Prop :=
  ∃ (h : H ∈ T) (k : K ∈ T), (hexGraph.induce T).Reachable ⟨H, h⟩ ⟨K, k⟩

lemma Joined.trans {T : Set Hex} {H K L : Hex} (h : Joined T H K) (k : Joined T K L) :
    Joined T H L := by
  obtain ⟨a, b, h⟩ := h
  obtain ⟨_, c, k⟩ := k
  exact ⟨a, c, h.trans k⟩

lemma Joined.symm {T : Set Hex} {H K : Hex} (h : Joined T H K) : Joined T K H := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨b, a, h.symm⟩

lemma Joined.refl {T : Set Hex} {H : Hex} (h : H ∈ T) : Joined T H H := ⟨h, h, .refl _⟩

lemma Joined.step {T : Set Hex} {H K : Hex} (h : H ∈ T) (k : K ∈ T) (hk : hexGraph.Adj H K) :
    Joined T H K := ⟨h, k, SimpleGraph.Adj.reachable hk⟩

lemma connected_of_joined {T : Set Hex} (O : Hex) (hO : O ∈ T) (h : ∀ H ∈ T, Joined T H O) :
    (hexGraph.induce T).Connected := by
  have : Nonempty T := ⟨⟨O, hO⟩⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨_, _, h1⟩ := h a a.2
  obtain ⟨_, _, h2⟩ := h b b.2
  exact h1.trans h2.symm

/-- A straight walk to the right. -/
lemma joined_right {T : Set Hex} (q r : ℤ) (n : ℕ) (h : ∀ i : ℕ, i ≤ n → (q + i, r) ∈ T) :
    Joined T (q, r) (q + n, r) := by
  induction n with
  | zero => simpa using Joined.refl (h 0 le_rfl)
  | succ n ih =>
    refine (ih fun i hi => h i (by omega)).trans (Joined.step (h n (by omega)) (h _ le_rfl) ?_)
    simp [hexGraph]

/-- A straight walk upwards. -/
lemma joined_up {T : Set Hex} (q r : ℤ) (n : ℕ) (h : ∀ i : ℕ, i ≤ n → (q, r + i) ∈ T) :
    Joined T (q, r) (q, r + n) := by
  induction n with
  | zero => simpa using Joined.refl (h 0 le_rfl)
  | succ n ih =>
    refine (ih fun i hi => h i (by omega)).trans (Joined.step (h n (by omega)) (h _ le_rfl) ?_)
    simp [hexGraph]

lemma joined_right' {T : Set Hex} (q q' r : ℤ) (hq : q ≤ q')
    (h : ∀ t, q ≤ t → t ≤ q' → (t, r) ∈ T) : Joined T (q, r) (q', r) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, q' = q + n := ⟨(q' - q).toNat, by omega⟩
  exact joined_right q r n fun i hi => h _ (by omega) (by omega)

lemma joined_up' {T : Set Hex} (q r r' : ℤ) (hr : r ≤ r')
    (h : ∀ t, r ≤ t → t ≤ r' → (q, t) ∈ T) : Joined T (q, r) (q, r') := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, r' = r + n := ⟨(r' - r).toNat, by omega⟩
  exact joined_up q r n fun i hi => h _ (by omega) (by omega)

lemma comb_connected (s : ℕ) : (hexGraph.induce {H | H ∈ comb s}).Connected := by
  have hmem : ∀ j, j < s + 2 → spine j ∈ comb s := fun j hj =>
    mem_union_left _ (mem_image_of_mem spine (mem_range.2 hj))
  have hs : ∀ j, j ≤ s + 1 → Joined {H | H ∈ comb s} (spine j) (spine 0) := by
    intro j
    induction j with
    | zero => exact fun _ => Joined.refl (by simp [spine, mem_comb]; omega)
    | succ j ih =>
      intro hj
      refine Joined.trans (Joined.step ?_ ?_ ?_) (ih (by omega))
      · exact Finset.mem_coe.2 (hmem (j + 1) (by omega))
      · exact Finset.mem_coe.2 (hmem j (by omega))
      · simp only [hexGraph, spine, mem_insert, mem_singleton, Prod.mk.injEq]
        omega
  refine connected_of_joined (spine 0) (hs 0 (by omega)).1 fun H hH => ?_
  rcases mem_union.1 (show H ∈ (range (s + 2)).image spine ∪ (Icc 1 s).image added from hH)
    with h | h
  · obtain ⟨j, hj, rfl⟩ := mem_image.1 h
    exact hs j (by have := mem_range.1 hj; omega)
  · obtain ⟨j, hj, rfl⟩ := mem_image.1 h
    have hj := mem_Icc.1 hj
    refine Joined.trans (Joined.step hH (hs j (by omega)).1 ?_) (hs j (by omega))
    simp only [hexGraph, spine, added, mem_insert, mem_singleton, Prod.mk.injEq]
    split_ifs <;> simp only <;> omega

lemma comb_no_holes (s : ℕ) : (hexGraph.induce {H | H ∉ comb s}).Connected := by
  have hT : ∀ q r : ℤ, (q, r) ∈ {H | H ∉ comb s} ↔ ¬ _ := fun q r => not_congr (mem_comb s q r)
  -- the side `q - r ≥ 4`
  have hR : ∀ q r : ℤ, 4 ≤ q - r → Joined {H | H ∉ comb s} (q, r) (-1, -5) := by
    intro q r h
    have a := joined_right' (T := {H | H ∉ comb s}) q (max q (-1)) r (by omega)
      fun t _ _ => (hT _ _).2 (by omega)
    have b := joined_up' (T := {H | H ∉ comb s}) (max q (-1)) (min r (-5)) r (by omega)
      fun t _ _ => (hT _ _).2 (by omega)
    have c := joined_up' (T := {H | H ∉ comb s}) (max q (-1)) (min r (-5)) (-5) (by omega)
      fun t _ _ => (hT _ _).2 (by omega)
    have d := joined_right' (T := {H | H ∉ comb s}) (-1) (max q (-1)) (-5) (by omega)
      fun t _ _ => (hT _ _).2 (by omega)
    exact a.trans (b.symm.trans (c.trans d.symm))
  -- the side `q - r ≤ -3`
  have hL : ∀ q r : ℤ, q - r ≤ -3 → Joined {H | H ∉ comb s} (q, r) (-1, -5) := by
    intro q r h
    have a := joined_right' (T := {H | H ∉ comb s}) (min q (-8)) q r (by omega)
      fun t _ _ => (hT _ _).2 (by omega)
    have b := joined_up' (T := {H | H ∉ comb s}) (min q (-8)) r (max r (-5)) (by omega)
      fun t _ _ => (hT _ _).2 (by omega)
    have c := joined_up' (T := {H | H ∉ comb s}) (min q (-8)) (-5) (max r (-5)) (by omega)
      fun t _ _ => (hT _ _).2 (by omega)
    have d := joined_right' (T := {H | H ∉ comb s}) (min q (-8)) (-1) (-5) (by omega)
      fun t _ _ => (hT _ _).2 (by omega)
    exact a.symm.trans (b.trans (c.symm.trans d))
  have step : ∀ q r q' r' : ℤ, (q, r) ∉ comb s → (q', r') ∉ comb s → hexGraph.Adj (q, r) (q', r') →
      Joined {H | H ∉ comb s} (q', r') (-1, -5) → Joined {H | H ∉ comb s} (q, r) (-1, -5) :=
    fun q r q' r' h h' ha hj => (Joined.step h h' ha).trans hj
  refine connected_of_joined (-1, -5) (hR _ _ (by omega)).1 ?_
  rintro ⟨q, r⟩ hH
  have hH' := (hT q r).1 hH
  by_cases h1 : 4 ≤ q - r
  · exact hR _ _ h1
  by_cases h2 : q - r ≤ -3
  · exact hL _ _ h2
  have hw : q = r + 3 ∨ q = r + 2 ∨ q = r + 1 ∨ q = r ∨ q = r - 1 ∨ q = r - 2 := by omega
  have hc : ∀ a b : ℤ, ¬ _ → (a, b) ∉ comb s := fun a b h => (hT a b).2 h
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact step _ _ (r + 3 + 1) r hH (hc _ _ (by omega)) (by simp [hexGraph]) (hR _ _ (by omega))
  · exact step _ _ (r + 2 + 1) (r - 1) hH (hc _ _ (by omega)) (by simp [hexGraph])
      (hR _ _ (by omega))
  · refine step _ _ (r + 1 + 1) (r - 1) hH (hc _ _ (by omega)) (by simp [hexGraph]) ?_
    exact step _ _ (r + 1 + 1 + 1) (r - 1) (hc _ _ (by omega)) (hc _ _ (by omega))
      (by simp [hexGraph]) (hR _ _ (by omega))
  · refine step _ _ (q - 1) (q + 1) hH (hc _ _ (by omega)) (by simp [hexGraph]) ?_
    exact step _ _ (q - 1 - 1) (q + 1) (hc _ _ (by omega)) (hc _ _ (by omega))
      (by simp [hexGraph]) (hL _ _ (by omega))
  · exact step _ _ (r - 1 - 1) (r + 1) hH (hc _ _ (by omega)) (by simp [hexGraph])
      (hL _ _ (by omega))
  · exact step _ _ (r - 2 - 1) r hH (hc _ _ (by omega)) (by simp [hexGraph]) (hL _ _ (by omega))

theorem comb_isBenzenoid (s : ℕ) : IsBenzenoid (comb s) := ⟨comb_connected s, comb_no_holes s⟩

/-! ## Numbers 3 and 5 of the list are false -/

/-- For every `s ≥ 9` the comb `B(s)` is a catacondensed benzenoid for which both
`γ ≤ m/2 - e` (no. 3) and `γ ≤ max(h, n₂₃) + 1` (no. 5) fail. -/
theorem comb_counterexample (s : ℕ) (hs : 9 ≤ s) :
    IsBenzenoid (comb s) ∧ IsCatacondensed (comb s) ∧
    ((graph (comb s)).edgeFinset.card / 2 - numExternal33 (comb s) : ℚ)
      < dominationNumber (graph (comb s)) ∧
    max (comb s).card (numEdges23 (comb s)) + 1 < dominationNumber (graph (comb s)) := by
  have h := comb_lower_bound s
  refine ⟨comb_isBenzenoid s, comb_isCatacondensed s, ?_, ?_⟩
  · rw [card_edges_comb, numExternal33_comb]
    have h1 : 4 * s + 12 ≤ 2 * dominationNumber (graph (comb s)) := by omega
    have h2 : (4 * s + 12 : ℚ) ≤ 2 * dominationNumber (graph (comb s)) := by exact_mod_cast h1
    push_cast
    linarith
  · rw [card_comb, numEdges23_comb]
    omega

/-- The 26 black vertices: a dominating set of `B(10)`. -/
def combDominating : Finset Vertex :=
  {d (-1) (-1), d 0 1, d 0 3, d 1 (-1), d 1 4, d 2 1, d 3 (-1), d 3 1, d 3 4, d 3 6, d 4 2, d 5 4,
    d 6 2, u (-1) 2, u 0 0, u 1 2, u 2 (-2), u 2 0, u 2 3, u 2 5, u 3 3, u 4 0, u 4 5, u 5 1, u 5 3,
    u 6 5}

lemma combDominating_spec : ∀ H ∈ comb 10, ∀ i : Fin 6,
    corner H i ∈ combDominating ∨ corner H (i + 1) ∈ combDominating ∨
    corner H (i - 1) ∈ combDominating ∨
    (outer H i ∈ combDominating ∧ (nb H (i - 1) ∈ comb 10 ∨ nb H i ∈ comb 10)) := by
  decide +kernel

/-- `γ(B(10)) = 26`. -/
theorem dominationNumber_comb_ten : dominationNumber (graph (comb 10)) = 26 := by
  apply le_antisymm
  · refine (dominationNumber_le_of_subset (comb 10) combDominating ?_).trans (by decide)
    intro v hv
    obtain ⟨H, hH, i, rfl⟩ := mem_vertices.1 hv
    have hadj := fun w => latticeAdj_corner H i w
    rcases combDominating_spec H hH i with h | h | h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨_, h, (hadj _).2 (Or.inl rfl), H, hH, corner_mem H i, corner_mem H (i + 1)⟩
    · exact Or.inr ⟨_, h, (hadj _).2 (Or.inr (Or.inl rfl)), H, hH, corner_mem H i,
        corner_mem H (i - 1)⟩
    · have : ∃ K ∈ comb 10, K = nb H (i - 1) ∨ K = nb H i := by
        rcases h' with h' | h'
        · exact ⟨_, h', Or.inl rfl⟩
        · exact ⟨_, h', Or.inr rfl⟩
      obtain ⟨K, hK, hK'⟩ := this
      obtain ⟨h1, h2⟩ := (outer_edge H K i).2 hK'
      exact Or.inr ⟨_, h, (hadj _).2 (Or.inr (Or.inr rfl)), K, hK, h1, h2⟩
  · have := comb_lower_bound 10
    omega

/-- `B(10)` is a catacondensed benzenoid with 22 hexagons, `γ = 26`, `m/2 - e = 25.5` and
`max(h, n₂₃) + 1 = 25`. -/
theorem comb_ten :
    IsBenzenoid (comb 10) ∧ IsCatacondensed (comb 10) ∧ (comb 10).card = 22 ∧
    dominationNumber (graph (comb 10)) = 26 ∧
    ((graph (comb 10)).edgeFinset.card / 2 - numExternal33 (comb 10) : ℚ) = 25.5 ∧
    max (comb 10).card (numEdges23 (comb 10)) + 1 = 25 := by
  refine ⟨comb_isBenzenoid 10, comb_isCatacondensed 10, card_comb 10, dominationNumber_comb_ten,
    ?_, ?_⟩
  · rw [card_edges_comb, numExternal33_comb]; norm_num
  · rw [card_comb, numEdges23_comb]; norm_num

/-- No. 3 of the list, `γ ≤ m/2 - e`, does not hold for all benzenoids. -/
theorem number_three_false : ¬ ∀ S : Finset Hex, IsBenzenoid S →
    (dominationNumber (graph S) : ℚ) ≤ (graph S).edgeFinset.card / 2 - numExternal33 S :=
  fun h => absurd (h _ (comb_isBenzenoid 9)) (not_le.2 (comb_counterexample 9 le_rfl).2.2.1)

/-- No. 5 of the list, `γ ≤ max(h, n₂₃) + 1`, does not hold for all benzenoids. -/
theorem number_five_false : ¬ ∀ S : Finset Hex, IsBenzenoid S →
    dominationNumber (graph S) ≤ max S.card (numEdges23 S) + 1 :=
  fun h => absurd (h _ (comb_isBenzenoid 9)) (not_le.2 (comb_counterexample 9 le_rfl).2.2.2)

end Benzenoid

#print axioms Benzenoid.six_mul_dominationNumber_le
#print axioms Benzenoid.dominationNumber_le_strong
#print axioms Benzenoid.dominationNumber_le
#print axioms Benzenoid.benzenoid_dominationNumber_le
#print axioms Benzenoid.comb_lower_bound
#print axioms Benzenoid.comb_counterexample
#print axioms Benzenoid.comb_ten
#print axioms Benzenoid.number_three_false
#print axioms Benzenoid.number_five_false
