import Mathlib

/-!
# Domination numbers of a graph and its complement, and the matching number

`domination_matching`: (γ(G) − 1)(γ(Gᶜ) − 1) ≤ μ(G) for every finite graph G (conjectured by D. Marcu, 1993).
`domination_order`: 2(γ(G) − 1)(γ(Gᶜ) − 1) ≤ n for every graph with n vertices.
`rook_equality`: equality in the first statement for the 3 × 3 rook graph.
The three definitions `Dominates`, `dominationNumber`, `matchingNumber` stand near the end.
-/

set_option linter.unusedSectionVars false

namespace DominationMatching
open SimpleGraph Finset
universe u
variable {V : Type u}

/-- every set of at most `k` vertices has a common neighbour -/
def CN (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ T : Finset V, T.card ≤ k → ∃ w, ∀ t ∈ T, G.Adj t w

variable [Fintype V] [DecidableEq V]

theorem chain (G : SimpleGraph V) {p : ℕ} (hH : CN Gᶜ p) :
    ∀ (j : ℕ) (X : Finset V), (∀ T : Finset V, T.card ≤ j → ∃ w ∈ X, ∀ t ∈ T, G.Adj t w) →
      j * p + 1 ≤ X.card := by
  classical
  intro j
  induction j with
  | zero =>
    intro X h
    obtain ⟨w, hw, -⟩ := h ∅ (by simp)
    have := Finset.card_pos.mpr ⟨w, hw⟩
    omega
  | succ j ih =>
    intro X h
    obtain ⟨T, hTX, hT⟩ := Finset.exists_subset_card_eq (s := X) (n := min p X.card) (min_le_right _ _)
    obtain ⟨w, hw⟩ := hH T (by omega)
    have h1 := ih (X.filter (fun x => G.Adj w x)) (by
      intro U hU
      obtain ⟨z, hz, hz'⟩ := h (insert w U) ((Finset.card_insert_le _ _).trans (by omega))
      exact ⟨z, by simp [hz, hz' w (by simp)], fun t ht => hz' t (by simp [ht])⟩)
    have hd : Disjoint T (X.filter (fun x => G.Adj w x)) := by
      rw [Finset.disjoint_left]
      intro t ht ht'
      have := hw t ht
      rw [SimpleGraph.compl_adj] at this
      exact this.2 (Finset.mem_filter.mp ht').2.symm
    have h2 : (T ∪ X.filter (fun x => G.Adj w x)).card ≤ X.card :=
      Finset.card_le_card (Finset.union_subset hTX (Finset.filter_subset _ _))
    rw [Finset.card_union_of_disjoint hd, hT] at h2
    have : (j + 1) * p = j * p + p := by ring
    rcases le_total p X.card with h3 | h3
    · rw [min_eq_left h3] at h2; omega
    · rw [min_eq_right h3] at h2; omega

theorem degree_ge (G : SimpleGraph V) [DecidableRel G.Adj] {p q : ℕ} (hH : CN Gᶜ p) (hG : CN G (q + 1)) (v : V) :
    q * p + 1 ≤ G.degree v := by
  refine chain G hH q (G.neighborFinset v) ?_
  intro T hT
  obtain ⟨w, hw⟩ := hG (insert v T) ((Finset.card_insert_le _ _).trans (by omega))
  exact ⟨w, by simp [hw v (by simp)], fun t ht => hw t (by simp [ht])⟩

theorem codegree_ge (G : SimpleGraph V) [DecidableRel G.Adj] {p q : ℕ} (hH : CN Gᶜ p) (hG : CN G (q + 2)) (v u : V) :
    q * p + 1 ≤ (G.neighborFinset v ∩ G.neighborFinset u).card := by
  refine chain G hH q _ ?_
  intro T hT
  obtain ⟨w, hw⟩ := hG (insert v (insert u T)) ((Finset.card_insert_le _ _).trans
    (by have := Finset.card_insert_le u T; omega))
  exact ⟨w, by simp [hw v (by simp), hw u (by simp)], fun t ht => hw t (by simp [ht])⟩

/-- Ore: a set in which nobody is isolated is dominated by half of it. -/
theorem ore (G : SimpleGraph V) (U : Finset V) (hU : ∀ u ∈ U, ∃ w ∈ U, G.Adj u w) :
    ∃ D ⊆ U, 2 * D.card ≤ U.card ∧ ∀ u ∈ U, u ∈ D ∨ ∃ d ∈ D, G.Adj d u := by
  classical
  let F := U.powerset.filter (fun D => ∀ u ∈ U, u ∈ D ∨ ∃ d ∈ D, G.Adj d u)
  have hF : F.Nonempty := ⟨U, by simp only [F, Finset.mem_filter, Finset.mem_powerset]; exact ⟨subset_rfl, fun u hu => Or.inl hu⟩⟩
  obtain ⟨D, hD, hmin⟩ := Finset.exists_min_image F Finset.card hF
  simp only [F, Finset.mem_filter, Finset.mem_powerset] at hD hmin
  obtain ⟨hDU, hdom⟩ := hD
  have hc : ∀ u ∈ U, u ∈ U \ D ∨ ∃ d ∈ U \ D, G.Adj d u := by
    intro u hu
    by_cases huD : u ∈ D
    · right
      by_contra hno
      push Not at hno
      have := hmin (D.erase u) ⟨(Finset.erase_subset _ _).trans hDU, by
        intro v hv
        by_cases hvu : v = u
        · subst hvu
          obtain ⟨w, hw, hvw⟩ := hU v hv
          right
          refine ⟨w, Finset.mem_erase.mpr ⟨hvw.ne', ?_⟩, hvw.symm⟩
          by_contra hwD
          exact hno w (Finset.mem_sdiff.mpr ⟨hw, hwD⟩) hvw.symm
        · by_cases hvD : v ∈ D
          · exact Or.inl (Finset.mem_erase.mpr ⟨hvu, hvD⟩)
          · right
            rcases hdom v hv with h | ⟨d, hd, hdv⟩
            · exact absurd h hvD
            · refine ⟨d, Finset.mem_erase.mpr ⟨?_, hd⟩, hdv⟩
              rintro rfl
              exact hno v (Finset.mem_sdiff.mpr ⟨hv, hvD⟩) hdv.symm⟩
      have h2 := Finset.card_erase_lt_of_mem huD
      omega
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨hu, huD⟩)
  have hs := Finset.card_sdiff_add_card_eq_card hDU
  rcases le_total D.card (U \ D).card with h | h
  · exact ⟨D, hDU, by omega, hdom⟩
  · exact ⟨U \ D, Finset.sdiff_subset, by omega, hc⟩

/-! ### At least `2pq` vertices -/

/-- the vertices adjacent in `G` to all of `D`, that is, not dominated by `D` in the complement -/
def und (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : Finset V :=
  Finset.univ.filter (fun u => ∀ d ∈ D, G.Adj d u)

/-- some `j` vertices leave at most `r` vertices of the complement undominated -/
def St (G : SimpleGraph V) [DecidableRel G.Adj] (j r : ℕ) : Prop :=
  ∃ D : Finset V, D.card ≤ j ∧ (und G D).card ≤ r

theorem und_insert (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (x : V) :
    und G (insert x D) = und G D ∩ G.neighborFinset x := by
  ext u; simp [und, and_comm]

theorem not_St_zero (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} (hG : CN G q) : ¬ St G q 0 := by
  rintro ⟨D, hD, h0⟩
  obtain ⟨w, hw⟩ := hG D hD
  have : w ∈ und G D := by simp [und]; exact hw
  exact absurd (Finset.card_pos.mpr ⟨w, this⟩) (by omega)

theorem sum_und (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    ∑ x, (U ∩ G.neighborFinset x).card = ∑ u ∈ U, G.degree u := by
  have h1 : ∀ x, (U ∩ G.neighborFinset x).card = ∑ u ∈ U, if G.Adj x u then 1 else 0 := by
    intro x
    rw [Finset.sum_boole]
    simp only [Nat.cast_id]
    congr 1; ext u; simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree]
  simp only [Nat.cast_id]
  congr 1; ext x; simp [G.adj_comm]

theorem St_step (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] {g j r : ℕ} (hg : ∀ v, G.degree v ≤ g)
    (h : St G j r) : St G (j + 1) (r * g / Fintype.card V) := by
  obtain ⟨D, hD, hr⟩ := h
  have h1 : ∑ x, (und G D ∩ G.neighborFinset x).card ≤ r * g := by
    rw [sum_und]
    calc ∑ u ∈ und G D, G.degree u ≤ ∑ _u ∈ und G D, g := Finset.sum_le_sum (fun u _ => hg u)
      _ = (und G D).card * g := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ r * g := Nat.mul_le_mul_right _ hr
  obtain ⟨x, -, hx⟩ := Finset.exists_min_image Finset.univ (fun x => (und G D ∩ G.neighborFinset x).card) Finset.univ_nonempty
  have h2 : Fintype.card V * (und G D ∩ G.neighborFinset x).card ≤ r * g := by
    refine le_trans ?_ h1
    rw [← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hx
  refine ⟨insert x D, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
  rw [und_insert, Nat.le_div_iff_mul_le Fintype.card_pos, mul_comm]
  exact h2

theorem St_pair (G : SimpleGraph V) [DecidableRel G.Adj] (hH : CN Gᶜ 2) {j r : ℕ}
    (h : St G j r) : St G (j + 1) (r - 2) := by
  obtain ⟨D, hD, hr⟩ := h
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (s := und G D) (n := min 2 (und G D).card) (min_le_right _ _)
  obtain ⟨w, hw⟩ := hH T (by omega)
  refine ⟨insert w D, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
  rw [und_insert]
  have hd : und G D ∩ G.neighborFinset w ⊆ und G D \ T := by
    intro u hu
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu
    refine Finset.mem_sdiff.mpr ⟨hu.1, fun huT => ?_⟩
    have := hw u huT
    rw [SimpleGraph.compl_adj] at this
    exact this.2 hu.2.symm
  have := Finset.card_le_card hd
  rw [Finset.card_sdiff_of_subset hT] at this
  omega

theorem St_mono (G : SimpleGraph V) [DecidableRel G.Adj] {j r r' : ℕ} (h : St G j r) (hr : r ≤ r') : St G j r' := by
  obtain ⟨D, h1, h2⟩ := h; exact ⟨D, h1, h2.trans hr⟩

theorem St_pairs (G : SimpleGraph V) [DecidableRel G.Adj] (hH : CN Gᶜ 2) {j r : ℕ}
    (h : St G j r) (k : ℕ) : St G (j + k) (r - 2 * k) := by
  induction k with
  | zero => simpa using h
  | succ k ih => exact St_mono G (St_pair G hH ih) (by omega)

theorem St_one (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : St G 1 (G.degree v) :=
  ⟨{v}, by simp, by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    apply Finset.card_le_card
    intro u hu; simpa [und] using hu⟩

theorem deg_add (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.degree v + Gᶜ.degree v + 1 = Fintype.card V := by
  have h1 := G.degree_compl v
  have h2 := G.degree_lt_card_verts v
  omega

theorem odd_regular (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : Odd k) (h : ∀ v, G.degree v = k)
    (hn : Odd (Fintype.card V)) : False := by
  have h1 := G.sum_degrees_eq_twice_card_edges
  simp_rw [h] at h1
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ] at h1
  have h2 := hn.mul hk
  rw [h1] at h2
  exact (Nat.not_odd_iff_even.mpr (even_two_mul _)) h2

/-- the case `p = 2` -/
theorem card_two (G : SimpleGraph V) {q : ℕ} (hq : 2 ≤ q) (hG : CN G q) (hH : CN Gᶜ 2) :
    4 * q ≤ Fintype.card V := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨v0, -⟩ := hG ∅ (by simp)
  have : Nonempty V := ⟨v0⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have hGc : CN Gᶜᶜ (q' + 1) := by rw [compl_compl]; exact hG
  have dG : ∀ v, q' * 2 + 1 ≤ G.degree v := degree_ge G hH hG
  have dH : ∀ v, 1 * (q' + 1) + 1 ≤ Gᶜ.degree v := degree_ge Gᶜ hGc hH
  have hsum := deg_add G
  have hS := not_St_zero G hG
  set n := Fintype.card V with hn
  obtain ⟨g, hgn⟩ : ∃ g, n = g + q' + 3 := ⟨n - q' - 3, by have := dH v0; have := hsum v0; omega⟩
  have hg : ∀ v, G.degree v ≤ g := by intro v; have := dH v; have := hsum v; omega
  have hlow : 3 * q' + 4 ≤ n := by have := dH v0; have := dG v0; have := hsum v0; omega
  have s1 : St G 1 g := St_mono G (St_one G v0) (hg v0)
  have step : ∀ {j r : ℕ} (r' : ℕ), St G j r → r * g / n ≤ r' → St G (j + 1) r' :=
    fun r' h h' => St_mono G (St_step G hg h) h'
  have fin : ∀ {j r : ℕ}, St G j r → j ≤ q' + 1 → r ≤ 2 * (q' + 1 - j) → False := by
    intro j r h h1 h2
    have := St_pairs G hH h (q' + 1 - j)
    rw [show j + (q' + 1 - j) = q' + 1 by omega, show r - 2 * (q' + 1 - j) = 0 by omega] at this
    exact hS this
  rcases Nat.lt_or_ge q' 8 with h8 | h8
  · have hcases : (q' = 1 ∧ n = 7) ∨ (q' = 2 ∧ n = 11) ∨ (q' = 3 ∧ n = 15) ∨
        ¬ ((q' = 1 ∧ n = 7) ∨ (q' = 2 ∧ n = 11) ∨ (q' = 3 ∧ n = 15)) := by tauto
    rcases hcases with ⟨rfl, h7⟩ | ⟨rfl, h11⟩ | ⟨rfl, h15⟩ | hno
    · exact odd_regular G (k := 3) (by decide) (fun v => by have := dG v; have := dH v; have := hsum v; omega) (by rw [← hn, h7]; decide)
    · -- n = 11
      obtain rfl : g = 6 := by omega
      have h6 : ∀ v, G.degree v = 6 := by
        intro v
        by_contra hv
        have h5 : St G 1 5 := St_mono G (St_one G v) (by have := hg v; omega)
        exact fin (step 2 h5 (by rw [h11])) (by omega) (by omega)
      have hx : ∀ x, 3 ≤ (G.neighborFinset v0 ∩ G.neighborFinset x).card := by
        intro x
        by_contra hx
        refine fin (j := 2) (r := 2) ⟨{x, v0}, Finset.card_le_two, ?_⟩ (by omega) (by omega)
        rw [und_insert]
        have : und G {v0} = G.neighborFinset v0 := by ext u; simp [und]
        rw [this]; omega
      have hx4 : ∀ x ∈ Gᶜ.neighborFinset v0, 4 ≤ (G.neighborFinset v0 ∩ G.neighborFinset x).card := by
        intro x hxv
        obtain ⟨w, hw⟩ := hH {x, v0} Finset.card_le_two
        have hwx := hw x (by simp)
        have hwv := hw v0 (by simp)
        rw [SimpleGraph.mem_neighborFinset] at hxv
        have h1 : G.neighborFinset v0 \ G.neighborFinset x ⊆ (Gᶜ.neighborFinset x \ {v0, w}) := by
          intro u hu
          simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hu ⊢
          rw [SimpleGraph.compl_adj] at hxv hwv ⊢
          refine ⟨⟨?_, hu.2⟩, hu.1.ne', ?_⟩
          · rintro rfl; exact hxv.2 hu.1
          · rintro rfl; exact hwv.2 hu.1
        have h2 := Finset.card_le_card h1
        have h3 : ({v0, w} : Finset V) ⊆ Gᶜ.neighborFinset x := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rw [SimpleGraph.mem_neighborFinset]
          rcases hu with rfl | rfl
          · exact hxv.symm
          · exact hwx
        rw [Finset.card_sdiff_of_subset h3, Finset.card_pair hwv.ne, SimpleGraph.card_neighborFinset_eq_degree] at h2
        have h4 := Finset.card_sdiff_add_card_inter (G.neighborFinset v0) (G.neighborFinset x)
        rw [SimpleGraph.card_neighborFinset_eq_degree, h6 v0] at h4
        have := hsum x; have := h6 x
        omega
      have htot := sum_und G (G.neighborFinset v0)
      simp_rw [h6] at htot
      rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, h6 v0, smul_eq_mul] at htot
      have hsplit : ∀ x, 3 + ((if x = v0 then 3 else 0) + (if x ∈ Gᶜ.neighborFinset v0 then 1 else 0))
          ≤ (G.neighborFinset v0 ∩ G.neighborFinset x).card := by
        intro x
        by_cases hxv : x = v0
        · subst hxv
          simp [h6]
        · by_cases hxH : x ∈ Gᶜ.neighborFinset v0
          · have := hx4 x hxH; simp only [hxv, hxH, if_true, if_false]; omega
          · have := hx x; simp only [hxv, hxH, if_false]; omega
      have h9 := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hsplit x)
      rw [htot, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq' Finset.univ v0,
        Finset.sum_boole, Finset.card_univ, ← hn, h11] at h9
      have h10 : (Finset.univ.filter (fun x => x ∈ Gᶜ.neighborFinset v0)).card = 4 := by
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter, SimpleGraph.card_neighborFinset_eq_degree]
        have := hsum v0; have := h6 v0; omega
      rw [h10] at h9
      simp at h9
    · -- n = 15
      obtain rfl : g = 9 := by omega
      refine odd_regular Gᶜ (k := 5) (by decide) (fun v => ?_) (by rw [← hn, h15]; decide)
      by_contra hv
      have h5 : St G 1 8 := St_mono G (St_one G v) (by have := dH v; have := hsum v; omega)
      exact fin (step 4 h5 (by rw [h15])) (by omega) (by omega)
    · have s2 := step _ s1 le_rfl
      have s3 := step _ s2 le_rfl
      have s4 := step _ s3 le_rfl
      clear_value n
      interval_cases q' <;> first | omega | skip
      all_goals
        have hgl : g ≤ 26 := by omega
        interval_cases g <;> subst hgn <;>
          first
          | omega
          | (apply fin s1 <;> decide)
          | (apply fin s2 <;> decide)
          | (apply fin s3 <;> decide)
  · have hnpos : 0 < n := by omega
    have h34 : ∀ {j r : ℕ}, St G j r → St G (j + 1) (3 * r / 4) := by
      intro j r h
      refine step _ h ?_
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      have h1 : r * g / n * n ≤ r * g := Nat.div_mul_le_self _ _
      have h2 : 4 * g ≤ 3 * n := by omega
      by_contra hc
      push Not at hc
      have h3 : 3 * r * n < r * g / n * 4 * n := Nat.mul_lt_mul_of_pos_right hc hnpos
      nlinarith
    have s4 := h34 (h34 (h34 s1))
    exact fin s4 (by omega) (by omega)


/-! ### The cases `p, q ≥ 3` -/

theorem codeg_sum (G : SimpleGraph V) [DecidableRel G.Adj] {k D : ℕ} (v : V)
    (hk : ∀ u, k ≤ (G.neighborFinset v ∩ G.neighborFinset u).card) (hD : ∀ w, G.degree w ≤ D + 1) :
    k * (Fintype.card V - 1) ≤ G.degree v * D := by
  have h1 := sum_und G (G.neighborFinset v)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), Finset.inter_self, SimpleGraph.card_neighborFinset_eq_degree] at h1
  have h2 : k * (Fintype.card V - 1) ≤ ∑ x ∈ Finset.univ.erase v, (G.neighborFinset v ∩ G.neighborFinset x).card := by
    rw [mul_comm, ← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ v), ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun x _ => hk x)
  have h3 : ∑ u ∈ G.neighborFinset v, G.degree u ≤ G.degree v * (D + 1) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree G v, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun x _ => hD x)
  rw [mul_add, mul_one] at h3
  omega

theorem arith (i j N x u : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j) (hx : 0 ≤ x) (hu : 0 ≤ u) (hxN : x ≤ N) (huN : u ≤ N)
    (hN : 0 < N) (hN2 : N ≤ 2 * (i + 3) * (j + 3) - 2)
    (h1 : ((i + 1) * (j + 3) + 1) * N < x * u) (h2 : ((j + 1) * (i + 3) + 1) * N < (N - x) * (N - u)) : False := by
  set A := (i + 1) * (j + 3) + 1 with hA
  set B := (j + 1) * (i + 3) + 1 with hB
  have hij : 0 ≤ i * j := mul_nonneg hi hj
  have hA0 : 0 < A := by rw [hA]; positivity
  have hB0 : 0 < B := by rw [hB]; positivity
  have hAB : (i + j + 4) ^ 2 ≤ A * B := by
    rw [hA, hB]
    nlinarith [mul_nonneg hi hi, mul_nonneg hj hj, mul_nonneg hij hi, mul_nonneg hij hj, mul_nonneg hij hij]
  have hsum : N - A - B ≤ 2 * (i + j + 4) := by rw [hA, hB]; nlinarith
  have hP : (A * N) * (B * N) < (x * u) * ((N - x) * (N - u)) :=
    mul_lt_mul'' h1 h2 (by positivity) (by positivity)
  have hR : 4 * ((x * u) * ((N - x) * (N - u))) ≤ (x * (N - u) + u * (N - x)) ^ 2 := by
    nlinarith [sq_nonneg (x * (N - u) - u * (N - x))]
  have hR0 : 0 ≤ x * (N - u) + u * (N - x) :=
    add_nonneg (mul_nonneg hx (by linarith)) (mul_nonneg hu (by linarith))
  have hR1 : x * (N - u) + u * (N - x) ≤ N * (2 * (i + j + 4)) := by
    have : x * (N - u) + u * (N - x) = N * N - x * u - (N - x) * (N - u) := by ring
    rw [this]
    nlinarith
  have hR2 : (x * (N - u) + u * (N - x)) ^ 2 ≤ (N * (2 * (i + j + 4))) ^ 2 := pow_le_pow_left₀ hR0 hR1 2
  have hNN : 0 < N * N := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hAB hNN.le]

theorem card_three (G : SimpleGraph V) {p q : ℕ} (hG : CN G (q + 3)) (hH : CN Gᶜ (p + 3)) :
    2 * (p + 3) * (q + 3) ≤ Fintype.card V := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨v0, -⟩ := hG ∅ (by simp)
  have : Nonempty V := ⟨v0⟩
  have hGc : CN Gᶜᶜ (q + 3) := by rw [compl_compl]; exact hG
  have hsum := deg_add G
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ (fun x => Gᶜ.degree x) Finset.univ_nonempty
  obtain ⟨b, -, hb⟩ := Finset.exists_min_image Finset.univ (fun x => G.degree x) Finset.univ_nonempty
  have dG := degree_ge G (q := q + 2) hH hG b
  have dH := degree_ge Gᶜ (q := p + 2) hGc hH a
  have c1 := codeg_sum G (D := G.degree a - 1) b (codegree_ge G (q := q + 1) hH hG b) (by
    intro w; have := ha w (Finset.mem_univ _); have := hsum w; have := hsum a; omega)
  have c2 := codeg_sum Gᶜ (D := Gᶜ.degree b - 1) a (codegree_ge Gᶜ (q := p + 1) hGc hH a) (by
    intro w; have := hb w (Finset.mem_univ _); have := hsum w; have := hsum b; omega)
  have s1 := hsum a
  have s2 := hsum b
  have g1 : 0 < G.degree a := lt_of_lt_of_le (by positivity) (degree_ge G (q := q + 2) hH hG a)
  have g2 : 0 < Gᶜ.degree b := lt_of_lt_of_le (by positivity) (degree_ge Gᶜ (q := p + 2) hGc hH b)
  generalize G.degree a = α at *
  generalize G.degree b = β at *
  generalize Gᶜ.degree a = α' at *
  generalize Gᶜ.degree b = β' at *
  generalize Fintype.card V = n at *
  obtain ⟨α, rfl⟩ : ∃ k, α = k + 1 := ⟨α - 1, by omega⟩
  obtain ⟨β', rfl⟩ : ∃ k, β' = k + 1 := ⟨β' - 1, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at c1 c2
  have hβ : 0 < β := lt_of_lt_of_le (by positivity) dG
  have hα' : 0 < α' := lt_of_lt_of_le (by positivity) dH
  zify at *
  refine arith q p N β (α + 1) (by positivity) (by positivity) (by positivity) (by positivity)
    (by linarith) (by linarith) (by linarith) (by linarith) ?_ ?_
  · nlinarith
  · have e1 : (N : ℤ) - β = β' + 1 := by linarith
    have e2 : (N : ℤ) - (α + 1) = α' := by linarith
    rw [e1, e2]; nlinarith

theorem card_ge (G : SimpleGraph V) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hG : CN G q) (hH : CN Gᶜ p) :
    2 * (p * q) ≤ Fintype.card V := by
  classical
  have one : ∀ (G : SimpleGraph V) (q : ℕ), CN G q → CN Gᶜ 1 → 2 * q ≤ Fintype.card V := by
    intro G q hG hH
    obtain ⟨D, -, h2, h3⟩ := ore Gᶜ Finset.univ (by
      intro u _
      obtain ⟨w, hw⟩ := hH {u} (by simp)
      exact ⟨w, Finset.mem_univ _, hw u (by simp)⟩)
    by_contra hlt
    rw [Finset.card_univ] at h2
    obtain ⟨w, hw⟩ := hG D (by omega)
    rcases h3 w (Finset.mem_univ _) with h | ⟨d, hd, hdw⟩
    · exact (hw w h).ne rfl
    · exact ((SimpleGraph.compl_adj _ _ _).mp hdw).2 (hw d hd)
  have hG' : CN Gᶜᶜ q := by rw [compl_compl]; exact hG
  rcases Nat.lt_or_ge p 3 with h | h
  · obtain rfl | rfl : p = 1 ∨ p = 2 := by omega
    · simpa using one G q hG hH
    · rcases Nat.lt_or_ge q 2 with h' | h'
      · obtain rfl : q = 1 := by omega
        simpa using one Gᶜ 2 hH hG'
      · have := card_two G h' hG hH; omega
  · rcases Nat.lt_or_ge q 3 with h' | h'
    · obtain rfl | rfl : q = 1 ∨ q = 2 := by omega
      · simpa using one Gᶜ p hH hG'
      · have := card_two Gᶜ (by omega) hH hG'; omega
    · obtain ⟨p, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
      obtain ⟨q, rfl⟩ : ∃ k, q = k + 3 := ⟨q - 3, by omega⟩
      have := card_three G hG hH
      rw [mul_assoc] at this; exact this

/-- `G` together with `d` further vertices that are joined to everything. -/
def cone (G : SimpleGraph V) (d : ℕ) : SimpleGraph (V ⊕ Fin d) where
  Adj x y := x ≠ y ∧ ∀ a b, x = Sum.inl a → y = Sum.inl b → G.Adj a b
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun a b ha hb => (h.2 b a hb ha).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem cone_inl {G : SimpleGraph V} {d : ℕ} {a b : V} :
    (cone G d).Adj (Sum.inl a) (Sum.inl b) ↔ G.Adj a b := by
  constructor
  · intro h; exact h.2 a b rfl rfl
  · intro h
    refine ⟨fun e => h.ne (Sum.inl.inj e), ?_⟩
    intro a' b' ha hb
    cases ha; cases hb; exact h

theorem cone_inr {G : SimpleGraph V} {d : ℕ} {i : Fin d} {x : V ⊕ Fin d} (hx : x ≠ Sum.inr i) :
    (cone G d).Adj (Sum.inr i) x := ⟨hx.symm, fun a b h => by cases h⟩

omit [DecidableEq V] in
/-- a matching covers twice as many vertices as it has edges -/
theorem matching_card {G : SimpleGraph V} (M : G.Subgraph) (hM : M.IsMatching) :
    M.verts.ncard = 2 * M.edgeSet.ncard := by
  classical
  have h := M.spanningCoe.sum_degrees_eq_twice_card_edges
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, Subgraph.edgeSet_spanningCoe] at h
  rw [← h]
  have hd : ∀ v, M.spanningCoe.degree v = if v ∈ M.verts then 1 else 0 := by
    intro v
    rw [Subgraph.degree_spanningCoe]
    split_ifs with hv
    · exact (Subgraph.isMatching_iff_forall_degree.mp hM) v hv
    · exact Subgraph.degree_of_notMem_verts hv
  simp_rw [hd]
  rw [Finset.sum_boole, Set.ncard_eq_toFinset_card']
  simp [Set.toFinset]

/-- a perfect matching of the cone leaves a matching of `G` that misses at most `d` vertices -/
theorem matching_of_cone (G : SimpleGraph V) (d : ℕ) (M : (cone G d).Subgraph) (hM : M.IsPerfectMatching) :
    ∃ N : G.Subgraph, N.IsMatching ∧ Fintype.card V ≤ 2 * N.edgeSet.ncard + d := by
  classical
  let N : G.Subgraph :=
    { verts := {a | ∃ b, M.Adj (Sum.inl a) (Sum.inl b)}
      Adj := fun a b => M.Adj (Sum.inl a) (Sum.inl b)
      adj_sub := fun h => cone_inl.mp (M.adj_sub h)
      edge_vert := fun h => ⟨_, h⟩
      symm := ⟨fun a b h => M.adj_symm h⟩ }
  have hN : N.IsMatching := by
    rintro a ⟨b, hb⟩
    exact ⟨b, hb, fun c hc => Sum.inl.inj (hM.1.eq_of_adj_left hc hb)⟩
  refine ⟨N, hN, ?_⟩
  rw [← matching_card N hN]
  have hex : ∀ a : {a // a ∉ N.verts}, ∃ i : Fin d, M.Adj (Sum.inl a.1) (Sum.inr i) := by
    rintro ⟨a, ha⟩
    obtain ⟨w, hw, -⟩ := hM.1 (hM.2 (Sum.inl a))
    rcases w with b | i
    · exact absurd ⟨b, hw⟩ ha
    · exact ⟨i, hw⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 := hf a
    rw [hab] at h1
    exact Subtype.ext (Sum.inl.inj (hM.1.eq_of_adj_right h1 (hf b)))
  have h1 := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin] at h1
  have h2 := Fintype.card_subtype_compl (fun a => a ∈ N.verts)
  have h3 : Fintype.card {a // a ∈ N.verts} = N.verts.ncard := by
    rw [Set.ncard_eq_toFinset_card', ← Set.toFinset_card]
  omega

/-- The Tutte-Berge theorem in the form needed here. -/
theorem berge (G : SimpleGraph V) (m : ℕ) (hm : 2 * m ≤ Fintype.card V)
    (hno : ∀ N : G.Subgraph, N.IsMatching → N.edgeSet.ncard < m) :
    ∃ (S : Finset V) (ι : Type u) (_ : Fintype ι) (c : ι → Finset V),
      (∀ i, (c i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (c i) (c j)) ∧
      (∀ v, v ∉ S ↔ ∃ i, v ∈ c i) ∧
      (∀ i, ∀ a ∈ c i, ∀ b, G.Adj a b → b ∈ S ∨ b ∈ c i) ∧
      (∀ i, 2 ≤ (c i).card → ∀ a ∈ c i, ∃ b ∈ c i, G.Adj a b) ∧
      S.card + (Fintype.card V - 2 * m) + 1 ≤ (Finset.univ.filter (fun i => Odd (c i).card)).card := by
  classical
  set d := Fintype.card V - 2 * m with hd
  have hnp : ¬ ∃ M : (cone G d).Subgraph, M.IsPerfectMatching := by
    rintro ⟨M, hM⟩
    obtain ⟨N, hN, hc⟩ := matching_of_cone G d M hM
    have := hno N hN
    omega
  rw [SimpleGraph.tutte] at hnp
  push Not at hnp
  obtain ⟨u, hu⟩ := hnp
  unfold IsTutteViolator at hu
  set K := ((⊤ : (cone G d).Subgraph).deleteVerts u).coe with hK
  have hKadj : ∀ x y : ((⊤ : (cone G d).Subgraph).deleteVerts u).verts, K.Adj x y ↔ (cone G d).Adj x.1 y.1 := by
    intro x y
    have hx := x.2
    have hy := y.2
    simp only [Subgraph.deleteVerts_verts, Set.mem_sdiff] at hx hy
    simp [hK, hx.2, hy.2]
  have hall : ∀ i : Fin d, Sum.inr i ∈ u := by
    intro i
    by_contra hi
    let i' : ((⊤ : (cone G d).Subgraph).deleteVerts u).verts := ⟨Sum.inr i, by simp [hi]⟩
    have hconn : ∀ x, K.Reachable i' x := by
      intro x
      by_cases hx : x = i'
      · rw [hx]
      · refine SimpleGraph.Adj.reachable ((hKadj _ _).mpr (cone_inr ?_))
        intro h; exact hx (Subtype.ext h)
    have hsub : Subsingleton K.ConnectedComponent := by
      constructor
      intro a b
      induction a using ConnectedComponent.ind with | _ a =>
      induction b using ConnectedComponent.ind with | _ b =>
      exact ConnectedComponent.sound ((hconn a).symm.trans (hconn b))
    have h1 : K.oddComponents.ncard ≤ 1 := by
      rw [Set.ncard_le_one_iff]
      intro a b _ _; exact Subsingleton.elim a b
    have h0 : u.ncard = 0 := by omega
    have h2 : K.oddComponents.ncard = 1 := by omega
    have h3 : Odd K.oddComponents.ncard := by rw [h2]; exact odd_one
    rw [odd_ncard_oddComponents] at h3
    have hu0 : u = ∅ := (Set.ncard_eq_zero).mp h0
    have h4 : Nat.card ((⊤ : (cone G d).Subgraph).deleteVerts u).verts = Fintype.card V + d := by
      rw [Nat.card_coe_set_eq]
      simp [hu0, Set.ncard_univ]
    rw [h4] at h3
    obtain ⟨k, hk⟩ := h3
    omega
  let S : Finset V := Finset.univ.filter (fun a => Sum.inl a ∈ u)
  have hSu : S.card + d = u.ncard := by
    have : u = ((S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ (Finset.univ : Finset (Fin d)).map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (V ⊕ Fin d)) : Set (V ⊕ Fin d)) := by
      ext x
      rcases x with a | i
      · simp [S]
      · simp [hall i]
    rw [this, Set.ncard_coe_finset, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
    · simp
    · rw [Finset.disjoint_left]; simp
  have hin : ∀ x : ((⊤ : (cone G d).Subgraph).deleteVerts u).verts, ∃ a : V, x.1 = Sum.inl a := by
    rintro ⟨x, hx⟩
    rcases x with a | i
    · exact ⟨a, rfl⟩
    · simp [hall i] at hx
  let c : K.ConnectedComponent → Finset V := fun C =>
    Finset.univ.filter (fun a => ∃ x ∈ C.supp, x.1 = Sum.inl a)
  have hcc : ∀ C, (c C).card = C.supp.ncard := by
    intro C
    rw [← Set.ncard_image_of_injective C.supp (Subtype.val_injective),
      ← Finset.card_map ⟨(Sum.inl : V → V ⊕ Fin d), Sum.inl_injective⟩, ← Set.ncard_coe_finset]
    congr 1
    ext y
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe, c, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ⟨x, hx, hxa⟩, rfl⟩; exact ⟨x, hx, hxa⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨a, ha⟩ := hin x
      exact ⟨a, ⟨x, hx, ha⟩, ha.symm⟩
  have hmem : ∀ C a, a ∈ c C ↔ ∃ x ∈ C.supp, x.1 = Sum.inl a := by
    intro C a; simp [c]
  refine ⟨S, K.ConnectedComponent, inferInstance, c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C
    obtain ⟨x, hx⟩ := C.nonempty_supp
    obtain ⟨a, ha⟩ := hin x
    exact ⟨a, (hmem _ _).mpr ⟨x, hx, ha⟩⟩
  · intro C D hCD
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨x, hx, hxa⟩ := (hmem _ _).mp ha
    obtain ⟨y, hy, hya⟩ := (hmem _ _).mp hb
    have : x = y := Subtype.ext (hxa.trans hya.symm)
    subst this
    exact hCD (ConnectedComponent.eq_of_common_vertex hx hy)
  · intro v
    constructor
    · intro hv
      have hv' : Sum.inl v ∉ u := by simpa [S] using hv
      let x : ((⊤ : (cone G d).Subgraph).deleteVerts u).verts := ⟨Sum.inl v, by simp [hv']⟩
      exact ⟨K.connectedComponentMk x, (hmem _ _).mpr ⟨x, rfl, rfl⟩⟩
    · rintro ⟨C, hC⟩ hv
      obtain ⟨x, -, hxa⟩ := (hmem _ _).mp hC
      have h1 := x.2
      rw [hxa] at h1
      simp only [Subgraph.deleteVerts_verts, Set.mem_sdiff] at h1
      exact h1.2 (by simpa [S] using hv)
  · intro C a ha b hab
    by_cases hb : Sum.inl b ∈ u
    · left; simpa [S] using hb
    · right
      obtain ⟨x, hx, hxa⟩ := (hmem _ _).mp ha
      let y : ((⊤ : (cone G d).Subgraph).deleteVerts u).verts := ⟨Sum.inl b, by simp [hb]⟩
      refine (hmem _ _).mpr ⟨y, ?_, rfl⟩
      have : K.Adj x y := (hKadj _ _).mpr (by rw [hxa]; exact cone_inl.mpr hab)
      exact (C.mem_supp_congr_adj this).mp hx
  · intro C h2 a ha
    obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (s := c C) (by omega) a
    obtain ⟨x, hx, hxa⟩ := (hmem _ _).mp ha
    obtain ⟨y, hy, hyb⟩ := (hmem _ _).mp hb
    have hne : x ≠ y := by
      rintro rfl; exact hba (Sum.inl.inj (hyb.symm.trans hxa))
    have hr : K.Reachable x y := ConnectedComponent.exact (hx.trans hy.symm)
    obtain ⟨w⟩ := hr
    cases w with
    | nil => exact absurd rfl hne
    | @cons _ z _ h _ =>
      obtain ⟨e, he⟩ := hin z
      refine ⟨e, (hmem _ _).mpr ⟨z, (C.mem_supp_congr_adj h).mp hx, he⟩, ?_⟩
      have := (hKadj _ _).mp h
      rw [hxa, he] at this
      exact cone_inl.mp this
  · rw [hSu]
    refine (Nat.succ_le_of_lt hu).trans (le_of_eq ?_)
    rw [← Set.ncard_coe_finset]
    congr 1
    ext C
    simp [hcc]


/-! ### The main theorem -/

theorem main_aux (G : SimpleGraph V) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hG : CN G q) (hH : CN Gᶜ p)
    (hno : ∀ N : G.Subgraph, N.IsMatching → N.edgeSet.ncard < p * q) : False := by
  classical
  have hn := card_ge G hp hq hG hH
  obtain ⟨S, ι, _, c, hne, hdisj, hcov, hedge, hnb, hodd⟩ := berge G (p * q) hn hno
  set k := (Finset.univ.filter (fun i => Odd (c i).card)).card with hk
  set r := ∑ i, (c i).card / 2 with hr
  -- counting
  have hSc : S.card + ∑ i, (c i).card = Fintype.card V := by
    rw [← Finset.card_biUnion (fun i _ j _ h => hdisj i j h), ← Finset.card_univ,
      ← Finset.card_union_of_disjoint]
    · congr 1; ext v
      by_cases hv : v ∈ S
      · simp [hv]
      · simpa [hv] using (hcov v).mp hv
    · rw [Finset.disjoint_left]
      intro v hv hv'
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hv'
      exact (hcov v).mpr ⟨i, hi⟩ hv
  have hcr : ∑ i, (c i).card = 2 * r + k := by
    rw [hr, hk, Finset.mul_sum, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with h
    · obtain ⟨t, ht⟩ := h; omega
    · rw [Nat.not_odd_iff_even] at h; obtain ⟨t, ht⟩ := h; omega
  have hSr : S.card + r < p * q := by omega
  -- half of each component dominates it
  have hD : ∀ i, ∃ D : Finset V, D.card ≤ (c i).card / 2 ∧
      (2 ≤ (c i).card → ∀ u ∈ c i, u ∈ D ∨ ∃ d ∈ D, G.Adj d u) := by
    intro i
    by_cases h : 2 ≤ (c i).card
    · obtain ⟨D, -, h1, h2⟩ := ore G (c i) (hnb i h)
      exact ⟨D, by omega, fun _ => h2⟩
    · exact ⟨∅, by simp, fun h' => absurd h' h⟩
  choose Di hDi1 hDi2 using hD
  set D := Finset.univ.biUnion Di with hDdef
  have hDr : D.card ≤ r := Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun i _ => hDi1 i))
  have hDdom : ∀ i, 2 ≤ (c i).card → ∀ u ∈ c i, ∀ Z : Finset V, D ⊆ Z →
      ¬ (∀ z ∈ Z, Gᶜ.Adj z u) := by
    intro i hi u hu Z hZ h
    rcases hDi2 i hi u hu with h' | ⟨d, hd, hdu⟩
    · exact (h u (hZ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h'⟩))).ne rfl
    · exact ((SimpleGraph.compl_adj _ _ _).mp (h d (hZ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hd⟩)))).2 hdu
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have hdeg : ∀ v, q' * p + 1 ≤ G.degree v := degree_ge G hH hG
  have hpq : p * (q' + 1) = q' * p + p := by ring
  -- a vertex that is a component by itself has all its neighbours in S
  have hsing : ∀ i, (c i).card < 2 → ∀ x ∈ c i, G.neighborFinset x ⊆ S := by
    intro i hi x hx y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    rcases hedge i x hx y hy with h | h
    · exact h
    · have := Finset.one_lt_card.mpr ⟨x, hx, y, h, hy.ne⟩; omega
  by_cases hI : ∃ i, (c i).card < 2
  · -- some component is a single vertex
    obtain ⟨i, hi⟩ := hI
    obtain ⟨x, hx⟩ := hne i
    have hxS := hsing i hi x hx
    have h1 := Finset.card_le_card hxS
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
    have h2 := hdeg x
    have hrp : r + 1 < p := by omega
    -- some such vertex has at least p - 1 - r non-neighbours in S
    have key : ∃ j, (c j).card < 2 ∧ ∃ y ∈ c j, p - 1 - r ≤ (S \ G.neighborFinset y).card := by
      by_contra hcon
      push Not at hcon
      have h3 := hcon i hi x hx
      obtain ⟨T, hT1, hT2, hT3⟩ := Finset.exists_subsuperset_card_eq
        (s := S \ G.neighborFinset x) (t := S) (n := min (p - 1 - r) S.card) Finset.sdiff_subset
        (le_min (by omega) (Finset.card_le_card Finset.sdiff_subset)) (min_le_right _ _)
      obtain ⟨w, hw⟩ := hH (insert x (T ∪ D)) (by
        have := Finset.card_insert_le x (T ∪ D)
        have := Finset.card_union_le T D
        omega)
      by_cases hwS : w ∈ S
      · by_cases hxw : G.Adj x w
        · exact ((SimpleGraph.compl_adj _ _ _).mp (hw x (by simp))).2 hxw
        · have : w ∈ T := hT1 (Finset.mem_sdiff.mpr ⟨hwS, by simpa using hxw⟩)
          exact (hw w (by simp [this])).ne rfl
      · obtain ⟨j, hj⟩ := (hcov w).mp hwS
        by_cases hj2 : 2 ≤ (c j).card
        · exact hDdom j hj2 w hj _ (fun z hz => by simp [hz]) hw
        · have h4 := hcon j (by omega) w hj
          have h5 : T ⊆ S \ G.neighborFinset w := by
            intro t ht
            refine Finset.mem_sdiff.mpr ⟨hT2 ht, ?_⟩
            rw [SimpleGraph.mem_neighborFinset]
            intro h
            exact ((SimpleGraph.compl_adj _ _ _).mp (hw t (by simp [ht]))).2 h.symm
          have h6 := Finset.card_le_card h5
          have h7 := Finset.card_sdiff_add_card_eq_card (hsing j (by omega) w hj)
          rw [SimpleGraph.card_neighborFinset_eq_degree] at h7
          have h8 := hdeg w
          rcases le_total (p - 1 - r) S.card with h9 | h9
          · rw [min_eq_left h9] at hT3; omega
          · rw [min_eq_right h9] at hT3; omega
    obtain ⟨j, hj, y, hy, hyc⟩ := key
    have h7 := Finset.card_sdiff_add_card_eq_card (hsing j hj y hy)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h7
    have h8 := hdeg y
    omega
  · -- every component has at least two vertices
    push Not at hI
    have hdomS : ∀ Z : Finset V, S ⊆ Z → (∀ u ∉ S, ¬ (∀ z ∈ Z, Gᶜ.Adj z u)) → p + 1 ≤ Z.card := by
      intro Z hZ h
      by_contra hlt
      obtain ⟨w, hw⟩ := hH Z (by omega)
      by_cases hwS : w ∈ S
      · exact (hw w (hZ hwS)).ne rfl
      · exact h w hwS hw
    rcases Nat.eq_zero_or_pos q' with rfl | hq'
    · have h1 := hdomS (S ∪ D) Finset.subset_union_left (by
        intro u hu
        obtain ⟨j, hj⟩ := (hcov u).mp hu
        exact hDdom j (hI j) u hj _ Finset.subset_union_right)
      have := Finset.card_union_le S D
      omega
    · -- two odd components
      have hk2 : 1 < k := by
        rcases Nat.lt_or_ge 1 k with h | h
        · exact h
        · omega
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hk2
      have hcn : ∀ a b, ∀ u ∈ c a, ∀ v ∈ c b, a ≠ b → ∃ s ∈ S, G.Adj u s := by
        intro a b u hu v hv hab
        obtain ⟨w, hw⟩ := hG {u, v} (Finset.card_le_two.trans (by omega))
        refine ⟨w, ?_, hw u (by simp)⟩
        rcases hedge a u hu w (hw u (by simp)) with h | h
        · exact h
        · rcases hedge b v hv w (hw v (by simp)) with h' | h'
          · exact h'
          · exact absurd h' (Finset.disjoint_left.mp (hdisj a b hab) h)
      have hSp : p + 1 ≤ S.card := by
        refine hdomS S subset_rfl (fun u hu h => ?_)
        obtain ⟨a, ha⟩ := (hcov u).mp hu
        obtain ⟨b, hb⟩ : ∃ b, a ≠ b := by
          by_cases h : a = i
          · exact ⟨j, by rw [h]; exact hij⟩
          · exact ⟨i, h⟩
        obtain ⟨v, hv⟩ := hne b
        obtain ⟨s, hs, hus⟩ := hcn a b u ha v hv hb
        exact ((SimpleGraph.compl_adj _ _ _).mp (h s hs)).2 hus.symm
      -- the smaller of the two
      have main : ∀ i j, i ≠ j → Odd (c i).card → Odd (c j).card → (c i).card ≤ (c j).card → False := by
        intro i j hij hi hj hle
        have h1 : ∑ l ∈ Finset.univ.filter (fun i => Odd (c i).card), (c l).card / 2 ≤ r :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        have hiF : i ∈ Finset.univ.filter (fun i => Odd (c i).card) := by simp [hi]
        have hjF : j ∈ (Finset.univ.filter (fun i => Odd (c i).card)).erase i := by simp [hj, hij.symm]
        rw [← Finset.add_sum_erase _ _ hiF, ← Finset.add_sum_erase _ _ hjF] at h1
        have h2 : ((Finset.univ.filter (fun i => Odd (c i).card)).erase i |>.erase j).card • 1 ≤
            ∑ l ∈ ((Finset.univ.filter (fun i => Odd (c i).card)).erase i).erase j, (c l).card / 2 := by
          rw [← Finset.sum_const]
          exact Finset.sum_le_sum (fun l _ => by have := hI l; omega)
        rw [smul_eq_mul, mul_one, Finset.card_erase_of_mem hjF, Finset.card_erase_of_mem hiF, ← hk] at h2
        obtain ⟨x, hx⟩ := hne i
        have h3 : G.neighborFinset x ⊆ S ∪ (c i).erase x := by
          intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy
          rcases hedge i x hx y hy with h | h
          · exact Finset.mem_union_left _ h
          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hy.ne', h⟩)
        have h4 := (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
        rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hx] at h4
        have h5 := hdeg x
        obtain ⟨s, hs⟩ := hi
        have h6 := hI i
        omega
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      rcases le_total (c i).card (c j).card with h | h
      · exact main i j hij hi hj h
      · exact main j i hij.symm hj hi h

/-! ### The statement -/

/-- `D` is a dominating set: every vertex is in `D` or has a neighbour in `D`. -/
def Dominates (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v, v ∈ D ∨ ∃ d ∈ D, G.Adj d v

/-- the domination number: the smallest number of vertices in a dominating set -/
noncomputable def dominationNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ D : Finset V, D.card = k ∧ Dominates G D}

/-- the matching number: the largest number of edges in a matching -/
noncomputable def matchingNumber (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k}

theorem dominationNumber_isLeast (G : SimpleGraph V) :
    IsLeast {k | ∃ D : Finset V, D.card = k ∧ Dominates G D} (dominationNumber G) :=
  ⟨Nat.sInf_mem ⟨_, Finset.univ, rfl, fun v => Or.inl (Finset.mem_univ v)⟩, fun _ h => Nat.sInf_le h⟩

theorem matchingNumber_isGreatest (G : SimpleGraph V) :
    IsGreatest {k | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k} (matchingNumber G) := by
  have hb : BddAbove {k | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k} := by
    refine ⟨(Set.univ : Set (Sym2 V)).ncard, ?_⟩
    rintro k ⟨M, -, rfl⟩
    exact Set.ncard_le_ncard (Set.subset_univ _)
  refine ⟨Nat.sSup_mem ⟨0, ⊥, ?_, by simp⟩ hb, fun k h => le_csSup hb h⟩
  intro v hv; simp at hv

theorem CN_of_lt (G : SimpleGraph V) {k : ℕ} (hk : k < dominationNumber G) : CN Gᶜ k := by
  intro T hT
  have h : ¬ Dominates G T := fun h => by
    have := (dominationNumber_isLeast G).2 ⟨T, rfl, h⟩; omega
  unfold Dominates at h
  push Not at h
  obtain ⟨w, h1, h2⟩ := h
  refine ⟨w, fun t ht => (SimpleGraph.compl_adj _ _ _).mpr ⟨?_, h2 t ht⟩⟩
  rintro rfl; exact h1 ht

/-- **Marcu's conjecture (1993).** (γ(G) − 1)(γ(Gᶜ) − 1) ≤ μ(G) for every finite graph. -/
theorem domination_matching (G : SimpleGraph V) :
    (dominationNumber G - 1) * (dominationNumber Gᶜ - 1) ≤ matchingNumber G := by
  by_contra hlt
  push Not at hlt
  have hp : 1 ≤ dominationNumber G - 1 := by
    rcases Nat.eq_zero_or_pos (dominationNumber G - 1) with h | h
    · rw [h] at hlt; simp at hlt
    · exact h
  have hq : 1 ≤ dominationNumber Gᶜ - 1 := by
    rcases Nat.eq_zero_or_pos (dominationNumber Gᶜ - 1) with h | h
    · rw [h] at hlt; simp at hlt
    · exact h
  have hH := CN_of_lt G (k := dominationNumber G - 1) (by omega)
  have hG := CN_of_lt Gᶜ (k := dominationNumber Gᶜ - 1) (by omega)
  rw [compl_compl] at hG
  exact main_aux G hp hq hG hH (fun N hN =>
    lt_of_le_of_lt ((matchingNumber_isGreatest G).2 ⟨N, hN, rfl⟩) hlt)

/-- The number of vertices: 2(γ(G) − 1)(γ(Gᶜ) − 1) ≤ n. -/
theorem domination_order (G : SimpleGraph V) :
    2 * ((dominationNumber G - 1) * (dominationNumber Gᶜ - 1)) ≤ Fintype.card V := by
  rcases Nat.eq_zero_or_pos (dominationNumber G - 1) with h | hp
  · simp [h]
  rcases Nat.eq_zero_or_pos (dominationNumber Gᶜ - 1) with h | hq
  · simp [h]
  have hH := CN_of_lt G (k := dominationNumber G - 1) (by omega)
  have hG := CN_of_lt Gᶜ (k := dominationNumber Gᶜ - 1) (by omega)
  rw [compl_compl] at hG
  exact card_ge G hp hq hG hH

/-! ### Equality: the 3 × 3 rook graph -/

/-- cells of the 3 × 3 board, adjacent if they are in one row or one column -/
def rook : SimpleGraph (Fin 3 × Fin 3) where
  Adj x y := x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel rook.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2)))

theorem dominationNumber_eq_three (G : SimpleGraph (Fin 3 × Fin 3)) [DecidableRel G.Adj] (a b c : Fin 3 × Fin 3)
    (h3 : ∀ v, v = a ∨ v = b ∨ v = c ∨ G.Adj a v ∨ G.Adj b v ∨ G.Adj c v)
    (h2 : ∀ x y, ∃ v, v ≠ x ∧ v ≠ y ∧ ¬ G.Adj x v ∧ ¬ G.Adj y v) : dominationNumber G = 3 := by
  apply le_antisymm
  · refine le_trans ((dominationNumber_isLeast G).2 ⟨{a, b, c}, rfl, ?_⟩) Finset.card_le_three
    intro v
    rcases h3 v with h | h | h | h | h | h
    · left; simp [h]
    · left; simp [h]
    · left; simp [h]
    · exact Or.inr ⟨a, by simp, h⟩
    · exact Or.inr ⟨b, by simp, h⟩
    · exact Or.inr ⟨c, by simp, h⟩
  · by_contra hlt
    obtain ⟨D, hD, hdom⟩ := (dominationNumber_isLeast G).1
    obtain ⟨x, y, hxy⟩ : ∃ x y, D ⊆ {x, y} := by
      have h : D.card ≤ 2 := by omega
      rcases Nat.lt_or_ge D.card 2 with h1 | h1
      · obtain ⟨x, hx⟩ := Finset.card_le_one_iff_subset_singleton.mp (Nat.lt_succ_iff.mp h1)
        exact ⟨x, x, by simpa using hx⟩
      · obtain ⟨x, y, -, h⟩ := Finset.card_eq_two.mp (le_antisymm h h1)
        exact ⟨x, y, h.le⟩
    obtain ⟨v, hvx, hvy, hx, hy⟩ := h2 x y
    rcases hdom v with h | ⟨d, hd, hdv⟩
    · have := hxy h; simp [hvx, hvy] at this
    · have := hxy hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact hx hdv
      · exact hy hdv

/-- For the 3 × 3 rook graph both domination numbers are 3 and the matching number is 4 = 2 · 2. -/
theorem rook_equality : dominationNumber rook = 3 ∧ dominationNumber rookᶜ = 3 ∧ matchingNumber rook = 4 := by
  have h1 : dominationNumber rook = 3 := dominationNumber_eq_three rook (0, 0) (1, 1) (2, 2) (by decide) (by decide)
  have h2 : dominationNumber rookᶜ = 3 := dominationNumber_eq_three rookᶜ (0, 0) (0, 1) (0, 2) (by decide) (by decide)
  refine ⟨h1, h2, le_antisymm ?_ ?_⟩
  · obtain ⟨M, hM, hc⟩ := (matchingNumber_isGreatest rook).1
    have h3 := matching_card M hM
    have h4 := Set.ncard_le_ncard (Set.subset_univ M.verts)
    rw [Set.ncard_univ] at h4
    simp at h4
    omega
  · have := domination_matching rook
    rw [h1, h2] at this; simpa using this

end DominationMatching

#print axioms DominationMatching.domination_matching
#print axioms DominationMatching.domination_order
#print axioms DominationMatching.rook_equality
