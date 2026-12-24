import Mathlib

/-
The number of positive entries in the powers of a connected nonnegative matrix.
The question is a conjecture of J. L. Palacios (Casopis pro pestovani matematiky 111 (1986) 337-339).

`PositiveEntries.not_conjecture`       : the conjecture is false.
`PositiveEntries.conjecture_false`     : it fails for every order `M ≥ 5`, also for symmetric matrices.
`PositiveEntries.largest_fall`         : for `M ≥ 4` the largest fall in one step is exactly `(M - 2)(M - 4)`.
`PositiveEntries.monotone_of_le_four`  : for `M ≤ 4` the conjecture is true.
`PositiveEntries.k_star`, `k_star_sq`, `k_star_cube` : the three numbers of the example.
`PositiveEntries.vrba`                 : a theorem of A. Vrba (1973).
-/

open Finset

namespace PositiveEntries

/-- `k(A)`: the number of positive entries of `A`. -/
noncomputable def k {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) : ℕ :=
  #{p : Fin M × Fin M | 0 < A p.1 p.2}

/-- `F(I)`: the columns with a positive entry in some row of `I`. -/
def F {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) (I : Set (Fin M)) : Set (Fin M) :=
  {j | ∃ i ∈ I, 0 < A i j}

/-- The connected matrices of J. L. Palacios: nonnegative, irreducible, and
`F(I)` meets `F(Iᶜ)` for every proper nonempty set `I` of rows. -/
structure Connected {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ A i j
  irreducible : ∀ i j, ∃ n ≥ 1, 0 < (A ^ n) i j
  meets : ∀ I : Set (Fin M), I.Nonempty → I ≠ Set.univ → (F A I ∩ F A Iᶜ).Nonempty

section core

set_option linter.unusedSectionVars false

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The states reached from `v` in exactly `n` steps. -/
def reach (f : α → Finset α) : ℕ → α → Finset α
  | 0, v => {v}
  | n + 1, v => (f v).biUnion (reach f n)

variable {f : α → Finset α}

lemma mem_reach_succ {n : ℕ} {v j : α} :
    j ∈ reach f (n + 1) v ↔ ∃ z ∈ f v, j ∈ reach f n z := by simp [reach]

lemma reach_one (v : α) : reach f 1 v = f v := by ext; simp [reach]

lemma mem_reach_succ' {n : ℕ} : ∀ {v j : α},
    j ∈ reach f (n + 1) v ↔ ∃ z ∈ reach f n v, j ∈ f z := by
  induction n with
  | zero => intro v j; simp [reach]
  | succ n ih =>
    intro v j
    rw [mem_reach_succ]
    constructor
    · rintro ⟨z, hz, h⟩
      obtain ⟨y, hy, hj⟩ := ih.1 h
      exact ⟨y, mem_reach_succ.2 ⟨z, hz, hy⟩, hj⟩
    · rintro ⟨y, hy, hj⟩
      obtain ⟨z, hz, h⟩ := mem_reach_succ.1 hy
      exact ⟨z, hz, ih.2 ⟨y, h, hj⟩⟩

lemma reach_subset {n : ℕ} {v z : α} (h : z ∈ f v) : reach f n z ⊆ reach f (n + 1) v :=
  fun _ hj => mem_reach_succ.2 ⟨z, h, hj⟩

lemma reach_nonempty (hr : ∀ v, (f v).Nonempty) (n : ℕ) : ∀ v, (reach f n v).Nonempty := by
  induction n with
  | zero => intro v; exact ⟨v, by simp [reach]⟩
  | succ n ih =>
    intro v
    obtain ⟨z, hz⟩ := hr v
    exact (ih z).mono (reach_subset hz)

lemma reach_univ (hs : ∀ j, ∃ i, j ∈ f i) {n : ℕ} {v : α} (h : reach f n v = univ) :
    reach f (n + 1) v = univ := by
  ext j
  obtain ⟨i, hi⟩ := hs j
  simp only [mem_univ, iff_true]
  exact mem_reach_succ'.2 ⟨i, by simp [h], hi⟩

lemma reach_univ_le (hs : ∀ j, ∃ i, j ∈ f i) {n m : ℕ} {v : α} (hnm : n ≤ m)
    (h : reach f n v = univ) : reach f m v = univ := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact reach_univ hs ih

/-- If all rows but `d` can be matched with different columns, the count of positive entries
falls by at most `d (M - 2)` in one step. -/
lemma matching_bound (hr : ∀ v, (f v).Nonempty) (hs : ∀ j, ∃ i, j ∈ f i) (d n : ℕ)
    (g : α → α ⊕ Fin d) (hg : Function.Injective g) (hgf : ∀ v z, g v = Sum.inl z → z ∈ f v) :
    ∑ v, #(reach f n v) ≤ ∑ v, #(reach f (n + 1) v) + d * (Fintype.card α - 2) := by
  set M := Fintype.card α with hM
  let D : α ⊕ Fin d → ℕ := Sum.elim (fun z => M - #(reach f n z) - 1) (fun _ => M - 2)
  have hle : ∀ m v, #(reach f m v) ≤ M := fun m v => card_le_univ _
  have h1 : ∀ v, #(reach f n v) ≤ #(reach f (n + 1) v) + D (g v) - (M - #(reach f n v) - 1) ∧
      (M - #(reach f n v) - 1) ≤ #(reach f (n + 1) v) + D (g v) := by
    intro v
    have hpos : 0 < #(reach f (n + 1) v) := card_pos.2 (reach_nonempty hr _ v)
    have hD : M ≤ #(reach f (n + 1) v) + 1 + D (g v) := by
      rcases hgv : g v with z | z
      · have := card_le_card (reach_subset (n := n) (hgf v z hgv))
        simp only [D, Sum.elim_inl]; omega
      · simp only [D, Sum.elim_inr]; omega
    have a := hle n v
    have b := hle (n + 1) v
    by_cases hfull : #(reach f n v) = M
    · have : reach f (n + 1) v = univ := reach_univ hs ((card_eq_iff_eq_univ _).1 hfull)
      have : #(reach f (n + 1) v) = M := by rw [this, card_univ]
      omega
    · omega
  have h2 : ∑ v, (#(reach f n v) + (M - #(reach f n v) - 1)) ≤
      ∑ v, (#(reach f (n + 1) v) + D (g v)) :=
    sum_le_sum fun v _ => by have := h1 v; omega
  have h3 : ∑ v, D (g v) ≤ ∑ x, D x := by
    rw [← sum_image (f := D) (s := univ) (g := g) (fun a _ b _ h => hg h)]
    exact sum_le_sum_of_subset (subset_univ _)
  have h4 : ∑ x, D x = ∑ v, (M - #(reach f n v) - 1) + d * (M - 2) := by
    simp [D, Fintype.sum_sum_type]
  rw [sum_add_distrib, sum_add_distrib] at h2
  omega

/-- The conditions of the paper for the map `f`, with irreducibility as "no closed set". -/
structure Conn (f : α → Finset α) : Prop where
  row : ∀ v, (f v).Nonempty
  col : ∀ j, ∃ i, j ∈ f i
  irr : ∀ I : Finset α, I.Nonempty → I ≠ univ → ∃ i ∈ I, ∃ j ∉ I, j ∈ f i
  rook : ∀ I : Finset α, I.Nonempty → I ≠ univ → ∃ j, (∃ i ∈ I, j ∈ f i) ∧ ∃ i ∉ I, j ∈ f i

/-- The transposed map. -/
def tr (f : α → Finset α) (j : α) : Finset α := {i | j ∈ f i}

omit [DecidableEq α] in
lemma mem_tr [DecidableEq α] {i j : α} : i ∈ tr f j ↔ j ∈ f i := by simp [tr]

lemma Conn.rook' (hf : Conn f) (I : Finset α) (h1 : I.Nonempty) (h2 : I ≠ univ) :
    ∃ i, (∃ j ∈ I, j ∈ f i) ∧ ∃ j ∉ I, j ∈ f i := by
  by_contra hc
  push Not at hc
  let J : Finset α := {i | ∃ j ∈ I, j ∈ f i}
  have hJ : J.Nonempty := by
    obtain ⟨j, hj⟩ := h1
    obtain ⟨i, hi⟩ := hf.col j
    exact ⟨i, by simp only [J, mem_filter, mem_univ, true_and]; exact ⟨j, hj, hi⟩⟩
  have hJ' : J ≠ univ := by
    intro h
    obtain ⟨j, hj⟩ : ∃ j, j ∉ I := by
      by_contra h'; push Not at h'; exact h2 (eq_univ_iff_forall.2 h')
    obtain ⟨i, hi⟩ := hf.col j
    have : i ∈ J := by simp [h]
    simp only [J, mem_filter, mem_univ, true_and] at this
    exact hc i this j hj hi
  obtain ⟨j, ⟨i, hi, hij⟩, i', hi', hij'⟩ := hf.rook J hJ hJ'
  simp only [J, mem_filter, mem_univ, true_and] at hi hi'
  by_cases hj : j ∈ I
  · exact hi' ⟨j, hj, hij'⟩
  · exact hc i hi j hj hij

lemma Conn.tr (hf : Conn f) : Conn (tr f) where
  row v := by obtain ⟨i, hi⟩ := hf.col v; exact ⟨i, mem_tr.2 hi⟩
  col j := by obtain ⟨i, hi⟩ := hf.row j; exact ⟨i, mem_tr.2 hi⟩
  irr I h1 h2 := by
    obtain ⟨i, hi, j, hj, h⟩ := hf.irr Iᶜ (by rwa [nonempty_iff_ne_empty, Ne, compl_eq_empty_iff])
      (by rw [Ne, compl_eq_univ_iff]; exact h1.ne_empty)
    exact ⟨j, by simpa using hj, i, by simpa using hi, mem_tr.2 h⟩
  rook I h1 h2 := by
    obtain ⟨i, ⟨j, hj, h⟩, j', hj', h'⟩ := hf.rook' I h1 h2
    exact ⟨i, ⟨j, hj, mem_tr.2 h⟩, j', hj', mem_tr.2 h'⟩

lemma mem_reach_tr {n : ℕ} : ∀ {i j : α}, i ∈ reach (tr f) n j ↔ j ∈ reach f n i := by
  induction n with
  | zero => intro i j; simp [reach, eq_comm]
  | succ n ih =>
    intro i j
    rw [mem_reach_succ, mem_reach_succ']
    simp only [mem_tr, ih]
    exact ⟨fun ⟨z, a, b⟩ => ⟨z, b, a⟩, fun ⟨z, a, b⟩ => ⟨z, b, a⟩⟩

lemma sum_reach_tr (n : ℕ) : ∑ v, #(reach (tr f) n v) = ∑ v, #(reach f n v) := by
  have h1 : ∀ v, reach (tr f) n v = bipartiteBelow (fun i j => j ∈ reach f n i) univ v :=
    fun v => by ext; simp [mem_reach_tr, bipartiteBelow]
  have h2 : ∀ v, reach f n v = bipartiteAbove (fun i j => j ∈ reach f n i) univ v :=
    fun v => by ext; simp [bipartiteAbove]
  rw [sum_congr rfl fun v _ => congrArg card (h1 v), sum_congr rfl fun v _ => congrArg card (h2 v)]
  exact (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _).symm

/-- The case in which every row but the row `h` lives in two columns, and `h` has a loop. -/
lemma hub_loop (hf : Conn f) {h b : α} (hbh : b ≠ h) (hsub : ∀ v ≠ h, f v ⊆ {h, b})
    (hh : h ∈ f h) (n : ℕ) (hn : 1 ≤ n) (v : α) : #(reach f n v) ≤ #(reach f (n + 1) v) := by
  have hbf : h ∈ f b := by
    obtain ⟨i, hi, j, hj, hij⟩ := hf.irr {b} (by simp) (by
      intro e; have : h ∈ ({b} : Finset α) := by simp [e]
      exact hbh (mem_singleton.1 this).symm)
    rw [mem_singleton] at hi hj; subst hi
    have := hsub i hbh hij
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl
    · exact hij
    · exact absurd rfl hj
  have mh : ∀ n, reach f n h ⊆ reach f (n + 1) h := fun n => reach_subset hh
  have key : ∀ n, 1 ≤ n → reach f n b ⊆ reach f (n + 1) b := by
    intro n hn
    by_cases hbb : b ∈ f b
    · exact reach_subset hbb
    · have e : f b = {h} := by
        ext x; rw [mem_singleton]
        constructor
        · intro hx
          have := hsub b hbh hx
          simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl
          · rfl
          · exact absurd hx hbb
        · rintro rfl; exact hbf
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [reach, e, singleton_biUnion]
      simpa [reach] using mh m
  by_cases hv : v = h
  · subst hv; exact card_le_card (mh n)
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · obtain rfl : n = 1 := by omega
    have hne : 0 < #(reach f 2 v) := card_pos.2 (reach_nonempty hf.row _ v)
    rw [reach_one]
    by_cases hc : #(f v) ≤ 1
    · exact hc.trans hne
    have hc2 : #({h, b} : Finset α) = 2 := by simp [hbh.symm]
    have e : f v = {h, b} := eq_of_subset_of_card_le (hsub v hv) (by omega)
    obtain ⟨i, hi, j, hj, hij⟩ := hf.irr {h} (by simp) (by
      intro e; have : b ∈ ({h} : Finset α) := by simp [e]
      exact hbh (mem_singleton.1 this))
    rw [mem_singleton] at hi hj; subst hi
    have hi' : i ∈ f v := by rw [e]; simp
    have hs : ({i, j} : Finset α) ⊆ reach f 2 v := by
      refine Subset.trans ?_ (reach_subset (n := 1) hi')
      rw [reach_one]
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hh
      · exact hij
    have := card_le_card hs
    rw [card_pair (Ne.symm hj)] at this
    rw [e, hc2]; exact this
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine card_le_card (biUnion_mono fun z hz => ?_)
    have := hsub v hv hz
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl
    · exact mh m
    · exact key m (by omega)

/-- The case in which every row but the row `h` lives in two columns, and `h` has no loop. -/
lemma hub_noloop (hf : Conn f) (hM : 3 ≤ Fintype.card α) {h b : α} (hbh : b ≠ h)
    (hsub : ∀ v ≠ h, f v ⊆ {h, b}) (hh : h ∉ f h) (n : ℕ) (hn : 1 ≤ n) :
    ∑ v, (#(reach f n v) : ℤ) - ∑ v, (#(reach f (n + 1) v) : ℤ) ≤
      max 0 (((Fintype.card α : ℤ) - 2) * (Fintype.card α - 4)) := by
  set M := Fintype.card α with hMdef
  have hc2 : #({h, b} : Finset α) = 2 := by simp [hbh.symm]
  have cases3 : ∀ v ≠ h, f v = {h} ∨ f v = {b} ∨ f v = {h, b} := by
    intro v hv
    have h1 := hsub v hv
    have h2 := (hf.row v)
    by_cases a : h ∈ f v <;> by_cases c : b ∈ f v
    · right; right
      refine Subset.antisymm h1 ?_
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    · left; ext x; rw [mem_singleton]
      refine ⟨fun hx => ?_, by rintro rfl; exact a⟩
      have := h1 hx; simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl
      · rfl
      · exact absurd hx c
    · right; left; ext x; rw [mem_singleton]
      refine ⟨fun hx => ?_, by rintro rfl; exact c⟩
      have := h1 hx; simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl
      · exact absurd hx a
      · rfl
    · obtain ⟨x, hx⟩ := h2
      have := h1 hx; simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> contradiction
  have hbf : h ∈ f b := by
    rcases cases3 b hbh with e | e | e
    · simp [e]
    · obtain ⟨i, hi, j, hj, hij⟩ := hf.irr {b} (by simp) (by
        intro e; have : h ∈ ({b} : Finset α) := by simp [e]
        exact hbh (mem_singleton.1 this).symm)
      rw [mem_singleton] at hi hj; subst hi
      rw [e, mem_singleton] at hij; exact absurd hij hj
    · simp [e]
  -- the row `h` has every column but `h`
  obtain ⟨u, ⟨x, hx, hxu⟩, y, hy, hyu⟩ := hf.rook' (f h) (hf.row h)
    (fun e => hh (by rw [e]; exact mem_univ h))
  have huh : u ≠ h := by rintro rfl; exact hy hyu
  have hxb : x = b := by
    have := hsub u huh hxu; simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl
    · exact absurd hx hh
    · rfl
  subst hxb
  have hyh : y = h := by
    have := hsub u huh hyu; simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl
    · rfl
    · exact absurd hx hy
  subst hyh
  have hu : f u = {y, x} := by
    rcases cases3 u huh with e | e | e
    · rw [e, mem_singleton] at hxu; exact absurd hxu hbh
    · rw [e, mem_singleton] at hyu; exact absurd hyu.symm hbh
    · exact e
  have hH : f y = univ.erase y := by
    ext j
    simp only [mem_erase, mem_univ, and_true]
    refine ⟨fun hj e => hh (e ▸ hj), fun hj => ?_⟩
    by_cases hjx : j = x
    · rw [hjx]; exact hx
    obtain ⟨i, hi⟩ := hf.col j
    by_cases hiy : i = y
    · exact hiy ▸ hi
    · have := hsub i hiy hi; simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> contradiction
  -- the powers
  have P1 : reach f 1 y = univ.erase y := by rw [reach_one, hH]
  have c1 : #(reach f 1 y) + 1 = M := by
    rw [P1, card_erase_of_mem (mem_univ _), card_univ]; omega
  have P2 : reach f 2 y = {y, x} := by
    refine Subset.antisymm ?_ ?_
    · intro j hj
      obtain ⟨z, hz, hj⟩ := mem_reach_succ.1 hj
      rw [reach_one] at hj
      exact hsub z (by rintro rfl; exact hh hz) hj
    · have := reach_subset (f := f) (n := 1) (v := y) (z := u) (by rw [hH]; simp [huh])
      rwa [reach_one, hu] at this
  have c2 : #(reach f 2 y) = 2 := by rw [P2, hc2]
  have Fyx : ({y, x} : Finset α).biUnion f = univ := by
    ext j; simp only [mem_biUnion, mem_insert, mem_singleton, mem_univ, iff_true]
    by_cases hj : j = y
    · subst hj; exact ⟨x, Or.inr rfl, hbf⟩
    · exact ⟨y, Or.inl rfl, by rw [hH]; simp [hj]⟩
  have P3 : reach f 3 y = univ := by
    ext j
    rw [mem_reach_succ', P2, ← Fyx]; simp
  have U2 : reach f 2 u = univ := by
    ext j
    rw [mem_reach_succ', reach_one, hu, ← Fyx]; simp
  have cu : ∀ m, 2 ≤ m → #(reach f m u) = M := fun m hm => by
    rw [reach_univ_le hf.col hm U2, card_univ]
  have cy : ∀ m, 3 ≤ m → #(reach f m y) = M := fun m hm => by
    rw [reach_univ_le hf.col hm P3, card_univ]
  have hle : ∀ m v, #(reach f m v) ≤ M := fun m v => card_le_univ _
  have hpos : ∀ m v, 0 < #(reach f m v) := fun m v => card_pos.2 (reach_nonempty hf.row _ v)
  -- rows with one entry
  have ry : ∀ v, f v = {y} → ∀ m, #(reach f (m + 1) v) = #(reach f m y) := fun v e m => by
    simp [reach, e]
  have rx : ∀ v, f v = {x} → ∀ m, #(reach f (m + 1) v) = #(reach f m x) := fun v e m => by
    simp [reach, e]
  have ry1 : ∀ v, f v = {y} → #(reach f 2 v) = #(reach f 1 y) := fun v e => ry v e 1
  have ry2 : ∀ v, f v = {y} → #(reach f 3 v) = #(reach f 2 y) := fun v e => ry v e 2
  have ry3 : ∀ v, f v = {y} → #(reach f 4 v) = #(reach f 3 y) := fun v e => ry v e 3
  have rx1 : ∀ v, f v = {x} → #(reach f 2 v) = #(f x) := fun v e => by
    rw [← reach_one (f := f) x]; exact rx v e 1
  have rx2 : ∀ v, f v = {x} → #(reach f 3 v) = #(reach f 2 x) := fun v e => rx v e 2
  have rx3 : ∀ v, f v = {x} → #(reach f 4 v) = #(reach f 3 x) := fun v e => rx v e 3
  have ryx : ∀ v, f v = {y, x} → ∀ m, 2 ≤ m → #(reach f m v) = M := fun v e m hm => by
    have : reach f 2 v = univ := by
      ext j
      rw [mem_reach_succ', reach_one, e, ← Fyx]; simp
    rw [reach_univ_le hf.col hm this, card_univ]
  have xge : ∀ m, #(reach f m y) ≤ #(reach f (m + 1) x) := fun m => card_le_card (reach_subset hbf)
  have xge1 : #(reach f 1 y) ≤ #(reach f 2 x) := xge 1
  have xle : #(f x) ≤ 2 := hc2 ▸ card_le_card (hsub x hbh)
  have sub1 : ∀ v ≠ y, #(f v) ≤ 2 := fun v hv => hc2 ▸ card_le_card (hsub v hv)
  let δ : α → ℤ := fun v => (#(reach f n v) : ℤ) - #(reach f (n + 1) v)
  have hδ : ∀ v, δ v = (#(reach f n v) : ℤ) - #(reach f (n + 1) v) := fun _ => rfl
  rw [← sum_sub_distrib]
  change ∑ v, δ v ≤ _
  have split : ∑ v, δ v = δ y + (δ u + ∑ v ∈ (univ.erase y).erase u, δ v) := by
    rw [add_sum_erase _ _ (by simp [huh]), add_sum_erase _ _ (mem_univ _)]
  have cardE : #((univ.erase y).erase u) + 2 = M := by
    rw [card_erase_of_mem (by simp [huh]), card_erase_of_mem (mem_univ _), card_univ]; omega
  have hMz : (3 : ℤ) ≤ M := by exact_mod_cast hM
  obtain rfl | rfl | rfl | hn4 : n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n := by omega
  · have hδ : ∀ v, δ v = (#(reach f 1 v) : ℤ) - #(reach f 2 v) := fun _ => rfl
    refine le_max_of_le_left ?_
    have hxne : x ∈ univ.erase y := by simp [hbh]
    rw [← add_sum_erase _ _ (mem_univ y), ← add_sum_erase _ _ hxne]
    have rest : ∑ v ∈ (univ.erase y).erase x, δ v ≤ 0 := by
      refine sum_nonpos fun v hv => ?_
      have hvy : v ≠ y := by simp at hv; exact hv.2
      rw [hδ, reach_one]
      have a := hpos 2 v
      rcases cases3 v hvy with e | e | e
      · rw [e, card_singleton]; omega
      · rw [e, card_singleton]; omega
      · have := ryx v e 2 le_rfl
        have := sub1 v hvy
        omega
    have a1 : δ y = M - 3 := by rw [hδ]; omega
    have a2 : δ x ≤ 3 - M := by
      have := xge1
      rw [hδ, reach_one]; omega
    omega
  · have hδ : ∀ v, δ v = (#(reach f 2 v) : ℤ) - #(reach f 3 v) := fun _ => rfl
    refine le_max_of_le_right ?_
    have rest : ∑ v ∈ (univ.erase y).erase u, δ v ≤ #((univ.erase y).erase u) • ((M : ℤ) - 3) := by
      refine sum_le_card_nsmul _ _ _ fun v hv => ?_
      have hvy : v ≠ y := by simp at hv; exact hv.2
      rw [hδ]
      rcases cases3 v hvy with e | e | e
      · have := ry1 v e; have := ry2 v e; omega
      · have h1 := rx1 v e; have h2 := rx2 v e; have := xge1
        omega
      · have := ryx v e 2 le_rfl; have := ryx v e 3 (by omega); omega
    have a1 : δ y = 2 - M := by rw [hδ, c2, cy 3 le_rfl]; push_cast; ring
    have a2 : δ u = 0 := by rw [hδ, cu 2 le_rfl, cu 3 (by omega)]; ring
    have e : ((#((univ.erase y).erase u) : ℕ) : ℤ) = M - 2 := by omega
    rw [split, a1, a2]
    rw [nsmul_eq_mul, e] at rest
    nlinarith
  · have hδ : ∀ v, δ v = (#(reach f 3 v) : ℤ) - #(reach f 4 v) := fun _ => rfl
    have a1 : δ y = 0 := by rw [hδ, cy 3 le_rfl, cy 4 (by omega)]; ring
    have a2 : δ u = 0 := by rw [hδ, cu 3 (by omega), cu 4 (by omega)]; ring
    by_cases hxx : f x = {y, x}
    · refine le_max_of_le_left ?_
      rw [split, a1, a2]
      have : ∑ v ∈ (univ.erase y).erase u, δ v ≤ 0 := by
        refine sum_nonpos fun v hv => ?_
        have hvy : v ≠ y := by simp at hv; exact hv.2
        have b := hle 3 v
        rw [hδ]
        rcases cases3 v hvy with e | e | e
        · have := ry3 v e; have := cy 3 le_rfl; omega
        · have := rx3 v e; have := ryx x hxx 3 (by omega); omega
        · have := ryx v e 4 (by omega); omega
      omega
    · refine le_max_of_le_right ?_
      have hxy : f x = {y} := by
        rcases cases3 x hbh with e | e | e
        · exact e
        · rw [e, mem_singleton] at hbf; exact absurd hbf.symm hbh
        · exact absurd e hxx
      have hxu' : x ≠ u := by
        rintro rfl; exact hxx hu
      have hxE : x ∈ (univ.erase y).erase u := by simp [hxu', hbh]
      have rest : ∑ v ∈ ((univ.erase y).erase u).erase x, δ v ≤
          #(((univ.erase y).erase u).erase x) • ((M : ℤ) - 3) := by
        refine sum_le_card_nsmul _ _ _ fun v hv => ?_
        have hvy : v ≠ y := by simp at hv; exact hv.2.2
        have b := hle 3 v
        rw [hδ]
        rcases cases3 v hvy with e | e | e
        · have := ry3 v e; have := cy 3 le_rfl; omega
        · have := rx3 v e; have := rx2 v e; have := ry1 x hxy; have := ry2 x hxy; omega
        · have := ryx v e 4 (by omega); omega
      have a3 : δ x = 2 - M := by
        rw [hδ]; have := ry2 x hxy; have := ry3 x hxy; have := cy 3 le_rfl; omega
      have e : ((#(((univ.erase y).erase u).erase x) : ℕ) : ℤ) = M - 3 := by
        have := card_erase_add_one hxE; omega
      rw [split, a1, a2, ← add_sum_erase _ _ hxE, a3]
      rw [nsmul_eq_mul, e] at rest
      nlinarith
  · refine le_max_of_le_left (sum_nonpos fun v _ => ?_)
    have b := hle n v
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hδ]
    by_cases hvy : v = y
    · subst hvy; have := cy (m + 1 + 1) (by omega); omega
    rcases cases3 v hvy with e | e | e
    · have := ry v e (m + 1); have := cy (m + 1) (by omega); omega
    · have := rx v e (m + 1); have := xge m; have := cy m (by omega); omega
    · have := ryx v e (m + 1 + 1) (by omega); omega

/-- `M - 1` rows in two columns. -/
lemma hub (hf : Conn f) (hM : 3 ≤ Fintype.card α) (I : Finset α)
    (hI : Fintype.card α ≤ #I + 1) (hC : #(I.biUnion f) ≤ 2) (n : ℕ) (hn : 1 ≤ n) :
    ∑ v, #(reach f n v) ≤
      ∑ v, #(reach f (n + 1) v) + (Fintype.card α - 2) * (Fintype.card α - 4) := by
  set C := I.biUnion f with hCdef
  have hIne : I.Nonempty := card_pos.1 (by omega)
  have hCne : C.Nonempty := by
    obtain ⟨i, hi⟩ := hIne
    obtain ⟨j, hj⟩ := hf.row i
    exact ⟨j, mem_biUnion.2 ⟨i, hi, hj⟩⟩
  have hCu : C ≠ univ := by
    intro e; rw [e, card_univ] at hC; omega
  obtain ⟨h, hhC, j, hj, hhj⟩ := hf.irr C hCne hCu
  have hhI : h ∉ I := fun hi => hj (mem_biUnion.2 ⟨h, hi, hhj⟩)
  have hIe : ∀ v ≠ h, v ∈ I := by
    intro v hv
    by_contra hvI
    have : #({v, h} : Finset α) ≤ #(Iᶜ) := card_le_card (by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> simpa)
    rw [card_pair hv, card_compl] at this
    omega
  have hsub : ∀ v ≠ h, f v ⊆ C := fun v hv x hx => mem_biUnion.2 ⟨v, hIe v hv, hx⟩
  obtain ⟨b, hbh, hCb⟩ : ∃ b, b ≠ h ∧ C ⊆ {h, b} := by
    by_cases hC1 : ∃ b ∈ C, b ≠ h
    · obtain ⟨b, hb, hbh⟩ := hC1
      refine ⟨b, hbh, ?_⟩
      have : ({h, b} : Finset α) = C := eq_of_subset_of_card_le (by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption) (by rw [card_pair hbh.symm]; exact hC)
      rw [this]
    · push Not at hC1
      obtain ⟨b, hb⟩ : ∃ b, b ≠ h := by
        have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
        exact exists_ne h
      exact ⟨b, hb, fun x hx => by simp [hC1 x hx]⟩
  have hsub' : ∀ v ≠ h, f v ⊆ {h, b} := fun v hv => (hsub v hv).trans hCb
  by_cases hh : h ∈ f h
  · exact le_add_right (sum_le_sum fun v _ => hub_loop hf hbh hsub' hh n hn v)
  · have key := hub_noloop hf hM hbh hsub' hh n hn
    rcases Nat.lt_or_ge (Fintype.card α) 4 with h4 | h4
    · have e : Fintype.card α = 3 := by omega
      rw [e] at key ⊢
      norm_num at key ⊢
      exact_mod_cast key
    · have h2 : (0 : ℤ) ≤ ((Fintype.card α : ℤ) - 2) * (Fintype.card α - 4) := by
        have : (4 : ℤ) ≤ Fintype.card α := by exact_mod_cast h4
        exact mul_nonneg (by linarith) (by linarith)
      rw [max_eq_right h2] at key
      zify [h4, (by omega : 2 ≤ Fintype.card α)]
      linarith

/-- The bound for maps. -/
theorem core_bound (hf : Conn f) (n : ℕ) (hn : 1 ≤ n) :
    ∑ v, #(reach f n v) ≤
      ∑ v, #(reach f (n + 1) v) + (Fintype.card α - 2) * (Fintype.card α - 4) := by
  let t : α → Finset (α ⊕ Fin (Fintype.card α - 4)) := fun v => (f v).disjSum univ
  by_cases hall : ∀ s : Finset α, #s ≤ #(s.biUnion t)
  · obtain ⟨g, hg, hgt⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 hall
    have := matching_bound hf.row hf.col _ n g hg (fun v z hz => by
      have := hgt v; rw [hz] at this; simpa [t] using this)
    rwa [mul_comm (Fintype.card α - 4)] at this
  · push Not at hall
    obtain ⟨I, hI⟩ := hall
    have hIne : I.Nonempty := by
      rw [nonempty_iff_ne_empty]; rintro rfl; simp at hI
    have e : I.biUnion t = (I.biUnion f).disjSum univ := by
      ext x
      rcases x with x | x
      · simp [t]
      · simp [t, hIne.exists_mem]
    rw [e, card_disjSum, card_univ, Fintype.card_fin] at hI
    have hIM : #I ≤ Fintype.card α := card_le_univ I
    have hCpos : 0 < #(I.biUnion f) := by
      obtain ⟨i, hi⟩ := hIne
      obtain ⟨j, hj⟩ := hf.row i
      exact card_pos.2 ⟨j, mem_biUnion.2 ⟨i, hi, hj⟩⟩
    have hIu : #I ≠ Fintype.card α := by
      intro e'
      have : I = univ := (card_eq_iff_eq_univ _).1 e'
      have : I.biUnion f = univ := by
        ext j; obtain ⟨i, hi⟩ := hf.col j; simp only [mem_biUnion, mem_univ, iff_true]
        exact ⟨i, by simp [this], hi⟩
      rw [this, card_univ] at hI; omega
    by_cases h1 : Fintype.card α ≤ #I + 1
    · exact hub hf (by omega) I h1 (by omega) n hn
    · -- one column holds `M - 2` rows: transpose
      have hC1 : #(I.biUnion f) = 1 := by omega
      obtain ⟨c, hc⟩ := card_eq_one.1 hC1
      have hsub : (univ.erase c).biUnion (tr f) ⊆ Iᶜ := by
        intro i hi
        obtain ⟨j, hj, hij⟩ := mem_biUnion.1 hi
        rw [mem_tr] at hij
        rw [mem_compl]
        intro hiI
        have : j ∈ I.biUnion f := mem_biUnion.2 ⟨i, hiI, hij⟩
        rw [hc, mem_singleton] at this
        exact (mem_erase.1 hj).1 this
      have h2 := card_le_card hsub
      rw [card_compl] at h2
      have := hub hf.tr (by omega) (univ.erase c)
        (by rw [card_erase_of_mem (mem_univ _), card_univ]; omega) (by omega) n hn
      rwa [sum_reach_tr, sum_reach_tr] at this

end core

section matrix

variable {M : ℕ} {A : Matrix (Fin M) (Fin M) ℝ}

/-- The columns of the positive entries of each row. -/
noncomputable def rows (A : Matrix (Fin M) (Fin M) ℝ) (i : Fin M) : Finset (Fin M) := {j | 0 < A i j}

lemma mem_rows {i j : Fin M} : j ∈ rows A i ↔ 0 < A i j := by simp [rows]

lemma pow_nonneg' (h : ∀ i j, 0 ≤ A i j) (n : ℕ) : ∀ i j, 0 ≤ (A ^ n) i j := by
  induction n with
  | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    intro i j; rw [pow_succ', Matrix.mul_apply]
    exact sum_nonneg fun z _ => mul_nonneg (h _ _) (ih _ _)

lemma pow_pos_iff (h : ∀ i j, 0 ≤ A i j) (n : ℕ) :
    ∀ i j, 0 < (A ^ n) i j ↔ j ∈ reach (rows A) n i := by
  induction n with
  | zero =>
    intro i j; rw [pow_zero, Matrix.one_apply]
    simp only [reach, mem_singleton]
    split_ifs with e <;> simp [e, eq_comm]
  | succ n ih =>
    intro i j
    rw [pow_succ', Matrix.mul_apply, mem_reach_succ,
      sum_pos_iff_of_nonneg fun z _ => mul_nonneg (h _ _) (pow_nonneg' h n _ _)]
    simp only [mem_univ, true_and, mem_rows, ← ih]
    refine exists_congr fun z => ⟨fun hz => ?_, fun hz => mul_pos hz.1 hz.2⟩
    exact ⟨pos_of_mul_pos_left hz (pow_nonneg' h n _ _), pos_of_mul_pos_right hz (h _ _)⟩

lemma k_pow (h : ∀ i j, 0 ≤ A i j) (n : ℕ) : k (A ^ n) = ∑ i, #(reach (rows A) n i) := by
  rw [k, ← univ_product_univ, card_filter, sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [← card_filter]
  congr 1; ext j; simp [pow_pos_iff h]

lemma Connected.conn (hA : Connected A) : Conn (rows A) where
  row i := by
    obtain ⟨n, hn, h⟩ := hA.irreducible i i
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [pow_pos_iff hA.nonneg, mem_reach_succ] at h
    exact ⟨_, h.choose_spec.1⟩
  col j := by
    obtain ⟨n, hn, h⟩ := hA.irreducible j j
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [pow_pos_iff hA.nonneg, mem_reach_succ'] at h
    exact ⟨_, h.choose_spec.2⟩
  irr I h1 h2 := by
    by_contra hc
    push Not at hc
    obtain ⟨i, hi⟩ := h1
    obtain ⟨j, hj⟩ : ∃ j, j ∉ I := by
      by_contra h'; push Not at h'; exact h2 (eq_univ_iff_forall.2 h')
    have key : ∀ n, reach (rows A) n i ⊆ I := by
      intro n
      induction n with
      | zero => simpa [reach] using hi
      | succ n ih =>
        intro x hx
        obtain ⟨z, hz, hx⟩ := mem_reach_succ'.1 hx
        by_contra hxI
        exact hc z (ih hz) x hxI hx
    obtain ⟨n, -, h⟩ := hA.irreducible i j
    exact hj (key n ((pow_pos_iff hA.nonneg n i j).1 h))
  rook I h1 h2 := by
    obtain ⟨j, ⟨i, hi, hij⟩, i', hi', hij'⟩ := hA.meets (I : Set (Fin M)) (by simpa using h1)
      (by simpa using h2)
    exact ⟨j, ⟨i, by simpa using hi, mem_rows.2 hij⟩, i', by simpa using hi', mem_rows.2 hij'⟩

/-- **The bound.** For a connected matrix of order `M` the number of positive entries falls by at
most `(M - 2)(M - 4)` from one power to the next. (Subtraction of natural numbers: for `M ≤ 4` the
last term is 0.) -/
theorem fall_le (hA : Connected A) (n : ℕ) (hn : 1 ≤ n) :
    k (A ^ n) ≤ k (A ^ (n + 1)) + (M - 2) * (M - 4) := by
  have := core_bound hA.conn n hn
  rwa [Fintype.card_fin, ← k_pow hA.nonneg, ← k_pow hA.nonneg] at this

/-- **Orders up to 4.** Here the number of positive entries never falls. -/
theorem monotone_of_le_four (hM : M ≤ 4) (hA : Connected A) (n : ℕ) (hn : 1 ≤ n) :
    k (A ^ n) ≤ k (A ^ (n + 1)) := by
  have := fall_le hA n hn
  rwa [Nat.sub_eq_zero_of_le hM, mul_zero, add_zero] at this

/-- A theorem of A. Vrba (1973): if some permutation `σ` has all entries `A i (σ i)` positive, the
number of positive entries never falls. Neither irreducibility nor connectedness is needed. -/
theorem vrba (h : ∀ i j, 0 ≤ A i j) (σ : Equiv.Perm (Fin M)) (hσ : ∀ i, 0 < A i (σ i)) (n : ℕ) :
    k (A ^ n) ≤ k (A ^ (n + 1)) := by
  rw [k_pow h, k_pow h, ← Equiv.sum_comp σ]
  exact sum_le_sum fun i _ => card_le_card (reach_subset (mem_rows.2 (hσ i)))

/-- **The example.** Row 1 is positive in the columns 2, ..., M, row 2 in the columns 1 and 2, and
all other rows in column 1 only. (Lean counts from 0.) -/
def starLoop (M : ℕ) : Matrix (Fin M) (Fin M) ℝ := fun i j =>
  if (i.val = 0 ∧ j.val ≠ 0) ∨ (i.val = 1 ∧ j.val ≤ 1) ∨ (2 ≤ i.val ∧ j.val = 0) then 1 else 0

lemma star_nonneg (i j : Fin M) : 0 ≤ starLoop M i j := by unfold starLoop; split_ifs <;> norm_num

lemma mem_star {i j : Fin M} : j ∈ rows (starLoop M) i ↔
    (i.val = 0 ∧ j.val ≠ 0) ∨ (i.val = 1 ∧ j.val ≤ 1) ∨ (2 ≤ i.val ∧ j.val = 0) := by
  rw [mem_rows, starLoop]; split_ifs with h <;> simp [h]

theorem star_symm (M : ℕ) : (starLoop M).transpose = starLoop M := by
  ext i j
  simp only [Matrix.transpose_apply, starLoop]
  congr 1
  exact propext (by omega)

lemma mem_star2 (hM : 3 ≤ M) {i j : Fin M} : j ∈ reach (rows (starLoop M)) 2 i ↔
    (i.val = 0 ∧ j.val ≤ 1) ∨ i.val = 1 ∨ (2 ≤ i.val ∧ j.val ≠ 0) := by
  rw [mem_reach_succ]
  simp only [reach_one, mem_star]
  constructor
  · rintro ⟨z, hz, h⟩; omega
  · intro h
    by_cases h0 : (i.val = 0 ∧ j.val = 0)
    · exact ⟨⟨2, by omega⟩, by simp; omega, by simp; omega⟩
    by_cases h1 : (i.val = 0 ∨ (i.val = 1 ∧ j.val = 0))
    · exact ⟨⟨1, by omega⟩, by simp; omega, by simp; omega⟩
    · exact ⟨⟨0, by omega⟩, by simp; omega, by simp; omega⟩

lemma mem_star3 (hM : 3 ≤ M) {i j : Fin M} : j ∈ reach (rows (starLoop M)) 3 i ↔
    i.val ≤ 1 ∨ j.val ≤ 1 := by
  rw [mem_reach_succ]
  simp only [mem_star2 hM, mem_star]
  constructor
  · rintro ⟨z, hz, h⟩; omega
  · intro h
    by_cases h0 : i.val ≤ 1
    · exact ⟨⟨1, by omega⟩, by simp; omega, by simp⟩
    · exact ⟨⟨0, by omega⟩, by simp; omega, by simp; omega⟩

theorem star_connected (hM : 3 ≤ M) : Connected (starLoop M) where
  nonneg := star_nonneg
  irreducible i j := by
    refine ⟨4, by norm_num, (pow_pos_iff star_nonneg 4 i j).2 (mem_reach_succ.2 ?_)⟩
    simp only [mem_star3 hM, mem_star]
    by_cases h0 : i.val = 0
    · exact ⟨⟨1, by omega⟩, by simp; omega, by simp⟩
    · exact ⟨⟨0, by omega⟩, by simp; omega, by simp⟩
  meets I h1 h2 := by
    have pos : ∀ {i j : Fin M}, j ∈ rows (starLoop M) i → 0 < starLoop M i j := fun h => mem_rows.1 h
    let o : Fin M := ⟨0, by omega⟩
    let e : Fin M := ⟨1, by omega⟩
    have ho : ∀ i : Fin M, i.val ≠ 0 → 0 < starLoop M i o := fun i hi => pos (by rw [mem_star]; simp [o]; omega)
    have hoe : 0 < starLoop M o e := pos (by rw [mem_star]; simp [o, e])
    have hee : 0 < starLoop M e e := pos (by rw [mem_star]; simp [e])
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem I).1 h2
    by_cases hoI : o ∈ I
    · by_cases heI : e ∈ I
      · have : b.val ≠ 0 := fun h => hb (by rwa [show b = o from Fin.ext h])
        exact ⟨o, ⟨e, heI, ho e (by simp [e])⟩, b, hb, ho b this⟩
      · exact ⟨e, ⟨o, hoI, hoe⟩, e, heI, hee⟩
    · by_cases heI : e ∈ I
      · exact ⟨e, ⟨e, heI, hee⟩, o, hoI, hoe⟩
      · have : a.val ≠ 0 := fun h => hoI (by rwa [show o = a from Fin.ext h.symm])
        exact ⟨o, ⟨a, ha, ho a this⟩, e, heI, ho e (by simp [e])⟩

lemma sum_three (hM : 3 ≤ M) (g : Fin M → ℕ) (a b c : ℕ) (h0 : ∀ i, i.val = 0 → g i = a)
    (h1 : ∀ i, i.val = 1 → g i = b) (h2 : ∀ i, 2 ≤ i.val → g i = c) :
    ∑ i, g i = a + b + (M - 2) * c := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 2 := ⟨M - 2, by omega⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, h0 0 rfl, h1 _ rfl,
    sum_congr rfl fun i _ => h2 _ (by simp)]
  simp [add_assoc]

lemma card_zero (hM : 3 ≤ M) : #{j : Fin M | j.val = 0} = 1 :=
  card_eq_one.2 ⟨⟨0, by omega⟩, by ext; simp [Fin.ext_iff]⟩

lemma card_le_one' (hM : 3 ≤ M) : #{j : Fin M | j.val ≤ 1} = 2 :=
  card_eq_two.2 ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, by ext; simp [Fin.ext_iff]; omega⟩

lemma card_ne_zero' (hM : 3 ≤ M) : #{j : Fin M | j.val ≠ 0} = M - 1 := by
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin M))) (fun j => j.val = 0)
  rw [card_zero hM, card_univ, Fintype.card_fin] at this
  simp only [ne_eq]; omega

theorem k_star (hM : 3 ≤ M) : k (starLoop M) = 2 * M - 1 := by
  have := k_pow (A := starLoop M) star_nonneg 1
  rw [pow_one] at this
  rw [this, sum_three hM _ (M - 1) 2 1]
  · omega
  · intro i hi; rw [reach_one, ← card_ne_zero' hM]; congr 1; ext j; rw [mem_star]; simp; omega
  · intro i hi; rw [reach_one, ← card_le_one' hM]; congr 1; ext j; rw [mem_star]; simp; omega
  · intro i hi; rw [reach_one, ← card_zero hM]; congr 1; ext j; rw [mem_star]; simp; omega

theorem k_star_sq (hM : 3 ≤ M) : k (starLoop M ^ 2) = M ^ 2 - 2 * M + 4 := by
  rw [k_pow star_nonneg, sum_three hM _ 2 M (M - 1)]
  · obtain ⟨m, rfl⟩ : ∃ m, M = m + 2 := ⟨M - 2, by omega⟩
    have : (m + 2) ^ 2 - 2 * (m + 2) = m * (m + 2) := by rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring
    rw [this]; simp; ring
  · intro i hi; refine Eq.trans ?_ (card_le_one' hM); congr 1; ext j; rw [mem_star2 hM]; simp; omega
  · intro i hi; convert card_univ (α := Fin M) using 2
    · ext j; rw [mem_star2 hM]; simp; omega
    · simp
  · intro i hi; rw [← card_ne_zero' hM]; congr 1; ext j; rw [mem_star2 hM]; simp; omega

theorem k_star_cube (hM : 3 ≤ M) : k (starLoop M ^ 3) = 4 * M - 4 := by
  rw [k_pow star_nonneg, sum_three hM _ M M 2]
  · omega
  · intro i hi; convert card_univ (α := Fin M) using 2
    · ext j; rw [mem_star3 hM]; simp; omega
    · simp
  · intro i hi; convert card_univ (α := Fin M) using 2
    · ext j; rw [mem_star3 hM]; simp; omega
    · simp
  · intro i hi; rw [← card_le_one' hM]; congr 1; ext j; rw [mem_star3 hM]; simp; omega

/-- **The conjecture is false for every order `M ≥ 5`**, also for symmetric matrices. -/
theorem conjecture_false (hM : 5 ≤ M) : ∃ A : Matrix (Fin M) (Fin M) ℝ,
    Connected A ∧ A.transpose = A ∧ k (A ^ 3) < k (A ^ 2) := by
  refine ⟨starLoop M, star_connected (by omega), star_symm M, ?_⟩
  rw [k_star_cube (by omega), k_star_sq (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 5 := ⟨M - 5, by omega⟩
  have : (m + 5) ^ 2 - 2 * (m + 5) = (m + 3) * (m + 5) := by
    rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring
  rw [this]
  have : 4 * (m + 5) - 4 = 4 * m + 16 := by omega
  rw [this]; nlinarith

/-- **The largest fall** for the order `M ≥ 4` is exactly `(M - 2)(M - 4)`. -/
theorem largest_fall (hM : 4 ≤ M) :
    IsGreatest {d : ℤ | ∃ A : Matrix (Fin M) (Fin M) ℝ, Connected A ∧ ∃ n ≥ 1,
      d = (k (A ^ n) : ℤ) - k (A ^ (n + 1))} (((M : ℤ) - 2) * (M - 4)) := by
  constructor
  · refine ⟨starLoop M, star_connected (by omega), 2, by norm_num, ?_⟩
    rw [k_star_cube (by omega), k_star_sq (by omega)]
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 4 := ⟨M - 4, by omega⟩
    have : (m + 4) ^ 2 - 2 * (m + 4) = (m + 2) * (m + 4) := by
      rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring
    rw [this]
    have : 4 * (m + 4) - 4 = 4 * m + 12 := by omega
    rw [this]; push_cast; ring
  · rintro d ⟨A, hA, n, hn, rfl⟩
    have := fall_le hA n hn
    zify [hM, (by omega : 2 ≤ M)] at this
    linarith

/-- The conjecture of the paper, as one statement, is false. -/
theorem not_conjecture : ¬ ∀ (M : ℕ) (A : Matrix (Fin M) (Fin M) ℝ), Connected A →
    ∀ n ≥ 1, k (A ^ n) ≤ k (A ^ (n + 1)) := by
  intro h
  obtain ⟨A, hA, -, hlt⟩ := conjecture_false (M := 5) le_rfl
  exact absurd (h 5 A hA 2 (by norm_num)) (not_le.2 hlt)

end matrix

end PositiveEntries

#print axioms PositiveEntries.not_conjecture
#print axioms PositiveEntries.conjecture_false
#print axioms PositiveEntries.largest_fall
#print axioms PositiveEntries.fall_le
#print axioms PositiveEntries.monotone_of_le_four
#print axioms PositiveEntries.vrba
#print axioms PositiveEntries.star_connected
#print axioms PositiveEntries.k_star
#print axioms PositiveEntries.k_star_sq
#print axioms PositiveEntries.k_star_cube
