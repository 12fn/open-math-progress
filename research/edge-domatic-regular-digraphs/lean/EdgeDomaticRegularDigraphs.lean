import Mathlib

/-!
# Regular digraphs with an MM-partition (a problem of B. Zelinka, 1995)

A digraph is regular of degree `k`, has no opposite edges, and its edges have `2k + 1` colours. Each colour is a
matching of the underlying graph, and every edge is adjacent to edges of all other colours. B. Zelinka asked
whether there is one for every `k`. The structure `IsMM` below is this definition.

* `exists_choose`: yes, for every `k`, with `(2k+1).choose k` vertices.
* `choose_dvd_card`: the number of vertices is always a multiple of `(2k+1).choose k`.
* `exists_iff_dvd`: for `k ≥ 1` every positive multiple occurs, also for strongly connected digraphs.

Plan. `P x` is the set of the `k + 1` colours that do not enter `x`. An edge from `x` to `y` with colour `c` gives
`outC y = P x \ {c}` (`out_step`). From this, as many vertices have the outgoing colours `O` as have `P = Q`, for all
`O ⊆ Q` with `k` and `k + 1` elements (`count_eq`). So the number is the same for all `O` (`count_const`).
For the construction, the vertices are the `k`-sets of colours, and `m` is a perfect matching between the `k`-sets and
the `(k+1)`-sets, `A ↦ A ∪ {m A}` (`exists_matching`, by Hall's theorem). See `D` and `dcol`.
-/

open Finset
namespace EdgeDomatic

/-- The digraph with the edges `E x y` (from `x` to `y`) is regular of degree `k`, and `col` is an MM-partition of its
edges, given by the colours `0, ..., 2k`. Two edges are adjacent if one ends where the other one starts. -/
structure IsMM (k : ℕ) {V : Type*} (E : V → V → Prop) (col : V → V → Fin (2 * k + 1)) : Prop where
  loopless : ∀ x, ¬ E x x
  no_opposite : ∀ x y, E x y → ¬ E y x
  out_degree : ∀ x, {y | E x y}.ncard = k
  in_degree : ∀ y, {x | E x y}.ncard = k
  matching : ∀ x y u v, E x y → E u v → col x y = col u v →
    (x = u ∨ x = v ∨ y = u ∨ y = v) → x = u ∧ y = v
  domatic : ∀ x y, E x y → ∀ c, c ≠ col x y → ∃ u v, E u v ∧ col u v = c ∧ (v = x ∨ y = u)

/-- One can go from any `k`-set to any other one, always through a common set with `k + 1` elements. -/
lemma johnson {n k : ℕ} {α : Sort*} (f : Finset (Fin n) → α)
    (hf : ∀ O O' c c', O.card = k → O'.card = k → c ∉ O → c' ∉ O' → insert c O = insert c' O' → f O = f O') :
    ∀ (j : ℕ) (O O' : Finset (Fin n)), O.card = k → O'.card = k → (O \ O').card = j → f O = f O' := by
  intro j
  induction j with
  | zero =>
    intro O O' hO hO' hj
    rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hj
    rw [eq_of_subset_of_card_le hj (by omega)]
  | succ j ih =>
    intro O O' hO hO' hj
    obtain ⟨b, hb⟩ := card_pos.1 (show 0 < (O \ O').card by omega)
    have h2 : (O' \ O).card = j + 1 := by
      have h3 := card_sdiff_add_card_inter O O'
      have h4 := card_sdiff_add_card_inter O' O
      rw [inter_comm] at h4; omega
    obtain ⟨a, ha⟩ := card_pos.1 (show 0 < (O' \ O).card by omega)
    rw [mem_sdiff] at ha hb
    have hab : a ≠ b := fun e => ha.2 (e ▸ hb.1)
    have hbn : b ∉ insert a (O.erase b) := by simp [hab.symm]
    have hcard : (insert a (O.erase b)).card = k := by
      have := card_pos.2 ⟨b, hb.1⟩
      rw [card_insert_of_notMem (by simp [ha.2]), card_erase_of_mem hb.1]; omega
    have hP : insert a O = insert b (insert a (O.erase b)) := by
      rw [insert_comm, insert_erase hb.1]
    rw [hf _ _ _ _ hO hcard ha.2 hbn hP]
    apply ih _ _ hcard hO'
    have : insert a (O.erase b) \ O' = (O \ O').erase b := by
      ext d; simp only [mem_sdiff, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨h1, h2⟩, h3⟩
        · exact absurd ha.1 h3
        · exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨Or.inr ⟨h1, h2⟩, h3⟩
    rw [this, card_erase_of_mem (mem_sdiff.2 hb), hj]; rfl

/-! ## The number of vertices -/

section count
open Classical
variable {k : ℕ} {V : Type*} [Fintype V] {E : V → V → Prop} {col : V → V → Fin (2 * k + 1)}

/-- The colours of the edges that leave `x`. -/
noncomputable def outC (E : V → V → Prop) (col : V → V → Fin (2 * k + 1)) (x : V) : Finset (Fin (2 * k + 1)) :=
  univ.filter fun c => ∃ y, E x y ∧ col x y = c

/-- The colours of the edges that enter `y`. -/
noncomputable def inC (E : V → V → Prop) (col : V → V → Fin (2 * k + 1)) (y : V) : Finset (Fin (2 * k + 1)) :=
  univ.filter fun c => ∃ x, E x y ∧ col x y = c

lemma mem_outC {x : V} {c} : c ∈ outC E col x ↔ ∃ y, E x y ∧ col x y = c := by simp [outC]
lemma mem_inC {y : V} {c} : c ∈ inC E col y ↔ ∃ x, E x y ∧ col x y = c := by simp [inC]

lemma card_outC (h : IsMM k E col) (x : V) : (outC E col x).card = k := by
  have : outC E col x = (univ.filter fun y => E x y).image (col x) := by
    ext c; simp [mem_outC]
  rw [this, card_image_of_injOn, ← h.out_degree x, Set.ncard_eq_toFinset_card']
  · congr 1; ext; simp
  · intro y hy z hz e
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy hz
    exact (h.matching x y x z hy hz e (Or.inl rfl)).2

lemma card_inC (h : IsMM k E col) (y : V) : (inC E col y).card = k := by
  have : inC E col y = (univ.filter fun x => E x y).image (fun x => col x y) := by
    ext c; simp [mem_inC]
  rw [this, card_image_of_injOn, ← h.in_degree y, Set.ncard_eq_toFinset_card']
  · congr 1; ext; simp
  · intro x hx z hz e
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hz
    exact (h.matching x y z y hx hz e (Or.inr (Or.inr (Or.inr rfl)))).1

lemma disj (h : IsMM k E col) (x : V) {c} (ho : c ∈ outC E col x) (hi : c ∈ inC E col x) : False := by
  obtain ⟨y, hy, rfl⟩ := mem_outC.1 ho
  obtain ⟨u, hu, e⟩ := mem_inC.1 hi
  obtain ⟨rfl, -⟩ := h.matching x y u x hy hu e.symm (Or.inr (Or.inl rfl))
  exact h.loopless _ hu

/-- The colours that do not enter `x`: the `k` outgoing ones and the missing one. -/
noncomputable def P (E : V → V → Prop) (col : V → V → Fin (2 * k + 1)) (x : V) : Finset (Fin (2 * k + 1)) :=
  (inC E col x)ᶜ

lemma card_P (h : IsMM k E col) (x : V) : (P E col x).card = k + 1 := by
  rw [P, card_compl, card_inC h, Fintype.card_fin]; omega

lemma out_sub_P (h : IsMM k E col) (x : V) : outC E col x ⊆ P E col x := fun _ hc =>
  mem_compl.2 fun hi => disj h x hc hi

/-- Along an edge of colour `c` the outgoing colours change to `P x \ {c}`. -/
lemma out_step (h : IsMM k E col) {x y : V} (e : E x y) : outC E col y = (P E col x).erase (col x y) := by
  have hc : col x y ∈ P E col x := out_sub_P h x (mem_outC.2 ⟨y, e, rfl⟩)
  symm
  apply eq_of_subset_of_card_le
  · intro c hc
    obtain ⟨hne, hP⟩ := mem_erase.1 hc
    obtain ⟨u, v, huv, rfl, rfl | rfl⟩ := h.domatic x y e c hne
    · exact absurd (mem_inC.2 ⟨u, huv, rfl⟩) (mem_compl.1 hP)
    · exact mem_outC.2 ⟨v, huv, rfl⟩
  · rw [card_erase_of_mem hc, card_P h, card_outC h]; omega

/-- The main counting step: follow the edges of colour `c`. -/
lemma count_eq (h : IsMM k E col) {O : Finset (Fin (2 * k + 1))} {c} (hO : O.card = k) (hc : c ∉ O) :
    (univ.filter fun y => outC E col y = O).card = (univ.filter fun x => P E col x = insert c O).card := by
  have hboth : ((univ.filter fun y => outC E col y = O).filter fun y => P E col y = insert c O) =
      ((univ.filter fun x => P E col x = insert c O).filter fun x => outC E col x = O) := by
    ext; simp [and_comm]
  rw [← card_filter_add_card_filter_not (s := univ.filter fun y => outC E col y = O)
      (fun y => P E col y = insert c O),
    ← card_filter_add_card_filter_not (s := univ.filter fun x => P E col x = insert c O)
      (fun x => outC E col x = O), hboth]
  congr 1
  -- incoming edge of colour `c`
  have hin : ∀ y, outC E col y = O → P E col y ≠ insert c O → ∃ x, E x y ∧ col x y = c := by
    intro y hy hP
    by_contra hcon
    apply hP
    symm
    apply eq_of_subset_of_card_le
    · apply insert_subset
      · exact mem_compl.2 fun hi => hcon (mem_inC.1 hi)
      · rw [← hy]; exact out_sub_P h y
    · rw [card_P h, card_insert_of_notMem hc, hO]
  have hout : ∀ x, P E col x = insert c O → outC E col x ≠ O → ∃ y, E x y ∧ col x y = c := by
    intro x hx hne
    by_contra hcon
    apply hne
    apply eq_of_subset_of_card_le
    · intro d hd
      have := out_sub_P h x hd
      rw [hx, mem_insert] at this
      rcases this with rfl | h'
      · exact absurd (mem_outC.1 hd) hcon
      · exact h'
    · rw [hO, card_outC h]
  apply le_antisymm
  · choose! f hf using hin
    apply card_le_card_of_injOn f
    · intro y hy
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
      obtain ⟨he, hcol⟩ := hf y hy.1 hy.2
      have hs := out_step h he
      rw [hcol, hy.1] at hs
      have hcx : c ∈ outC E col (f y) := mem_outC.2 ⟨y, he, hcol⟩
      refine ⟨?_, fun h' => hc (h' ▸ hcx)⟩
      rw [hs, insert_erase (out_sub_P h _ hcx)]
    · intro y hy z hz hyz
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy hz
      obtain ⟨he, hcol⟩ := hf y hy.1 hy.2
      obtain ⟨he', hcol'⟩ := hf z hz.1 hz.2
      exact (h.matching _ _ _ _ he he' (hcol.trans hcol'.symm) (Or.inl hyz)).2
  · choose! f hf using hout
    apply card_le_card_of_injOn f
    · intro x hx
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      obtain ⟨he, hcol⟩ := hf x hx.1 hx.2
      refine ⟨?_, fun h' => ?_⟩
      · rw [out_step h he, hcol, hx.1, erase_insert hc]
      · have : c ∈ P E col (f x) := h' ▸ mem_insert_self _ _
        exact mem_compl.1 this (mem_inC.2 ⟨x, he, hcol⟩)
    · intro x hx z hz hxz
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hz
      obtain ⟨he, hcol⟩ := hf x hx.1 hx.2
      obtain ⟨he', hcol'⟩ := hf z hz.1 hz.2
      exact (h.matching _ _ _ _ he he' (hcol.trans hcol'.symm) (Or.inr (Or.inr (Or.inr hxz)))).1

lemma count_const (h : IsMM k E col) (O O' : Finset (Fin (2 * k + 1))) (hO : O.card = k) (hO' : O'.card = k) :
    (univ.filter fun y => outC E col y = O).card = (univ.filter fun y => outC E col y = O').card :=
  johnson (fun O => (univ.filter fun y => outC E col y = O).card)
    (fun _ _ _ _ h1 h2 h3 h4 h5 => by simp only [count_eq h h1 h3, count_eq h h2 h4, h5]) _ O O' hO hO' rfl

/-- The number of vertices is a multiple of `(2k+1).choose k`. -/
theorem choose_dvd_card (h : IsMM k E col) : (2 * k + 1).choose k ∣ Fintype.card V := by
  obtain ⟨O₀, -, h0⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (2 * k + 1)))) (n := k)
    (by rw [card_univ, Fintype.card_fin]; omega)
  refine ⟨(univ.filter fun y => outC E col y = O₀).card, ?_⟩
  rw [← card_univ, card_eq_sum_card_fiberwise (f := outC E col) (t := powersetCard k univ)
    (fun x _ => mem_coe.2 (mem_powersetCard.2 ⟨subset_univ _, card_outC h x⟩))]
  rw [sum_congr rfl (fun O hO => count_const h O O₀ (mem_powersetCard.1 hO).2 h0), sum_const,
    card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

end count

/-! ## The construction -/

section construction
variable {k : ℕ}

/-- The `k`-element sets of colours. -/
abbrev S (k : ℕ) := {A : Finset (Fin (2 * k + 1)) // A.card = k}

/-- Hall's theorem: a perfect matching between the sets with `k` and the sets with `k + 1` elements. -/
lemma exists_matching (k : ℕ) : ∃ m : S k → Fin (2 * k + 1), (∀ A, m A ∉ A.1) ∧
    (Function.Injective fun A => insert (m A) A.1) ∧
    ∀ Q : Finset (Fin (2 * k + 1)), Q.card = k + 1 → ∃ A, insert (m A) A.1 = Q := by
  classical
  let T : S k → Finset (Finset (Fin (2 * k + 1))) := fun A => A.1ᶜ.image fun c => insert c A.1
  have hT : ∀ A Q, Q ∈ T A ↔ A.1 ⊆ Q ∧ Q.card = k + 1 := by
    intro A Q
    simp only [T, mem_image, mem_compl]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨subset_insert _ _, by rw [card_insert_of_notMem hc, A.2]⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨c, hc⟩ := card_pos.1 (show 0 < (Q \ A.1).card by rw [card_sdiff_of_subset h1, h2, A.2]; omega)
      rw [mem_sdiff] at hc
      refine ⟨c, hc.2, eq_of_subset_of_card_le (insert_subset hc.1 h1) ?_⟩
      rw [card_insert_of_notMem hc.2, A.2, h2]
  have hall : ∀ s : Finset (S k), s.card ≤ (s.biUnion T).card := by
    intro s
    refine Nat.le_of_mul_le_mul_right (c := k + 1) ?_ (Nat.succ_pos k)
    refine card_mul_le_card_mul (fun (A : S k) (Q : Finset (Fin (2 * k + 1))) => A.1 ⊆ Q) ?_ ?_
    · intro A hA
      have h1 : (T A).card = k + 1 := by
        rw [card_image_of_injOn, card_compl, Fintype.card_fin, A.2]
        · omega
        · intro c hc d hd e
          have hc' : c ∉ A.1 := by simpa using hc
          have : c ∈ insert d A.1 := by
            have e' : insert c A.1 = insert d A.1 := e
            rw [← e']; exact mem_insert_self _ _
          exact (mem_insert.1 this).resolve_right hc'
      rw [← h1]
      apply card_le_card
      intro Q hQ
      exact mem_filter.2 ⟨mem_biUnion.2 ⟨A, hA, hQ⟩, ((hT A Q).1 hQ).1⟩
    · intro Q hQ
      obtain ⟨A, -, hA⟩ := mem_biUnion.1 hQ
      have hc := ((hT A Q).1 hA).2
      have h1 : (powersetCard k Q).card = k + 1 := by
        rw [card_powersetCard, hc, Nat.choose_succ_self_right]
      rw [← h1]
      apply card_le_card_of_injOn (fun A : S k => A.1)
      · intro B hB
        exact mem_coe.2 (mem_powersetCard.2 ⟨(mem_filter.1 (mem_coe.1 hB)).2, B.2⟩)
      · intro B _ C _ e; exact Subtype.ext e
  obtain ⟨f, hfi, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective T).1 hall
  have h2 : ∀ A, ∃ c, c ∉ A.1 ∧ insert c A.1 = f A := by
    intro A
    have := hf A
    simp only [T, mem_image, mem_compl] at this
    exact this
  choose m hm1 hm2 using h2
  have hinj : Function.Injective fun A => insert (m A) A.1 := by
    intro A B e
    apply hfi
    rw [← hm2 A, ← hm2 B]; exact e
  refine ⟨m, hm1, hinj, ?_⟩
  intro Q hQ
  have himg : (univ : Finset (S k)).image (fun A => insert (m A) A.1) = powersetCard (k + 1) univ := by
    apply eq_of_subset_of_card_le
    · intro R hR
      obtain ⟨A, -, rfl⟩ := mem_image.1 hR
      exact mem_powersetCard.2 ⟨subset_univ _, by rw [card_insert_of_notMem (hm1 A), A.2]⟩
    · rw [card_image_of_injective _ hinj, card_powersetCard, card_univ, card_univ, Fintype.card_fin,
        Fintype.card_finset_len, Fintype.card_fin, Nat.choose_symm_half]
  have : Q ∈ (univ : Finset (S k)).image (fun A => insert (m A) A.1) := by
    rw [himg]; exact mem_powersetCard.2 ⟨subset_univ _, hQ⟩
  obtain ⟨A, -, hA⟩ := mem_image.1 this
  exact ⟨A, hA⟩

variable (m : S k → Fin (2 * k + 1))

/-- There is a edge from `A` to all `k`-element subsets of `A ∪ {m A}` except `A`. -/
def D (A B : S k) : Prop := ∃ c ∈ A.1, B.1 = (insert (m A) A.1).erase c

open Classical in
/-- Its colour is the colour that is left out. -/
noncomputable def dcol (A B : S k) : Fin (2 * k + 1) := if h : D m A B then h.choose else 0

variable {m}

lemma D_iff {A B : S k} {c} : (D m A B ∧ dcol m A B = c) ↔ c ∈ A.1 ∧ B.1 = (insert (m A) A.1).erase c := by
  constructor
  · rintro ⟨h, rfl⟩
    have := h.choose_spec
    simpa only [dcol, dif_pos h] using this
  · rintro ⟨h1, h2⟩
    have h : D m A B := ⟨c, h1, h2⟩
    refine ⟨h, ?_⟩
    rw [dcol, dif_pos h]
    obtain ⟨h3, h4⟩ := h.choose_spec
    generalize h.choose = d at h3 h4
    by_contra hne
    have h5 : d ∈ B.1 := h2 ▸ mem_erase.2 ⟨hne, mem_insert_of_mem h3⟩
    exact (mem_erase.1 (h4 ▸ h5 : d ∈ (insert (m A) A.1).erase d)).1 rfl

section
variable (h1 : ∀ A, m A ∉ A.1) (h2 : Function.Injective fun A => insert (m A) A.1)
  (h3 : ∀ Q : Finset (Fin (2 * k + 1)), Q.card = k + 1 → ∃ A, insert (m A) A.1 = Q)
include h1

lemma card_ins (A : S k) : (insert (m A) A.1).card = k + 1 := by rw [card_insert_of_notMem (h1 A), A.2]

/-- The end of a edge of colour `c` from `A`. -/
lemma out_edge (A : S k) {c} (hc : c ∈ A.1) : ∃ B, D m A B ∧ dcol m A B = c :=
  ⟨⟨(insert (m A) A.1).erase c, by rw [card_erase_of_mem (mem_insert_of_mem hc), card_ins h1]; rfl⟩,
    D_iff.2 ⟨hc, rfl⟩⟩

omit h1 in
include h3 in
/-- Every colour outside `B ∪ {m B}` enters `B`. -/
lemma in_edge (B : S k) {c} (hc : c ∉ insert (m B) B.1) : ∃ A, D m A B ∧ dcol m A B = c := by
  have hcB : c ∉ B.1 := fun h => hc (mem_insert_of_mem h)
  obtain ⟨A, hA⟩ := h3 (insert c B.1) (by rw [card_insert_of_notMem hcB, B.2])
  refine ⟨A, D_iff.2 ⟨?_, by rw [hA, erase_insert hcB]⟩⟩
  by_contra hcA
  have hsub : A.1 ⊆ B.1 := by
    intro d hd
    have : d ∈ insert c B.1 := hA ▸ mem_insert_of_mem hd
    exact (mem_insert.1 this).resolve_left fun e => hcA (e ▸ hd)
  have : A = B := Subtype.ext (eq_of_subset_of_card_le hsub (by rw [A.2, B.2]))
  subst this
  exact hc (hA ▸ mem_insert_self _ _)

omit h1 in
lemma ins_eq {A B : S k} {c} (h : c ∈ A.1 ∧ B.1 = (insert (m A) A.1).erase c) :
    insert (m A) A.1 = insert c B.1 := by
  rw [h.2, insert_erase (mem_insert_of_mem h.1)]

omit h1 in
include h2 in
/-- The colour of a edge into `B` is neither in `B` nor `m B`. -/
lemma in_colour {A B : S k} {c} (h : c ∈ A.1 ∧ B.1 = (insert (m A) A.1).erase c) : c ∉ insert (m B) B.1 := by
  have hcB : c ∉ B.1 := by rw [h.2]; simp
  intro hc
  have : c = m B := (mem_insert.1 hc).resolve_right hcB
  have h4 := ins_eq h
  rw [this] at h4
  have := h2 h4
  subst this
  exact hcB h.1

include h2 h3 in
theorem D_isMM : IsMM k (D m) (dcol m) where
  loopless := by
    rintro A ⟨c, hc, h⟩
    rw [h] at hc; simp at hc
  no_opposite := by
    rintro A B ⟨c, hc⟩ ⟨d, hd⟩
    have hsub : insert (m A) A.1 ⊆ insert (m B) B.1 := by
      rw [ins_eq hc]
      apply insert_subset _ (subset_insert _ _)
      have : A.1 ⊆ insert (m B) B.1 := by rw [hd.2]; exact erase_subset _ _
      exact this hc.1
    exact in_colour h2 hc (hsub (mem_insert_of_mem hc.1))
  out_degree := by
    intro A
    have : Subtype.val '' {B | D m A B} = (fun c => (insert (m A) A.1).erase c) '' (A.1 : Set (Fin (2 * k + 1))) := by
      ext Q
      constructor
      · rintro ⟨B, ⟨c, hc, e⟩, rfl⟩; exact ⟨c, hc, e.symm⟩
      · rintro ⟨c, hc, rfl⟩
        obtain ⟨B, hB⟩ := out_edge h1 A (mem_coe.1 hc)
        exact ⟨B, hB.1, (D_iff.1 hB).2⟩
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, this,
      Set.InjOn.ncard_image ((erase_injOn _).mono (coe_subset.2 (subset_insert _ _))), Set.ncard_coe_finset, A.2]
  in_degree := by
    intro B
    have : (fun A => insert (m A) A.1) '' {A | D m A B} =
        (fun c => insert c B.1) '' (((insert (m B) B.1)ᶜ : Finset _) : Set (Fin (2 * k + 1))) := by
      ext Q
      constructor
      · rintro ⟨A, ⟨c, hc⟩, rfl⟩
        exact ⟨c, mem_coe.2 (mem_compl.2 (in_colour h2 hc)), (ins_eq hc).symm⟩
      · rintro ⟨c, hc, rfl⟩
        obtain ⟨A, hA⟩ := in_edge h3 B (mem_compl.1 (mem_coe.1 hc))
        exact ⟨A, hA.1, ins_eq (D_iff.1 hA)⟩
    rw [← Set.ncard_image_of_injective _ h2, this, Set.InjOn.ncard_image, Set.ncard_coe_finset,
      card_compl, card_ins h1, Fintype.card_fin]
    · omega
    · intro c hc d hd e
      have e' : insert c B.1 = insert d B.1 := e
      have hc' : c ∉ B.1 := fun h => (mem_compl.1 (mem_coe.1 hc)) (mem_insert_of_mem h)
      exact (mem_insert.1 (e' ▸ mem_insert_self c B.1)).resolve_right hc'
  matching := by
    intro A B U W hAB hUW e hor
    have hA := D_iff.1 ⟨hAB, rfl⟩
    have hU := D_iff.1 ⟨hUW, e.symm⟩
    generalize dcol m A B = c at hA hU
    have hB : c ∉ B.1 := by rw [hA.2]; simp
    have hW : c ∉ W.1 := by rw [hU.2]; simp
    rcases hor with rfl | rfl | rfl | rfl
    · exact ⟨rfl, Subtype.ext (hA.2.trans hU.2.symm)⟩
    · exact absurd hA.1 hW
    · exact absurd hU.1 hB
    · exact ⟨h2 ((ins_eq hA).trans (ins_eq hU).symm), rfl⟩
  domatic := by
    intro A B hAB d hd
    have hA := D_iff.1 ⟨hAB, rfl⟩
    by_cases hdA : d ∈ insert (m A) A.1
    · have : d ∈ B.1 := by rw [hA.2]; exact mem_erase.2 ⟨hd, hdA⟩
      obtain ⟨W, hW⟩ := out_edge h1 B this
      exact ⟨B, W, hW.1, hW.2, Or.inr rfl⟩
    · obtain ⟨U, hU⟩ := in_edge h3 A hdA
      exact ⟨U, A, hU.1, hU.2, Or.inl rfl⟩

end
end construction

/-! ## Connected examples with any multiple -/

section connected
variable {k : ℕ} {V : Type*} {E : V → V → Prop} {col : V → V → Fin (2 * k + 1)}

/-- In a finite digraph with equal in- and outdegrees nothing enters a set that no edge leaves. -/
lemma closed_back [Finite V] (h : IsMM k E col) (R : Set V) (hR : ∀ x ∈ R, ∀ y, E x y → y ∈ R) :
    ∀ y ∈ R, ∀ x, E x y → x ∈ R := by
  classical
  have := Fintype.ofFinite V
  have ho : ∀ x, ∑ y, (if E x y then 1 else 0) = k := by
    intro x
    rw [← card_filter, ← h.out_degree x, Set.ncard_eq_toFinset_card']; congr 1; ext; simp
  have hi : ∀ y, ∑ x, (if E x y then 1 else 0) = k := by
    intro y
    rw [← card_filter, ← h.in_degree y, Set.ncard_eq_toFinset_card']; congr 1; ext; simp
  let F := univ.filter fun x => x ∈ R
  have hF : ∀ x, x ∈ F ↔ x ∈ R := fun x => by simp [F]
  have h1 : ∑ y ∈ F, ∑ x ∈ F, (if E x y then 1 else 0) = ∑ y ∈ F, ∑ x, (if E x y then 1 else 0) := by
    rw [sum_congr rfl fun y _ => hi y, sum_comm, ← sum_congr rfl fun y _ => ho y]
    refine sum_congr rfl fun x hx => ?_
    refine sum_subset (subset_univ _) fun y _ hy => if_neg fun e => hy ((hF y).2 (hR x ((hF x).1 hx) y e))
  have h2 := (sum_eq_sum_iff_of_le fun y _ =>
    sum_le_sum_of_subset (f := fun x => if E x y then 1 else 0) (subset_univ F)).1 h1
  intro y hy x hxy
  by_contra hx
  have h3 := h2 y ((hF y).2 hy)
  have h4 := sum_sdiff (f := fun x => if E x y then 1 else 0) (subset_univ F)
  have h5 : ∑ x ∈ univ \ F, (if E x y then 1 else 0) = 0 := by omega
  have h6 := (sum_eq_zero_iff.1 h5) x (by simp [hF, hx])
  simp [hxy] at h6

lemma D_connected {m : S k → Fin (2 * k + 1)} (h1 : ∀ A, m A ∉ A.1)
    (h2 : Function.Injective fun A => insert (m A) A.1)
    (h3 : ∀ Q : Finset (Fin (2 * k + 1)), Q.card = k + 1 → ∃ A, insert (m A) A.1 = Q) (A B : S k) :
    Relation.ReflTransGen (D m) A B := by
  let R : Set (S k) := {B | Relation.ReflTransGen (D m) A B}
  have hR : ∀ x ∈ R, ∀ y, D m x y → y ∈ R := fun x hx y e => Relation.ReflTransGen.tail hx e
  have hb := closed_back (D_isMM h1 h2 h3) R hR
  -- all `k`-sets inside `P w` are in `R` as soon as one of them is
  have step : ∀ (X Y : S k) c c', c ∉ X.1 → c' ∉ Y.1 → insert c X.1 = insert c' Y.1 → X ∈ R → Y ∈ R := by
    intro X Y c c' hc hc' e hX
    obtain ⟨W, hW⟩ := h3 (insert c X.1) (by rw [card_insert_of_notMem hc, X.2])
    have key : ∀ (Z : S k) d, d ∉ Z.1 → insert (m W) W.1 = insert d Z.1 → Z = W ∨ D m W Z := by
      intro Z d hd e
      by_cases hdW : d ∈ W.1
      · exact Or.inr ⟨d, hdW, by rw [e, erase_insert hd]⟩
      · left
        apply Subtype.ext
        symm
        apply eq_of_subset_of_card_le _ (by rw [W.2, Z.2])
        intro a ha
        exact (mem_insert.1 (e ▸ mem_insert_of_mem ha : a ∈ insert d Z.1)).resolve_left fun h => hdW (h ▸ ha)
    have hWR : W ∈ R := by
      rcases key X c hc hW with rfl | h
      · exact hX
      · exact hb X hX W h
    rcases key Y c' hc' (hW.trans e) with rfl | h
    · exact hWR
    · exact hR W hWR Y h
  have := johnson (k := k) (fun O => ∃ h : O.card = k, (⟨O, h⟩ : S k) ∈ R) (by
    intro O O' c c' hO hO' hc hc' e
    apply propext
    constructor
    · rintro ⟨_, h⟩; exact ⟨hO', step ⟨O, hO⟩ ⟨O', hO'⟩ c c' hc hc' e h⟩
    · rintro ⟨_, h⟩; exact ⟨hO, step ⟨O', hO'⟩ ⟨O, hO⟩ c' c hc' hc e.symm h⟩) _ A.1 B.1 A.2 B.2 rfl
  have h4 : ∃ h : A.1.card = k, (⟨A.1, h⟩ : S k) ∈ R := ⟨A.2, Relation.ReflTransGen.refl⟩
  obtain ⟨_, h5⟩ := cast this h4
  exact h5

/-- `t` copies; the edges that leave `x` go `s x` copies further. -/
lemma cover (h : IsMM k E col) {t : ℕ} (s : V → ZMod t) :
    IsMM k (V := V × ZMod t) (fun p q => E p.1 q.1 ∧ q.2 = p.2 + s p.1) (fun p q => col p.1 q.1) where
  loopless p hp := h.loopless _ hp.1
  no_opposite p q hp hq := h.no_opposite _ _ hp.1 hq.1
  out_degree p := by
    rw [← h.out_degree p.1, ← Set.ncard_image_of_injective {y | E p.1 y}
      (f := fun y => (y, p.2 + s p.1)) (fun a b e => (Prod.ext_iff.1 e).1)]
    congr 1; ext ⟨y, j⟩
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨y, h1, Prod.ext rfl h2.symm⟩
    · rintro ⟨y', h1, h2⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h2
      exact ⟨h1, rfl⟩
  in_degree q := by
    rw [← h.in_degree q.1, ← Set.ncard_image_of_injective {x | E x q.1}
      (f := fun x => (x, q.2 - s x)) (fun a b e => (Prod.ext_iff.1 e).1)]
    congr 1; ext ⟨x, j⟩
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨x, h1, Prod.ext rfl ?_⟩
      have h2' : q.2 = j + s x := h2
      simp [h2']
    · rintro ⟨x', h1, h2⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h2
      exact ⟨h1, by simp⟩
  matching := by
    rintro ⟨x, i⟩ ⟨y, j⟩ ⟨u, i'⟩ ⟨v, j'⟩ ⟨h1, h2⟩ ⟨h3, h4⟩ e hor
    simp only at h1 h2 h3 h4 e
    have hor' : x = u ∨ x = v ∨ y = u ∨ y = v := by
      rcases hor with a | a | a | a
      · exact Or.inl (Prod.ext_iff.1 a).1
      · exact Or.inr (Or.inl (Prod.ext_iff.1 a).1)
      · exact Or.inr (Or.inr (Or.inl (Prod.ext_iff.1 a).1))
      · exact Or.inr (Or.inr (Or.inr (Prod.ext_iff.1 a).1))
    obtain ⟨rfl, rfl⟩ := h.matching _ _ _ _ h1 h3 e hor'
    have hij : i = i' := by
      rcases hor with a | a | a | a
      · exact (Prod.ext_iff.1 a).2
      · have a' : x = y := (Prod.ext_iff.1 a).1
        subst a'; exact absurd h1 (h.loopless _)
      · have a' : y = x := (Prod.ext_iff.1 a).1
        subst a'; exact absurd h1 (h.loopless _)
      · have : j = j' := (Prod.ext_iff.1 a).2
        rw [h2, h4] at this
        exact add_right_cancel this
    subst hij
    exact ⟨rfl, by rw [h2, h4]⟩
  domatic := by
    rintro ⟨x, i⟩ ⟨y, j⟩ ⟨h1, h2⟩ c hc
    obtain ⟨u, v, h3, h4, rfl | rfl⟩ := h.domatic x y h1 c hc
    · exact ⟨(u, i - s u), (v, i), ⟨h3, by simp⟩, h4, Or.inl rfl⟩
    · exact ⟨(y, j), (v, j + s y), ⟨h3, rfl⟩, h4, Or.inr rfl⟩

/-- Other names for the vertices. -/
lemma relabel {W : Type*} (h : IsMM k E col) (e : W ≃ V) :
    IsMM k (fun a b => E (e a) (e b)) (fun a b => col (e a) (e b)) where
  loopless a := h.loopless _
  no_opposite a b := h.no_opposite _ _
  out_degree a := by
    rw [← h.out_degree (e a), ← Set.ncard_image_of_injective _ e.injective]
    congr 1; ext y
    exact ⟨by rintro ⟨b, hb, rfl⟩; exact hb, fun hy => ⟨e.symm y, by simpa using hy, by simp⟩⟩
  in_degree b := by
    rw [← h.in_degree (e b), ← Set.ncard_image_of_injective _ e.injective]
    congr 1; ext y
    exact ⟨by rintro ⟨b, hb, rfl⟩; exact hb, fun hy => ⟨e.symm y, by simpa using hy, by simp⟩⟩
  matching a b c d h1 h2 h3 h4 := by
    obtain ⟨h5, h6⟩ := h.matching _ _ _ _ h1 h2 h3 (by simpa using h4)
    exact ⟨e.injective h5, e.injective h6⟩
  domatic a b h1 c hc := by
    obtain ⟨u, v, h2, h3, h4⟩ := h.domatic _ _ h1 c hc
    refine ⟨e.symm u, e.symm v, by simpa using h2, by simpa using h3, ?_⟩
    rcases h4 with rfl | rfl <;> simp

/-- If all edges that leave `x₀` go to the next copy and all others stay, the cover is connected. -/
lemma cover_connected {t : ℕ} [NeZero t] (hE : ∀ x y, Relation.ReflTransGen E x y) (s : V → ZMod t) (x₀ y₀ : V)
    (h0 : E x₀ y₀) (hs : s x₀ = 1) (hs' : ∀ x, x ≠ x₀ → s x = 0) (p q : V × ZMod t) :
    Relation.ReflTransGen (fun p q : V × ZMod t => E p.1 q.1 ∧ q.2 = p.2 + s p.1) p q := by
  set G := fun p q : V × ZMod t => E p.1 q.1 ∧ q.2 = p.2 + s p.1 with hG
  have to0 : ∀ x i, Relation.ReflTransGen G (x, i) (x₀, i) := by
    intro x
    induction hE x x₀ using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun i => Relation.ReflTransGen.refl
    | @head a b hab _ ih =>
      intro i
      by_cases ha : a = x₀
      · subst ha; exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (b := (b, i)) ⟨hab, by simp [hs' a ha]⟩ (ih i)
  have up : ∀ i, Relation.ReflTransGen G (x₀, i) (x₀, i + 1) := fun i =>
    Relation.ReflTransGen.head (b := (y₀, i + 1)) ⟨h0, by simp [hs]⟩ (to0 y₀ (i + 1))
  have ups : ∀ (n : ℕ) i, Relation.ReflTransGen G (x₀, i) (x₀, i + n) := by
    intro n
    induction n with
    | zero => intro i; simpa using Relation.ReflTransGen.refl
    | succ n ih =>
      intro i
      have := (ih i).trans (up (i + n))
      rwa [add_assoc, ← Nat.cast_succ] at this
  have all : ∀ i j, Relation.ReflTransGen G (x₀, i) (x₀, j) := by
    intro i j
    have := ups (j - i).val i
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
  have from0 : ∀ y j, ∃ i, Relation.ReflTransGen G (x₀, i) (y, j) := by
    intro y
    induction hE x₀ y with
    | refl => exact fun j => ⟨j, Relation.ReflTransGen.refl⟩
    | @tail a b _ hab ih =>
      intro j
      obtain ⟨i, hi⟩ := ih (j - s a)
      exact ⟨i, hi.tail ⟨hab, by simp⟩⟩
  obtain ⟨i, hi⟩ := from0 q.1 q.2
  exact ((to0 p.1 p.2).trans (all _ i)).trans hi

end connected

/-! ## The theorems -/

/-- **Zelinka's problem.** Yes for every `k`, already with `(2k+1).choose k` vertices. -/
theorem exists_choose (k : ℕ) : ∃ (E : Fin ((2 * k + 1).choose k) → Fin ((2 * k + 1).choose k) → Prop)
    (col : Fin ((2 * k + 1).choose k) → Fin ((2 * k + 1).choose k) → Fin (2 * k + 1)), IsMM k E col := by
  obtain ⟨m, h1, h2, h3⟩ := exists_matching k
  have e : Fin ((2 * k + 1).choose k) ≃ S k :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_finset_len, Fintype.card_fin])).symm
  exact ⟨_, _, relabel (D_isMM h1 h2 h3) e⟩

/-- **All possible numbers of vertices.** For `k ≥ 1` there is a digraph with an MM-partition and `n ≥ 1` vertices
if and only if `n` is a multiple of `(2k+1).choose k`. It can be chosen strongly connected. -/
theorem exists_iff_dvd {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    ((∃ (E : Fin n → Fin n → Prop) (col : Fin n → Fin n → Fin (2 * k + 1)), IsMM k E col) ↔
      (2 * k + 1).choose k ∣ n) ∧
    ((∃ (E : Fin n → Fin n → Prop) (col : Fin n → Fin n → Fin (2 * k + 1)), IsMM k E col ∧
        ∀ x y, Relation.ReflTransGen E x y) ↔ (2 * k + 1).choose k ∣ n) := by
  have hd : ∀ (E : Fin n → Fin n → Prop) (col : Fin n → Fin n → Fin (2 * k + 1)), IsMM k E col →
      (2 * k + 1).choose k ∣ n := fun E col h => by simpa using choose_dvd_card h
  have main : (2 * k + 1).choose k ∣ n → ∃ (E : Fin n → Fin n → Prop) (col : Fin n → Fin n → Fin (2 * k + 1)),
      IsMM k E col ∧ ∀ x y, Relation.ReflTransGen E x y := by
    classical
    rintro ⟨t, ht⟩
    have : NeZero t := ⟨by rintro rfl; omega⟩
    obtain ⟨m, h1, h2, h3⟩ := exists_matching k
    obtain ⟨A₀, hA₀⟩ : ∃ A : Finset (Fin (2 * k + 1)), A.card = k := by
      obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (2 * k + 1)))) (n := k)
        (by rw [card_univ, Fintype.card_fin]; omega)
      exact ⟨A, hA⟩
    obtain ⟨c, hc⟩ := card_pos.1 (show 0 < A₀.card by omega)
    obtain ⟨B₀, hB₀, -⟩ := out_edge h1 ⟨A₀, hA₀⟩ hc
    have e : Fin n ≃ S k × ZMod t := (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_finset_len, Fintype.card_fin, ZMod.card, ht])).symm
    let s : S k → ZMod t := fun A => if A = ⟨A₀, hA₀⟩ then 1 else 0
    refine ⟨_, _, relabel (cover (D_isMM h1 h2 h3) s) e, ?_⟩
    intro x y
    have hcon := cover_connected (D_connected h1 h2 h3) s ⟨A₀, hA₀⟩ B₀ hB₀ (by simp [s])
      (fun x hx => by simp [s, hx]) (e x) (e y)
    have := hcon.lift e.symm (p := fun a b => D m (e a).1 (e b).1 ∧ (e b).2 = (e a).2 + s (e a).1)
      (fun a b h => by simpa only [Function.onFun, Equiv.apply_symm_apply] using h)
    simpa only [Function.onFun, Equiv.symm_apply_apply] using this
  exact ⟨⟨fun ⟨E, col, h⟩ => hd E col h, fun h => let ⟨E, col, h1, _⟩ := main h; ⟨E, col, h1⟩⟩,
    ⟨fun ⟨E, col, h, _⟩ => hd E col h, main⟩⟩

end EdgeDomatic

#print axioms EdgeDomatic.exists_choose
#print axioms EdgeDomatic.choose_dvd_card
#print axioms EdgeDomatic.exists_iff_dvd
