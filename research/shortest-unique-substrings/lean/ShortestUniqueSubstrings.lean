import Mathlib

/-!
# Shortest unique substrings over a fixed alphabet

A shortest unique substring (SUS) of a word for a position `p` is an interval that covers `p`, whose
word occurs only once, and that is as short as possible. `SUSs w` is the set of all SUSs of `w`, for
all positions together. T. Mieno, S. Inenaga, H. Bannai and M. Takeda (2017) conjectured that for a
fixed number `σ` of letters the maximum of `(SUSs w).card` over the words of length `n` is
`n + σ - 2`.

* `card_abbbc`, `card_aabaaaabb`: 7 SUSs for `n = 5, σ = 3`, and 10 SUSs for `n = 9, σ = 2`.
* `conjecture_false`: for every `σ ≥ 2` and all `n ≥ 2σ + 14` there is a word with exactly `σ`
  letters and more than `n + σ - 2` SUSs. `conjecture_false_binary`: for `σ = 2` and all `n ≥ 12`.
* `linear_excess`: for every `σ ≥ 3` and all large `n` there is one with at least `(1 + 1/1000) n`.
* `factor_sixteen_fifteenths`: for every `σ ≥ 3` and `c < 16/15` there are arbitrarily long words
  with more than `c n` SUSs.

Sections 1 and 2 have the definitions and the lower bound for the number of SUSs (changes of the
height, plus SUSs without smaller unique pieces). Sections 3 and 4 have the words
`a 1 b 1 … 1 2 1100010010100000 1 … 1`. Sections 5 and 6 have the linear excess: the numbers
`0, 1, 2, …` in binary, each with a tag that shows all its bits in a dense code with three letters.
-/

namespace ShortestUniqueSubstrings

/-! ## 1. Definitions -/

section Defs
variable {α : Type*} [DecidableEq α]

/-- The piece of `w` with `ℓ` letters that starts at position `i` (positions are `0, 1, 2, …`). -/
def piece (w : List α) (i ℓ : ℕ) : List α := (w.drop i).take ℓ

/-- The interval of `ℓ ≥ 1` positions from `i` on lies in `w`, and its word occurs only there. -/
def IsUnique (w : List α) (i ℓ : ℕ) : Prop :=
  0 < ℓ ∧ i + ℓ ≤ w.length ∧
    ∀ i' < w.length, i' + ℓ ≤ w.length → piece w i' ℓ = piece w i ℓ → i' = i

/-- The interval `(i, ℓ)` is a shortest unique substring for the position `p`: it is unique, it
covers `p`, and no shorter unique interval covers `p`. -/
def IsSUS (w : List α) (p i ℓ : ℕ) : Prop :=
  IsUnique w i ℓ ∧ i ≤ p ∧ p < i + ℓ ∧
    ∀ ℓ' < ℓ, ∀ i' < p + 1, p < i' + ℓ' → ¬ IsUnique w i' ℓ'

instance (w : List α) (i ℓ : ℕ) : Decidable (IsUnique w i ℓ) := by
  unfold IsUnique; infer_instance

instance (w : List α) (p i ℓ : ℕ) : Decidable (IsSUS w p i ℓ) := by
  unfold IsSUS; infer_instance

/-- The set of all shortest unique substrings of `w`, for all positions together, as intervals
`(start, length)`. -/
def SUSs (w : List α) : Finset (ℕ × ℕ) :=
  (Finset.range w.length ×ˢ Finset.range (w.length + 1)).filter
    fun I => ∃ p < w.length, IsSUS w p I.1 I.2

lemma mem_SUSs {w : List α} {i ℓ : ℕ} : (i, ℓ) ∈ SUSs w ↔ ∃ p, IsSUS w p i ℓ := by
  simp only [SUSs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨_, p, _, h⟩; exact ⟨p, h⟩
  · rintro ⟨p, h⟩
    obtain ⟨⟨h0, h1, _⟩, h3, h4, _⟩ := id h
    exact ⟨⟨by omega, by omega⟩, p, by omega, h⟩

end Defs

/-- `abbbc` has 7 shortest unique substrings; `n + σ - 2 = 5 + 3 - 2 = 6`. -/
theorem card_abbbc : (SUSs ([0, 1, 1, 1, 2] : List (Fin 3))).card = 7 := by decide +kernel

/-- `aabaaaabb` has 10 shortest unique substrings; `n + σ - 2 = 9 + 2 - 2 = 9`. -/
theorem card_aabaaaabb :
    (SUSs ([0, 0, 1, 0, 0, 0, 0, 1, 1] : List (Fin 2))).card = 10 := by decide +kernel

/-! ## 2. Words as functions, heights, and a lower bound for the number of SUSs -/

section Heights
variable {α : Type*} [DecidableEq α]

/-- The word `T 0, T 1, …, T (n-1)`. -/
def word (T : ℕ → α) (n : ℕ) : List α := (List.range n).map T

omit [DecidableEq α] in
@[simp] lemma length_word (T : ℕ → α) (n : ℕ) : (word T n).length = n := by simp [word]

omit [DecidableEq α] in
lemma piece_word_eq {T : ℕ → α} {n i i' ℓ : ℕ} (h : i + ℓ ≤ n) (h' : i' + ℓ ≤ n) :
    piece (word T n) i' ℓ = piece (word T n) i ℓ ↔ ∀ j < ℓ, T (i' + j) = T (i + j) := by
  constructor
  · intro e j hj
    have := congrArg (fun l => l[j]?) e
    simp only [piece, word, List.getElem?_take, hj, if_true, List.getElem?_drop, List.getElem?_map] at this
    rw [List.getElem?_range (by omega), List.getElem?_range (by omega)] at this
    simpa using this
  · intro e
    apply List.ext_getElem?
    intro j
    simp only [piece, word, List.getElem?_take, List.getElem?_drop, List.getElem?_map]
    split_ifs with hj
    · rw [List.getElem?_range (by omega), List.getElem?_range (by omega)]
      simpa using e j hj
    · rfl

/-- Uniqueness for words given as functions. -/
def U (T : ℕ → α) (n i ℓ : ℕ) : Prop :=
  0 < ℓ ∧ i + ℓ ≤ n ∧ ∀ i', i' + ℓ ≤ n → (∀ j < ℓ, T (i' + j) = T (i + j)) → i' = i

omit [DecidableEq α] in
lemma isUnique_word {T : ℕ → α} {n i ℓ : ℕ} : IsUnique (word T n) i ℓ ↔ U T n i ℓ := by
  unfold IsUnique U
  rw [length_word]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, h1, fun i' h e => h2 i' (by omega) h ((piece_word_eq h1 h).2 e)⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, h1, fun i' _ h e => h2 i' h ((piece_word_eq h1 h).1 e)⟩

variable {T : ℕ → α} {n : ℕ}

omit [DecidableEq α] in
lemma U.extend_right {i ℓ : ℕ} (h : U T n i ℓ) (h1 : i + ℓ + 1 ≤ n) : U T n i (ℓ + 1) :=
  ⟨by omega, by omega, fun i' a b => h.2.2 i' (by omega) fun j hj => b j (by omega)⟩

omit [DecidableEq α] in
lemma U.extend_left {i ℓ : ℕ} (h : U T n (i + 1) ℓ) : U T n i (ℓ + 1) := by
  refine ⟨by omega, by have := h.2.1; omega, fun i' a b => ?_⟩
  have := h.2.2 (i' + 1) (by omega) fun j hj => by
    have := b (j + 1) (by omega)
    rwa [show i' + 1 + j = i' + (j + 1) by omega, show i + 1 + j = i + (j + 1) by omega]
  omega

omit [DecidableEq α] in
lemma U_full (hn : 0 < n) : U T n 0 n := ⟨hn, by omega, fun i' h _ => by omega⟩

/-- The height of a position: the length of its shortest unique substrings. -/
noncomputable def height (T : ℕ → α) (n p : ℕ) : ℕ :=
  sInf {ℓ | ∃ i, U T n i ℓ ∧ i ≤ p ∧ p < i + ℓ}

omit [DecidableEq α] in
lemma height_le {i ℓ p : ℕ} (h : U T n i ℓ) (h1 : i ≤ p) (h2 : p < i + ℓ) : height T n p ≤ ℓ :=
  Nat.sInf_le ⟨i, h, h1, h2⟩

omit [DecidableEq α] in
lemma height_spec {p : ℕ} (hp : p < n) :
    ∃ i, U T n i (height T n p) ∧ i ≤ p ∧ p < i + height T n p :=
  Nat.sInf_mem (s := {ℓ | ∃ i, U T n i ℓ ∧ i ≤ p ∧ p < i + ℓ})
    ⟨n, 0, U_full (by omega), by omega, by omega⟩

omit [DecidableEq α] in
lemma le_height {p h : ℕ} (hp : p < n)
    (H : ∀ i ℓ, i ≤ p → p < i + ℓ → i + ℓ ≤ n → ℓ < h → ¬ U T n i ℓ) : h ≤ height T n p := by
  obtain ⟨i, h1, h2, h3⟩ := height_spec (T := T) hp
  by_contra hc
  exact H i _ h2 h3 h1.2.1 (by omega) h1

lemma mem_SUSs_word {i ℓ : ℕ} :
    (i, ℓ) ∈ SUSs (word T n) ↔ ∃ p, U T n i ℓ ∧ i ≤ p ∧ p < i + ℓ ∧ ℓ = height T n p := by
  rw [mem_SUSs]
  refine exists_congr fun p => ?_
  unfold IsSUS
  simp only [isUnique_word]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, le_antisymm (le_height (by have := h1.2.1; omega) ?_) (height_le h1 h2 h3)⟩
    intro i' ℓ' a b _ d e
    exact h4 ℓ' d i' (by omega) b e
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun ℓ' a i' b c d => ?_⟩
    have := height_le d (by omega) c
    omega

/-- The positions `q < x` where the height changes from `q` to `q + 1`. -/
noncomputable def changes (T : ℕ → α) (n x : ℕ) : Finset ℕ :=
  (Finset.range x).filter fun q => height T n q ≠ height T n (q + 1)

omit [DecidableEq α] in
/-- At an upward change there is a SUS that ends at `q + 1`. -/
lemma up_change {q : ℕ} (hq : q + 1 < n) (h : height T n q < height T n (q + 1)) :
    ∃ i, i ≤ q ∧ i + height T n (q + 1) = q + 2 ∧ U T n i (height T n (q + 1)) ∧
      U T n i (height T n (q + 1) - 1) ∧ height T n (q + 1) = height T n q + 1 := by
  obtain ⟨i, h1, h2, h3⟩ := height_spec (T := T) (n := n) (p := q) (by omega)
  have h4 : i + height T n q = q + 1 := by
    by_contra hc
    have := height_le h1 (show i ≤ q + 1 by omega) (by omega)
    omega
  have h5 := h1.extend_right (by omega)
  have h6 := height_le h5 (show i ≤ q + 1 by omega) (by omega)
  have h7 : height T n (q + 1) = height T n q + 1 := by omega
  exact ⟨i, h2, by omega, by rw [h7]; exact h5, by rw [h7]; exact h1, h7⟩

omit [DecidableEq α] in
/-- At a downward change there is a SUS that starts at `q`. -/
lemma down_change {q : ℕ} (hq : q + 1 < n) (h : height T n (q + 1) < height T n q) :
    U T n q (height T n q) ∧ U T n (q + 1) (height T n q - 1) ∧ 1 < height T n q ∧
      height T n q = height T n (q + 1) + 1 := by
  obtain ⟨i, h1, h2, h3⟩ := height_spec (T := T) (n := n) (p := q + 1) hq
  have h4 : i = q + 1 := by
    by_contra hc
    have := height_le h1 (show i ≤ q by omega) (by omega)
    omega
  subst h4
  have h5 := h1.extend_left
  have h6 := height_le h5 (show q ≤ q by omega) (by omega)
  have h7 : height T n q = height T n (q + 1) + 1 := by omega
  have := h1.1
  exact ⟨by rw [h7]; exact h5, by rw [h7]; exact h1, by omega, h7⟩

omit [DecidableEq α] in
lemma height_step {q : ℕ} (hq : q + 1 < n) :
    height T n q ≤ height T n (q + 1) + 1 ∧ height T n (q + 1) ≤ height T n q + 1 := by
  constructor
  · by_contra hc
    obtain ⟨_, _, _, h⟩ := down_change (T := T) hq (by omega)
    omega
  · by_contra hc
    obtain ⟨_, _, _, _, _, h⟩ := up_change (T := T) hq (by omega)
    omega

omit [DecidableEq α] in
/-- Between two positions the height changes at least as often as the difference of the heights. -/
lemma height_diff {p q : ℕ} (hpq : p ≤ q) (hq : q < n) :
    height T n q + (changes T n p).card ≤ height T n p + (changes T n q).card ∧
    height T n p + (changes T n p).card ≤ height T n q + (changes T n q).card := by
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ q hpq ih =>
    have ih := ih (by omega)
    have hs := height_step (T := T) hq
    have : (changes T n (q + 1)).card =
        (changes T n q).card + if height T n q ≠ height T n (q + 1) then 1 else 0 := by
      unfold changes
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · simp
    rw [this]
    split_ifs with h <;> omega

/-- **Lower bound for the number of SUSs.** The changes of the height, and SUSs that contain no
unique piece with one letter less, together are at most as many as all SUSs. -/
lemma card_SUSs_ge (A : Finset (ℕ × ℕ))
    (hA : ∀ I ∈ A, I ∈ SUSs (word T n) ∧ ¬ U T n I.1 (I.2 - 1) ∧ ¬ U T n (I.1 + 1) (I.2 - 1))
    {x : ℕ} (hx : x + 1 ≤ n) : A.card + (changes T n x).card ≤ (SUSs (word T n)).card := by
  classical
  let f : ℕ → ℕ × ℕ := fun q =>
    if height T n q < height T n (q + 1) then (q + 2 - height T n (q + 1), height T n (q + 1))
    else (q, height T n q)
  have hC : ∀ q ∈ changes T n x, q + 1 < n ∧ height T n q ≠ height T n (q + 1) := by
    intro q hq
    simp only [changes, Finset.mem_filter, Finset.mem_range] at hq
    exact ⟨by omega, hq.2⟩
  have hinj : Set.InjOn f (changes T n x) := by
    have key : ∀ q q', q + 1 < n → q' + 1 < n → height T n q < height T n (q + 1) →
        height T n (q' + 1) < height T n q' →
        (q + 2 - height T n (q + 1), height T n (q + 1)) ≠ (q', height T n q') := by
      intro q q' h1 h2 h3 h4 e
      obtain ⟨i, a, b, _⟩ := up_change h1 h3
      obtain ⟨_, c, d, _⟩ := down_change h2 h4
      simp only [Prod.mk.injEq] at e
      have := height_le c (show q' + 1 ≤ q + 1 by omega) (by omega)
      omega
    intro q hq q' hq' e
    obtain ⟨h1, h2⟩ := hC q hq
    obtain ⟨h1', h2'⟩ := hC q' hq'
    simp only [f] at e
    split_ifs at e with a b b
    · obtain ⟨i, _, b1, _⟩ := up_change h1 a
      obtain ⟨i', _, b1', _⟩ := up_change h1' b
      simp only [Prod.mk.injEq] at e
      omega
    · exact absurd e (key q q' h1 h1' a (by omega))
    · exact absurd e.symm (key q' q h1' h1 b (by omega))
    · simp only [Prod.mk.injEq] at e
      exact e.1
  have hf : ∀ q ∈ changes T n x, f q ∈ SUSs (word T n) ∧
      (U T n (f q).1 ((f q).2 - 1) ∨ U T n ((f q).1 + 1) ((f q).2 - 1)) := by
    intro q hq
    obtain ⟨h1, h2⟩ := hC q hq
    simp only [f]
    split_ifs with a
    · obtain ⟨i, b1, b2, b3, b4, _⟩ := up_change h1 a
      have : q + 2 - height T n (q + 1) = i := by omega
      rw [this]
      exact ⟨mem_SUSs_word.2 ⟨q + 1, b3, by omega, by omega, rfl⟩, Or.inl b4⟩
    · obtain ⟨b1, b2, b3, _⟩ := down_change (T := T) h1 (by omega)
      exact ⟨mem_SUSs_word.2 ⟨q, b1, le_refl _, by omega, rfl⟩, Or.inr b2⟩
  have hdis : Disjoint A ((changes T n x).image f) := by
    rw [Finset.disjoint_left]
    intro I hI hI'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hI'
    obtain ⟨_, h1, h2⟩ := hA _ hI
    rcases (hf q hq).2 with h | h
    · exact h1 h
    · exact h2 h
  rw [← Finset.card_image_of_injOn hinj, ← Finset.card_union_of_disjoint hdis]
  apply Finset.card_le_card
  intro I hI
  rcases Finset.mem_union.1 hI with h | h
  · exact (hA I h).1
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
    exact (hf q hq).1

end Heights

/-! ## 3. Constant excess: a fixed word followed by a run -/

/-- The word `v` followed by letters `1` without end. -/
def pad (v : List ℕ) (j : ℕ) : ℕ := v.getD j 1

lemma pad_of_ge {v : List ℕ} {j : ℕ} (h : v.length ≤ j) : pad v j = 1 := by
  simp [pad, h]

/-- What a computation has to check for the word `v` and the list `F` of intervals (each with a
position `p` for which it is a SUS). `c + 1` is the length of `v`. -/
def Certificate (v : List ℕ) (c : ℕ) (F : Finset (ℕ × ℕ × ℕ)) : Prop :=
  v.length = c + 1 ∧
  -- the intervals of `F` are unique
  (∀ I ∈ F, 0 < I.2.1 ∧ I.1 + I.2.1 ≤ c + 3 ∧ I.1 ≤ I.2.2 ∧ I.2.2 < I.1 + I.2.1 ∧
    (∃ j < I.2.1, pad v (I.1 + j) ≠ 1) ∧
    ∀ i' < c + 1, i' ≠ I.1 → ∃ j < I.2.1, pad v (i' + j) ≠ pad v (I.1 + j)) ∧
  -- shorter intervals that cover the same position are repeated
  (∀ I ∈ F, ∀ ℓ < I.2.1, ∀ i < I.2.2 + 1, I.2.2 < i + ℓ →
    ∃ i' < c + 3, i' ≠ i ∧ i' + ℓ ≤ c + 3 ∧ ∀ j < ℓ, pad v (i' + j) = pad v (i + j)) ∧
  -- the last letter of `v`, followed by `11`, is unique, and there is no `111` in `v11`
  pad v c ≠ 1 ∧
  (∀ i < c, ∃ j < 3, pad v (i + j) ≠ pad v (c + j)) ∧
  (∀ i < c + 1, ∃ j < 3, pad v (i + j) ≠ 1) ∧
  (∀ I ∈ F, I.1 + I.2.1 ≤ c + 2 ∨ I.1 < c) ∧
  (F.image fun I => (I.1, I.2.1)).card = F.card

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 2000 in
instance (v : List ℕ) (c : ℕ) (F : Finset (ℕ × ℕ × ℕ)) : Decidable (Certificate v c F) := by
  unfold Certificate; infer_instance

/-- With a certificate, `v` followed by `r ≥ 3` letters `1` has at least `|F| + r - 1` SUSs. -/
lemma Certificate.card_le {v : List ℕ} {c : ℕ} {F : Finset (ℕ × ℕ × ℕ)} (h : Certificate v c F)
    {r : ℕ} (hr : 3 ≤ r) : F.card + r ≤ (SUSs (word (pad v) (c + 1 + r))).card + 1 := by
  obtain ⟨hv, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have one : ∀ j, c + 1 ≤ j → pad v j = 1 := fun j hj => pad_of_ge (by omega)
  let G : Finset (ℕ × ℕ) := (Finset.Icc 3 r).image fun ℓ => (c, ℓ)
  have hG : G.card = r - 2 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
    simp
  have hFG : Disjoint (F.image fun I => (I.1, I.2.1)) G := by
    rw [Finset.disjoint_left]
    intro I hI hG
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hI
    obtain ⟨ℓ, hℓ, e⟩ := Finset.mem_image.1 hG
    simp only [Prod.mk.injEq, Finset.mem_Icc] at e hℓ
    have := h6 J hJ
    omega
  have hlast : (c + 1, r) ∉ (F.image fun I => (I.1, I.2.1)) ∪ G := by
    rw [Finset.mem_union]
    rintro (h | h)
    · obtain ⟨J, hJ, e⟩ := Finset.mem_image.1 h
      simp only [Prod.mk.injEq] at e
      have := (h1 J hJ).2.1
      omega
    · obtain ⟨ℓ, hℓ, e⟩ := Finset.mem_image.1 h
      simp only [Prod.mk.injEq] at e
      omega
  have hsub : insert (c + 1, r) ((F.image fun I => (I.1, I.2.1)) ∪ G) ⊆
      SUSs (word (pad v) (c + 1 + r)) := by
    intro I hI
    rcases Finset.mem_insert.1 hI with rfl | hI
    · -- the complete run
      have hU : U (pad v) (c + 1 + r) (c + 1) r := by
        refine ⟨by omega, le_refl _, fun i' hi' e => ?_⟩
        by_contra hne
        obtain ⟨j, hj, hj'⟩ := h5 i' (by omega)
        exact hj' ((e j (by omega)).trans (one _ (by omega)))
      refine mem_SUSs_word.2 ⟨c + r, hU, by omega, by omega, le_antisymm (le_height (by omega) ?_)
        (height_le hU (by omega) (by omega))⟩
      intro i ℓ a b d e hu
      have := hu.2.2 (if i = c + 1 then c + 2 else c + 1) (by split_ifs <;> omega) (by
        intro j hj
        rw [one _ (by split_ifs <;> omega), one _ (by omega)])
      split_ifs at this <;> omega
    · rcases Finset.mem_union.1 hI with hI | hI
      · obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hI
        obtain ⟨a1, a2, a3, a4, ⟨j0, a5, a5'⟩, a6⟩ := h1 J hJ
        have hU : U (pad v) (c + 1 + r) J.1 J.2.1 := by
          refine ⟨a1, by omega, fun i' hi' e => ?_⟩
          by_contra hne
          by_cases hc : i' < c + 1
          · obtain ⟨j, hj, hj'⟩ := a6 i' hc hne
            exact hj' (e j hj)
          · exact a5' ((e j0 a5).symm.trans (one _ (by omega)))
        refine mem_SUSs_word.2 ⟨J.2.2, hU, a3, a4, le_antisymm (le_height (by omega) ?_)
          (height_le hU a3 a4)⟩
        intro i ℓ a b d e hu
        obtain ⟨i', b1, b2, b3, b4⟩ := h2 J hJ ℓ e i (by omega) b
        exact b2 (hu.2.2 i' (by omega) b4)
      · obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.1 hI
        rw [Finset.mem_Icc] at hℓ
        have hU : U (pad v) (c + 1 + r) c ℓ := by
          refine ⟨by omega, by omega, fun i' hi' e => ?_⟩
          by_contra hne
          by_cases hc : i' < c
          · obtain ⟨j, hj, hj'⟩ := h4 i' hc
            exact hj' (e j (by omega))
          · exact h3 ((e 0 (by omega)).symm.trans (one _ (by omega)))
        refine mem_SUSs_word.2 ⟨c + ℓ - 1, hU, by omega, by omega,
          le_antisymm (le_height (by omega) ?_) (height_le hU (by omega) (by omega))⟩
        intro i ℓ' a b d e hu
        have := hu.2.2 (if i = c + 1 then c + 2 else c + 1) (by split_ifs <;> omega) (by
          intro j hj
          rw [one _ (by split_ifs <;> omega), one _ (by omega)])
        split_ifs at this <;> omega
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hlast, Finset.card_union_of_disjoint hFG, h7, hG] at this
  omega

/-- The binary word `1100010010100000`. -/
def u2 : List ℕ := [1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0]

def F2 : Finset (ℕ × ℕ × ℕ) :=
  {(0, 3, 0), (0, 4, 3), (0, 5, 4), (1, 5, 4), (2, 5, 4), (3, 5, 4), (4, 5, 4), (5, 4, 5),
   (7, 4, 7), (8, 3, 8), (8, 4, 11), (8, 5, 12), (9, 5, 12), (10, 5, 12), (11, 5, 12), (12, 5, 12),
   (13, 5, 13), (14, 4, 14)}

def F3 : Finset (ℕ × ℕ × ℕ) :=
  {(0, 1, 0), (0, 2, 1), (0, 3, 2), (1, 3, 2), (1, 4, 4), (1, 5, 5), (2, 5, 5), (3, 5, 5),
   (4, 5, 5), (5, 5, 5), (6, 4, 6), (8, 4, 8), (9, 3, 9), (9, 4, 12), (9, 5, 13), (10, 5, 13),
   (11, 5, 13), (12, 5, 13), (13, 5, 13), (14, 5, 14), (15, 4, 15)}

lemma cert2 : Certificate u2 15 F2 := by decide +kernel

lemma cert3 : Certificate (2 :: u2) 16 F3 := by decide +kernel

/-- Two letters: `1100010010100000 1^r` has `16 + r` letters and at least `17 + r` SUSs. -/
lemma binary_family {r : ℕ} (hr : 3 ≤ r) :
    16 + r + 1 ≤ (SUSs (word (pad u2) (16 + r))).card := by
  have : F2.card + r ≤ (SUSs (word (pad u2) (16 + r))).card + 1 := cert2.card_le hr
  have h : F2.card = 18 := by decide +kernel
  omega

/-- Three letters: `2 1100010010100000 1^r` has `17 + r` letters and at least `20 + r` SUSs. -/
lemma ternary_family {r : ℕ} (hr : 3 ≤ r) :
    17 + r + 3 ≤ (SUSs (word (pad (2 :: u2)) (17 + r))).card := by
  have : F3.card + r ≤ (SUSs (word (pad (2 :: u2)) (17 + r))).card + 1 := cert3.card_le hr
  have h : F3.card = 21 := by decide +kernel
  omega

/-! ## 4. More letters, and the conjecture is false for every alphabet size and all large `n` -/

section Prefix
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] in
@[simp] lemma piece_cons_succ (a : α) (w : List α) (i ℓ : ℕ) :
    piece (a :: w) (i + 1) ℓ = piece w i ℓ := by simp [piece]

omit [DecidableEq α] in
lemma isUnique_cons {a : α} {w : List α} (ha : a ∉ w) {i ℓ : ℕ} :
    IsUnique (a :: w) (i + 1) ℓ ↔ IsUnique w i ℓ := by
  unfold IsUnique
  simp only [List.length_cons]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, by omega, fun i' b c e => ?_⟩
    have := h2 (i' + 1) (by omega) (by omega) (by simpa using e)
    omega
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, by omega, fun i' b c e => ?_⟩
    rcases i' with _ | i'
    · exfalso
      apply ha
      obtain ⟨ℓ, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
      rw [piece_cons_succ] at e
      have : a ∈ piece w i (ℓ + 1) := by rw [← e]; simp [piece]
      exact List.mem_of_mem_drop (List.mem_of_mem_take this)
    · rw [piece_cons_succ, piece_cons_succ] at e
      rw [h2 i' (by omega) (by omega) e]

omit [DecidableEq α] in
/-- A piece that starts at a unique first letter is unique. -/
lemma isUnique_zero {c : α} {w : List α} (hc : c ∉ w) {ℓ : ℕ} (h0 : 0 < ℓ)
    (h1 : ℓ ≤ w.length + 1) : IsUnique (c :: w) 0 ℓ := by
  refine ⟨h0, by simpa using h1, fun i' b d e => ?_⟩
  rcases i' with _ | i'
  · rfl
  · exfalso
    apply hc
    obtain ⟨ℓ, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    rw [piece_cons_succ] at e
    have : c ∈ piece w i' (ℓ + 1) := by rw [e]; simp [piece]
    exact List.mem_of_mem_drop (List.mem_of_mem_take this)

omit [DecidableEq α] in
lemma getElem?_piece (w : List α) (i ℓ j : ℕ) :
    (piece w i ℓ)[j]? = if j < ℓ then w[i + j]? else none := by
  simp [piece, List.getElem?_take, List.getElem?_drop]

/-- Let the first letter `c` of a word occur only once, and `x` at least twice. Then a new letter
`a` and the letter `x` in front of the word give at least three more SUSs: `a`, `ax` and `xc`. -/
lemma card_SUSs_cons {a x c : α} {w : List α} (ha : a ∉ x :: c :: w) (hc : c ∉ w) (hcx : c ≠ x)
    {j₁ j₂ : ℕ} (hj : j₁ ≠ j₂) (h₁ : w[j₁]? = some x) (h₂ : w[j₂]? = some x) :
    (SUSs (c :: w)).card + 3 ≤ (SUSs (a :: x :: c :: w)).card := by
  classical
  have hlt : ∀ {j : ℕ}, w[j]? = some x → j < w.length := fun h => by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at h
    simp at h
  have l₁ := hlt h₁
  have l₂ := hlt h₂
  have hcw : ∀ j, w[j]? ≠ some c := fun j h => hc (List.mem_of_getElem? h)
  have hU : ∀ i ℓ, IsUnique (c :: w) i ℓ → IsUnique (a :: x :: c :: w) (i + 2) ℓ := by
    intro i ℓ h
    refine (isUnique_cons ha).2 ?_
    obtain ⟨h0, h1, h2⟩ := h
    simp only [List.length_cons] at h1 h2
    refine ⟨h0, by simp only [List.length_cons]; omega, fun i' b d e => ?_⟩
    simp only [List.length_cons] at b d
    rw [piece_cons_succ] at e
    rcases i' with _ | i'
    · exfalso
      by_cases hℓ : ℓ = 1
      · subst hℓ
        have e0 := congrArg (·[0]?) e
        simp only [getElem?_piece] at e0
        have key : ∀ j, w[j]? = some x → j + 1 = i := fun j hj' => by
          have := hlt hj'
          refine h2 (j + 1) (by omega) (by omega) ?_
          rw [← e]
          apply List.ext_getElem?
          intro t
          rw [getElem?_piece, getElem?_piece]
          rcases t with _ | t
          · simpa using hj'
          · simp
        have := key _ h₁
        have := key _ h₂
        omega
      · have e1 := congrArg (·[1]?) e
        simp only [getElem?_piece, if_pos (show 1 < ℓ by omega)] at e1
        exact hcw i (by simpa using e1.symm)
    · rw [piece_cons_succ] at e
      rw [h2 i' (by omega) (by omega) e]
  have hU' : ∀ i ℓ, IsUnique (a :: x :: c :: w) (i + 2) ℓ → IsUnique (c :: w) i ℓ := by
    rintro i ℓ h
    obtain ⟨h0, h1, h2⟩ := (isUnique_cons ha).1 h
    simp only [List.length_cons] at h1 h2
    refine ⟨h0, by simp only [List.length_cons]; omega, fun i' b d e => ?_⟩
    simp only [List.length_cons] at b d
    have := h2 (i' + 1) (by omega) (by omega) (by simpa using e)
    omega
  have hx : ¬ IsUnique (a :: x :: c :: w) 1 1 := by
    intro h
    have := h.2.2 (j₁ + 3) (by simp only [List.length_cons]; omega)
      (by simp only [List.length_cons]; omega) (by
        apply List.ext_getElem?
        intro t
        rw [getElem?_piece, getElem?_piece]
        rcases t with _ | t
        · simpa using h₁
        · simp)
    omega
  have hxc : IsUnique (a :: x :: c :: w) 1 2 := by
    refine ⟨by omega, by simp, fun i' _ _ e => ?_⟩
    have e1 := congrArg (·[1]?) e
    simp only [getElem?_piece, if_pos (show 1 < 2 by omega)] at e1
    rcases i' with _ | _ | i'
    · simp at e1; exact absurd e1.symm hcx
    · rfl
    · exact absurd (by simpa using e1) (hcw i')
  have hinj : Function.Injective fun I : ℕ × ℕ => (I.1 + 2, I.2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h; simpa using h
  have h0 : Disjoint ({(0, 1), (0, 2), (1, 2)} : Finset (ℕ × ℕ))
      ((SUSs (c :: w)).image fun I => (I.1 + 2, I.2)) := by
    rw [Finset.disjoint_right]
    intro I hI
    obtain ⟨J, _, rfl⟩ := Finset.mem_image.1 hI
    simp
  have h3 : ({(0, 1), (0, 2), (1, 2)} : Finset (ℕ × ℕ)).card = 3 := by decide
  rw [← Finset.card_image_of_injective _ hinj, ← h3, add_comm, ← Finset.card_union_of_disjoint h0]
  apply Finset.card_le_card
  have two : ∀ ℓ' < 2, ∀ i' < 1 + 1, 1 < i' + ℓ' → ¬ IsUnique (a :: x :: c :: w) i' ℓ' := by
    intro ℓ' b1 i' b2 b3
    obtain ⟨rfl, rfl⟩ : ℓ' = 1 ∧ i' = 1 := by omega
    exact hx
  intro I hI
  rcases Finset.mem_union.1 hI with hI | hI
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl | rfl
    · refine mem_SUSs.2 ⟨0, isUnique_zero ha (by omega) (by simp), le_refl _, by omega, ?_⟩
      intro ℓ' h1 i' _ _ h2
      have := h2.1
      omega
    · exact mem_SUSs.2 ⟨1, isUnique_zero ha (by omega) (by simp), by omega, by omega, two⟩
    · exact mem_SUSs.2 ⟨1, hxc, by omega, by omega, two⟩
  · obtain ⟨⟨i, ℓ⟩, hJ, rfl⟩ := Finset.mem_image.1 hI
    obtain ⟨p, h1, h2, h3, h4⟩ := mem_SUSs.1 hJ
    refine mem_SUSs.2 ⟨p + 2, hU _ _ h1, by omega, by omega, ?_⟩
    intro ℓ' b1 i' b2 b3 b4
    have hi : i' < 2 ∨ ∃ k, i' = k + 2 := by
      by_cases h : i' < 2
      · exact Or.inl h
      · exact Or.inr ⟨i' - 2, by omega⟩
    rcases hi with hi | ⟨k, rfl⟩
    · have := h1.2.1
      simp only [List.length_cons] at this
      exact h4 (p + 1) (by omega) 0 (by omega) (by omega) (isUnique_zero hc (by omega) (by omega))
    · exact h4 ℓ' b1 k (by omega) (by omega) (hU' _ _ b4)

/-- The number of SUSs does not depend on the names of the letters. -/
lemma SUSs_map {f : α → β} (hf : Function.Injective f) (w : List α) :
    SUSs (w.map f) = SUSs w := by
  have h1 : ∀ i ℓ, piece (w.map f) i ℓ = (piece w i ℓ).map f := by
    intro i ℓ; simp [piece, List.map_take, List.map_drop]
  have h2 : ∀ i ℓ, IsUnique (w.map f) i ℓ ↔ IsUnique w i ℓ := by
    intro i ℓ
    simp only [IsUnique, h1, List.length_map, (List.map_injective_iff.2 hf).eq_iff]
  ext ⟨i, ℓ⟩
  simp only [mem_SUSs, IsSUS, h2]

/-- A word whose letters are the numbers `0, …, σ - 1` is a word over `Fin σ`. -/
lemma exists_fin_word {σ : ℕ} {w : List ℕ} (h : ∀ x, x ∈ w ↔ x < σ) :
    ∃ v : List (Fin σ), v.length = w.length ∧ (∀ a, a ∈ v) ∧ SUSs v = SUSs w := by
  let v : List (Fin σ) := w.pmap Fin.mk fun x hx => (h x).1 hx
  have hv : v.map Fin.val = w := by
    simp [v, List.map_pmap]
  refine ⟨v, by rw [← hv, List.length_map], fun a => ?_, ?_⟩
  · have : (a : ℕ) ∈ v.map Fin.val := by rw [hv]; exact (h a).2 a.2
    obtain ⟨b, hb, e⟩ := List.mem_map.1 this
    rwa [← Fin.ext e]
  · conv_rhs => rw [← hv]
    rw [SUSs_map Fin.val_injective]

end Prefix

lemma mem_word_pad {v : List ℕ} {r x : ℕ} (hr : 0 < r) :
    x ∈ word (pad v) (v.length + r) ↔ x ∈ v ∨ x = 1 := by
  simp only [word, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    by_cases h : j < v.length
    · left; simp [pad, h]
    · right; exact pad_of_ge (by omega)
  · rintro (h | rfl)
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 h
      exact ⟨j, by omega, by simp [pad, hj]⟩
    · exact ⟨v.length, by omega, pad_of_ge le_rfl⟩

lemma word_succ {α : Type*} (T : ℕ → α) (n : ℕ) :
    word T (n + 1) = T 0 :: word (fun j => T (j + 1)) n := by
  simp [word, List.range_succ_eq_map, Function.comp_def]

/-- Words with exactly `σ ≥ 3` letters: `a 1 b 1 … 1 2 1100010010100000 1^r`. -/
lemma many_letters {σ : ℕ} (hσ : 3 ≤ σ) {r : ℕ} (hr : 3 ≤ r) :
    ∃ (c : ℕ) (w : List ℕ), c ∉ w ∧ c ≠ 1 ∧ (∃ j₁ j₂ : ℕ, j₁ ≠ j₂ ∧ w[j₁]? = some 1 ∧ w[j₂]? = some 1) ∧
      (∀ x, x ∈ c :: w ↔ x < σ) ∧ (c :: w).length = 11 + 2 * σ + r ∧
      11 + 2 * σ + r + σ ≤ (SUSs (c :: w)).card := by
  induction σ, hσ using Nat.le_induction with
  | base =>
    have e : word (pad (2 :: u2)) (17 + r) = 2 :: word (pad u2) (16 + r) := by
      rw [show 17 + r = 16 + r + 1 by omega, word_succ]
      rfl
    have hm : ∀ x, x ∈ word (pad u2) (16 + r) ↔ x ∈ u2 ∨ x = 1 := fun x =>
      mem_word_pad (v := u2) (by omega)
    refine ⟨2, word (pad u2) (16 + r), ?_, by decide, ⟨0, 1, by decide, ?_, ?_⟩, fun x => ?_, ?_, ?_⟩
    · rw [hm]; decide
    · simp [word, pad, u2]
    · simp [word, List.getElem?_range (show 1 < 16 + r by omega), pad, u2]
    · rw [List.mem_cons, hm]
      simp only [u2, List.mem_cons, List.not_mem_nil, or_false]
      omega
    · simp only [List.length_cons, length_word]; omega
    · rw [← e]
      have := ternary_family hr
      omega
  | succ σ hσ ih =>
    obtain ⟨c, w, h1, hc, ⟨j₁, j₂, hj, e₁, e₂⟩, h2, h3, h4⟩ := ih
    have ha : σ ∉ 1 :: c :: w := by rw [List.mem_cons, h2]; omega
    refine ⟨σ, 1 :: c :: w, ha, by omega, ⟨j₁ + 2, j₂ + 2, by omega, by simpa, by simpa⟩,
      fun x => ?_, ?_, ?_⟩
    · rw [List.mem_cons, List.mem_cons, h2]; omega
    · rw [List.length_cons, List.length_cons, h3]; omega
    · have := card_SUSs_cons ha h1 hc hj e₁ e₂
      omega

/-- For two letters the conjecture fails for all `n ≥ 12`. -/
theorem conjecture_false_binary {n : ℕ} (hn : 12 ≤ n) :
    ∃ w : List (Fin 2), w.length = n ∧ (∀ a, a ∈ w) ∧ n < (SUSs w).card := by
  by_cases h : 19 ≤ n
  · obtain ⟨r, rfl⟩ : ∃ r, n = 16 + r := ⟨n - 16, by omega⟩
    obtain ⟨v, h1, h2, h3⟩ := exists_fin_word (σ := 2) (w := word (pad u2) (16 + r)) (fun x => by
      rw [show 16 + r = u2.length + r from rfl, mem_word_pad (by omega)]
      simp only [u2, List.mem_cons, List.not_mem_nil, or_false]
      omega)
    refine ⟨v, by rw [h1, length_word], h2, ?_⟩
    have := binary_family (r := r) (by omega)
    rw [h3]; omega
  · have : n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0], by decide +kernel⟩
    · exact ⟨[0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1], by decide +kernel⟩
    · exact ⟨[1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1], by decide +kernel⟩
    · exact ⟨[0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1], by decide +kernel⟩
    · exact ⟨[1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1], by decide +kernel⟩
    · exact ⟨[0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1], by decide +kernel⟩
    · exact ⟨[1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1], by decide +kernel⟩

/-- **The conjecture is false for every alphabet size `σ ≥ 2` and all `n ≥ 2σ + 14`**: there is a word
of length `n` with exactly `σ` different letters and more than `n + σ - 2` SUSs. -/
theorem conjecture_false {σ n : ℕ} (hσ : 2 ≤ σ) (hn : 2 * σ + 14 ≤ n) :
    ∃ w : List (Fin σ), w.length = n ∧ (∀ a, a ∈ w) ∧ n + σ - 2 < (SUSs w).card := by
  rcases hσ.eq_or_lt with rfl | hσ
  · exact conjecture_false_binary (by omega)
  · obtain ⟨c, w, _, _, _, h2, h3, h4⟩ := many_letters (σ := σ) hσ (r := n - 11 - 2 * σ) (by omega)
    obtain ⟨v, a1, a2, a3⟩ := exists_fin_word h2
    exact ⟨v, by omega, a2, by rw [a3]; omega⟩

/-! ## 5. Linear excess for three or more letters: the code and the word -/

/-- First and last letter of a group of five. -/
def cx (a b : Bool) : ℕ := a.toNat + b.toNat

/-- Second letter of a group. -/
def cy (a₂ a₃ b₁ : Bool) : ℕ :=
  [1, 1, 2, 2, 0, 0, 1, 0].getD (4 * a₂.toNat + 2 * a₃.toNat + b₁.toNat) 0

/-- Third letter of a group. -/
def cz (a₂ a₃ b₁ b₂ : Bool) : ℕ :=
  [2, 1, 0, 1, 2, 1, 2, 1, 1, 0, 1, 2, 0, 2, 0, 2].getD
    (8 * a₂.toNat + 4 * a₃.toNat + 2 * b₁.toNat + b₂.toNat) 0

/-- Fourth letter of a group. It is never `2`. -/
def cw (a₃ b₁ b₂ : Bool) : ℕ :=
  [0, 0, 1, 1, 0, 1, 1, 0].getD (4 * a₃.toNat + 2 * b₁.toNat + b₂.toNat) 0

lemma cx_left : ∀ a a' b, cx a b = cx a' b → a = a' := by decide
lemma cx_right : ∀ a b b', cx a b = cx a b' → b = b' := by decide
lemma cz_left : ∀ a a' c d e, cz a c d e = cz a' c d e → a = a' := by decide
lemma cz_right : ∀ a c d e e', cz a c d e = cz a c d e' → e = e' := by decide
lemma cx_lt : ∀ a b, cx a b < 3 := by decide
lemma cy_lt : ∀ a b c, cy a b c < 3 := by decide
lemma cz_lt : ∀ a b c d, cz a b c d < 3 := by decide
lemma cw_lt : ∀ a b c, cw a b c < 2 := by decide

/-- The five letters of a group determine its six bits. -/
lemma code_inj : ∀ a₁ a₂ a₃ b₁ b₂ b₃ a₁' a₂' a₃' b₁' b₂' b₃' : Bool,
    cx a₁ b₁ = cx a₁' b₁' → cy a₂ a₃ b₁ = cy a₂' a₃' b₁' →
    cz a₂ a₃ b₁ b₂ = cz a₂' a₃' b₁' b₂' → cw a₃ b₁ b₂ = cw a₃' b₁' b₂' →
    cx a₃ b₃ = cx a₃' b₃' → a₁ = a₁' ∧ a₂ = a₂' ∧ a₃ = a₃' := by decide +kernel

/-- Letter number `q < 5m + 3` of the tag of the number `K` (which has `6m + 1` bits). -/
def tag (m K q : ℕ) : ℕ :=
  let g := q / 5
  let a₁ := K.testBit (6 * m - 3 * g)
  let a₂ := K.testBit (6 * m - 3 * g - 1)
  let a₃ := K.testBit (6 * m - 3 * g - 2)
  let b₁ := K.testBit (3 * m + 1 - 3 * g)
  let b₂ := K.testBit (3 * m - 3 * g)
  let b₃ := K.testBit (3 * m - 1 - 3 * g)
  if q % 5 = 0 then cx a₁ b₁ else if q % 5 = 1 then cy a₂ a₃ b₁
  else if q % 5 = 2 then cz a₂ a₃ b₁ b₂ else if q % 5 = 3 then cw a₃ b₁ b₂ else cx a₃ b₃

/-- The letters between the tags of `K` and `K + 1`, for `5m + 3 ≤ q < 15m`: the last `3m - 1` bits
of `K` and the first `3m - 1` bits of `K + 1`, with letters `0` at the places `q ≡ 1, 3 (mod 5)`. -/
def mid (m K q : ℕ) : ℕ :=
  let i := 3 * (q / 5) + q % 5 / 2
  if q % 5 = 1 ∨ q % 5 = 3 then 0
  else if i ≤ 6 * m then (K.testBit (6 * m - i)).toNat
  else ((K + 1).testBit (12 * m + 1 - i)).toNat

/-- Block number `K`: `0222220`, the tag of `K`, `0222221`, and the letters `mid`. -/
def blk (m K o : ℕ) : ℕ :=
  if o < 7 then (if o = 0 ∨ o = 6 then 0 else 2)
  else if o < 5 * m + 10 then tag m K (o - 7)
  else if o < 5 * m + 17 then (if o = 5 * m + 10 then 0 else if o = 5 * m + 16 then 1 else 2)
  else mid m K (o - 14)

/-- The word: the letters `3, 4, …, z + 2`, the blocks `0, 1, …, N - 1` with `N = 2 ^ (6m + 1)`, the
first `5m + 10` letters of block `N`, and then letters `2`. -/
def W (z m j : ℕ) : ℕ :=
  if j < z then 3 + j
  else if j - z < (15 * m + 14) * 2 ^ (6 * m + 1) + (5 * m + 10) then
    blk m ((j - z) / (15 * m + 14)) ((j - z) % (15 * m + 14))
  else 2

lemma tag_lt (m K q : ℕ) : tag m K q < 3 := by
  unfold tag
  dsimp only
  split_ifs
  · apply cx_lt
  · apply cy_lt
  · apply cz_lt
  · exact (cw_lt _ _ _).trans (by omega)
  · apply cx_lt

lemma mid_lt (m K q : ℕ) : mid m K q < 2 := by
  unfold mid
  dsimp only
  split_ifs
  · omega
  · apply Bool.toNat_lt
  · apply Bool.toNat_lt

lemma blk_lt (m K o : ℕ) : blk m K o < 3 := by
  have := tag_lt m K (o - 7)
  have := mid_lt m K (o - 14)
  unfold blk
  split_ifs <;> omega

/-- The low bits determine a tag from the right. -/
lemma tag_congr_low {m K K' q : ℕ} (hm : 1 ≤ m) (hq : q < 5 * m + 3)
    (h : ∀ j, j + (3 * (q / 5) + (q % 5 + 1) / 2) ≤ 6 * m → K.testBit j = K'.testBit j) :
    tag m K q = tag m K' q := by
  unfold tag
  dsimp only
  split_ifs with h0 h1 h2 h3
  · rw [h (6 * m - 3 * (q / 5)) (by omega), h (3 * m + 1 - 3 * (q / 5)) (by omega)]
  · rw [h (6 * m - 3 * (q / 5) - 1) (by omega), h (6 * m - 3 * (q / 5) - 2) (by omega),
      h (3 * m + 1 - 3 * (q / 5)) (by omega)]
  · rw [h (6 * m - 3 * (q / 5) - 1) (by omega), h (6 * m - 3 * (q / 5) - 2) (by omega),
      h (3 * m + 1 - 3 * (q / 5)) (by omega), h (3 * m - 3 * (q / 5)) (by omega)]
  · rw [h (6 * m - 3 * (q / 5) - 2) (by omega),
      h (3 * m + 1 - 3 * (q / 5)) (by omega), h (3 * m - 3 * (q / 5)) (by omega)]
  · rw [h (6 * m - 3 * (q / 5) - 2) (by omega), h (3 * m - 1 - 3 * (q / 5)) (by omega)]

/-- The high bits determine a tag from the left. -/
lemma tag_congr_high {m K K' q : ℕ} (hm : 1 ≤ m) (hq : q < 5 * m + 3)
    (h : ∀ j, 3 * m + 1 ≤ j + (3 * (q / 5) + q % 5 / 2) → j ≤ 6 * m →
      K.testBit j = K'.testBit j) :
    tag m K q = tag m K' q := by
  unfold tag
  dsimp only
  split_ifs with h0 h1 h2 h3
  · rw [h (6 * m - 3 * (q / 5)) (by omega) (by omega), h (3 * m + 1 - 3 * (q / 5)) (by omega) (by omega)]
  · rw [h (6 * m - 3 * (q / 5) - 1) (by omega) (by omega),
      h (6 * m - 3 * (q / 5) - 2) (by omega) (by omega),
      h (3 * m + 1 - 3 * (q / 5)) (by omega) (by omega)]
  · rw [h (6 * m - 3 * (q / 5) - 1) (by omega) (by omega),
      h (6 * m - 3 * (q / 5) - 2) (by omega) (by omega),
      h (3 * m + 1 - 3 * (q / 5)) (by omega) (by omega), h (3 * m - 3 * (q / 5)) (by omega) (by omega)]
  · rw [h (6 * m - 3 * (q / 5) - 2) (by omega) (by omega),
      h (3 * m + 1 - 3 * (q / 5)) (by omega) (by omega), h (3 * m - 3 * (q / 5)) (by omega) (by omega)]
  · rw [h (6 * m - 3 * (q / 5) - 2) (by omega) (by omega),
      h (3 * m - 1 - 3 * (q / 5)) (by omega) (by omega)]

/-- The essential letters of a tag, read from the right, show one new bit each. -/
lemma tag_decode_low {m K K' x : ℕ} (hm : 1 ≤ m) (h0 : ∀ j, j + 1 < 3 * m → K.testBit j = K'.testBit j)
    (h : ∀ i, x ≤ i → i ≤ 3 * m + 1 →
      tag m K (5 * (i / 3) + 2 * (i % 3)) = tag m K' (5 * (i / 3) + 2 * (i % 3))) :
    ∀ j, j + x ≤ 6 * m → K.testBit j = K'.testBit j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    by_cases hs : j + 1 < 3 * m
    · exact h0 j hs
    have e := h (6 * m - j) (by omega) (by omega)
    have ih' : ∀ k < j, K.testBit k = K'.testBit k := fun k hk => ih k hk (by omega)
    generalize hi : 6 * m - j = i at e
    have hg : (5 * (i / 3) + 2 * (i % 3)) / 5 = i / 3 := by omega
    have hr : (5 * (i / 3) + 2 * (i % 3)) % 5 = 2 * (i % 3) := by omega
    unfold tag at e
    simp only [hg, hr] at e
    have h3 : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    rcases h3 with h3 | h3 | h3
    · simp only [h3, if_true, Nat.mul_zero] at e
      rw [ih' (3 * m + 1 - 3 * (i / 3)) (by omega), show 6 * m - 3 * (i / 3) = j by omega] at e
      exact cx_left _ _ _ e
    · simp only [h3] at e
      norm_num at e
      rw [ih' (3 * m + 1 - 3 * (i / 3)) (by omega), ih' (3 * m - 3 * (i / 3)) (by omega),
        ih' (6 * m - 3 * (i / 3) - 2) (by omega), show 6 * m - 3 * (i / 3) - 1 = j by omega] at e
      exact cz_left _ _ _ _ _ e
    · simp only [h3] at e
      norm_num at e
      rw [ih' (3 * m - 1 - 3 * (i / 3)) (by omega), show 6 * m - 3 * (i / 3) - 2 = j by omega] at e
      exact cx_left _ _ _ e

/-- The essential letters of a tag, read from the left, show one new bit each. -/
lemma tag_decode_high {m K K' y : ℕ} (hm : 1 ≤ m) (hy : y ≤ 3 * m + 2)
    (h0 : ∀ j, 3 * m + 2 ≤ j → j ≤ 6 * m → K.testBit j = K'.testBit j)
    (h : ∀ i, i < y →
      tag m K (5 * (i / 3) + 2 * (i % 3)) = tag m K' (5 * (i / 3) + 2 * (i % 3))) :
    ∀ i, i < y → K.testBit (3 * m + 1 - i) = K'.testBit (3 * m + 1 - i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have e := h i hi
    have ih' : ∀ k, 3 * m + 1 < k + i → k ≤ 6 * m → K.testBit k = K'.testBit k := fun k hk hk' => by
      by_cases hs : 3 * m + 2 ≤ k
      · exact h0 k hs hk'
      · have := ih (3 * m + 1 - k) (by omega) (by omega)
        rwa [show 3 * m + 1 - (3 * m + 1 - k) = k by omega] at this
    have hg : (5 * (i / 3) + 2 * (i % 3)) / 5 = i / 3 := by omega
    have hr : (5 * (i / 3) + 2 * (i % 3)) % 5 = 2 * (i % 3) := by omega
    unfold tag at e
    simp only [hg, hr] at e
    have h3 : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    rcases h3 with h3 | h3 | h3
    · simp only [h3, if_true, Nat.mul_zero] at e
      rw [ih' (6 * m - 3 * (i / 3)) (by omega) (by omega),
        show 3 * m + 1 - 3 * (i / 3) = 3 * m + 1 - i by omega] at e
      exact cx_right _ _ _ e
    · simp only [h3] at e
      norm_num at e
      rw [ih' (3 * m + 1 - 3 * (i / 3)) (by omega) (by omega),
        ih' (6 * m - 3 * (i / 3) - 1) (by omega) (by omega),
        ih' (6 * m - 3 * (i / 3) - 2) (by omega) (by omega),
        show 3 * m - 3 * (i / 3) = 3 * m + 1 - i by omega] at e
      exact cz_right _ _ _ _ _ e
    · simp only [h3] at e
      norm_num at e
      rw [ih' (6 * m - 3 * (i / 3) - 2) (by omega) (by omega),
        show 3 * m - 1 - 3 * (i / 3) = 3 * m + 1 - i by omega] at e
      exact cx_right _ _ _ e

/-- A complete tag shows all bits. -/
lemma tag_decode {m K K' : ℕ} (hm : 1 ≤ m) (h : ∀ q < 5 * m + 3, tag m K q = tag m K' q) :
    ∀ j ≤ 6 * m, K.testBit j = K'.testBit j := by
  have h1 : ∀ j, 3 * m < j → j ≤ 6 * m → K.testBit j = K'.testBit j := by
    intro j hj hj'
    obtain ⟨g, t, hg, ht, e⟩ : ∃ g t, g < m ∧ t < 3 ∧ 6 * m - j = 3 * g + t :=
      ⟨(6 * m - j) / 3, (6 * m - j) % 3, by omega, by omega, by omega⟩
    have key : ∀ s < 5, (5 * g + s) / 5 = g ∧ (5 * g + s) % 5 = s := by omega
    have e0 := h (5 * g + 0) (by omega)
    have e1 := h (5 * g + 1) (by omega)
    have e2 := h (5 * g + 2) (by omega)
    have e3 := h (5 * g + 3) (by omega)
    have e4 := h (5 * g + 4) (by omega)
    unfold tag at e0 e1 e2 e3 e4
    simp only [(key 0 (by omega)).1, (key 0 (by omega)).2] at e0
    simp only [(key 1 (by omega)).1, (key 1 (by omega)).2] at e1
    simp only [(key 2 (by omega)).1, (key 2 (by omega)).2] at e2
    simp only [(key 3 (by omega)).1, (key 3 (by omega)).2] at e3
    simp only [(key 4 (by omega)).1, (key 4 (by omega)).2] at e4
    norm_num at e0 e1 e2 e3 e4
    obtain ⟨c1, c2, c3⟩ := code_inj _ _ _ _ _ _ _ _ _ _ _ _ e0 e1 e2 e3 e4
    obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    · rwa [show j = 6 * m - 3 * g by omega]
    · rwa [show j = 6 * m - 3 * g - 1 by omega]
    · rwa [show j = 6 * m - 3 * g - 2 by omega]
  intro j hj
  by_cases hs : 3 * m < j
  · exact h1 j hs hj
  · have := tag_decode_high (y := 3 * m + 2) hm le_rfl (fun j a b => h1 j (by omega) b)
      (fun i hi => h _ (by omega)) (3 * m + 1 - j) (by omega)
    rwa [show 3 * m + 1 - (3 * m + 1 - j) = j by omega] at this

/-! ### Counting in binary -/

/-- Change bit `a` of `K + 1`: the numbers have the same last `a` bits, their successors the same
bits above `a`. -/
lemma exists_flip {κ K a : ℕ} (ha : a < κ) (hK : K + 1 < 2 ^ κ) :
    ∃ K' < 2 ^ κ, K' ≠ K ∧ (∀ j < a, K'.testBit j = K.testBit j) ∧
      ∀ j, a < j → j < κ → (K' + 1).testBit j = (K + 1).testBit j := by
  have hM : (K + 1) ^^^ 2 ^ a < 2 ^ κ := Nat.xor_lt_two_pow hK (Nat.pow_lt_pow_right (by omega) ha)
  have hne : (K + 1) ^^^ 2 ^ a ≠ K + 1 := by
    intro h
    have := congrArg (·.testBit a) h
    simp [Nat.testBit_xor] at this
  have hbit : ∀ j, j ≠ a → ((K + 1) ^^^ 2 ^ a).testBit j = (K + 1).testBit j := by
    intro j hj
    rw [Nat.testBit_xor, Nat.testBit_two_pow_of_ne (Ne.symm hj)]; simp
  have hmod : ((K + 1) ^^^ 2 ^ a) % 2 ^ a = (K + 1) % 2 ^ a := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases h : j < a
    · rw [hbit j (by omega)]
    · simp [h]
  have low : ∀ K', (K' + 1) % 2 ^ a = (K + 1) % 2 ^ a → ∀ j < a, K'.testBit j = K.testBit j := by
    intro K' h j hj
    have h' : K' % 2 ^ a = K % 2 ^ a := Nat.ModEq.add_right_cancel' 1 h
    have := congrArg (·.testBit j) h'
    simpa [Nat.testBit_mod_two_pow, hj] using this
  rcases Nat.eq_zero_or_pos ((K + 1) ^^^ 2 ^ a) with h | h
  · have hp : 0 < 2 ^ κ := by positivity
    have e : 2 ^ κ - 1 + 1 = 2 ^ κ := by omega
    refine ⟨2 ^ κ - 1, by omega, by omega, low _ ?_, fun j hj hj' => ?_⟩
    · rw [← hmod, h, e, Nat.zero_mod]
      exact Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 ha.le)
    · rw [← hbit j (by omega), h, e, Nat.testBit_two_pow_of_ne (by omega)]; simp
  · have e : ((K + 1) ^^^ 2 ^ a) - 1 + 1 = ((K + 1) ^^^ 2 ^ a) := by omega
    refine ⟨((K + 1) ^^^ 2 ^ a) - 1, by omega, by omega, low _ (by rw [e, hmod]), fun j hj _ => ?_⟩
    rw [e, hbit j (by omega)]

/-- The last `a` bits of `K` and the bits from `a` on of `K + 1` determine `K`. -/
lemma eq_of_bits {κ K K' a : ℕ} (hK : K < 2 ^ κ) (hK' : K' < 2 ^ κ)
    (h1 : ∀ j < a, K'.testBit j = K.testBit j)
    (h2 : ∀ j, a ≤ j → j < κ → (K' + 1).testBit j = (K + 1).testBit j) : K' = K := by
  have h3 : K' % 2 ^ a = K % 2 ^ a := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases h : j < a
    · rw [h1 j h]
    · simp [h]
  have h4 : (K' + 1) % 2 ^ a = (K + 1) % 2 ^ a := Nat.ModEq.add_right 1 h3
  have h5 : (K' + 1) % 2 ^ κ = (K + 1) % 2 ^ κ := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases h : j < κ
    · by_cases h' : j < a
      · have := congrArg (·.testBit j) h4
        simp only [Nat.testBit_mod_two_pow, h', decide_true, Bool.true_and] at this
        rw [this]
      · rw [h2 j (by omega) h]
    · simp [h]
  have h6 : K' % 2 ^ κ = K % 2 ^ κ := Nat.ModEq.add_right_cancel' 1 h5
  rwa [Nat.mod_eq_of_lt hK, Nat.mod_eq_of_lt hK'] at h6

/-! ### Two neighbouring blocks -/

/-- The letters from the start of block `K` to the end of the tag of `K + 1`. -/
def fr (m K s : ℕ) : ℕ :=
  if s < 15 * m + 14 then blk m K s else blk m (K + 1) (s - (15 * m + 14))

lemma fr_lt (m K s : ℕ) : fr m K s < 3 := by
  unfold fr; split_ifs <;> exact blk_lt _ _ _

lemma fr_tag {m K q : ℕ} (hq : q < 5 * m + 3) : fr m K (7 + q) = tag m K q := by
  unfold fr blk
  rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)]
  congr 1; omega

lemma fr_tag' {m K q : ℕ} (hq : q < 5 * m + 3) :
    fr m K (15 * m + 21 + q) = tag m (K + 1) q := by
  unfold fr blk
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  congr 1; omega

lemma fr_low {m K i : ℕ} (h1 : 3 * m + 2 ≤ i) (h2 : i ≤ 6 * m) :
    fr m K (14 + 5 * (i / 3) + 2 * (i % 3)) = (K.testBit (6 * m - i)).toNat := by
  unfold fr blk mid
  rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have : 3 * ((14 + 5 * (i / 3) + 2 * (i % 3) - 14) / 5) +
    (14 + 5 * (i / 3) + 2 * (i % 3) - 14) % 5 / 2 = i := by omega
  dsimp only
  rw [this, if_neg (by omega), if_pos h2]

lemma fr_high {m K i : ℕ} (h1 : 6 * m + 1 ≤ i) (h2 : i < 9 * m) :
    fr m K (14 + 5 * (i / 3) + 2 * (i % 3)) = ((K + 1).testBit (12 * m + 1 - i)).toNat := by
  unfold fr blk mid
  rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have : 3 * ((14 + 5 * (i / 3) + 2 * (i % 3) - 14) / 5) +
    (14 + 5 * (i / 3) + 2 * (i % 3) - 14) % 5 / 2 = i := by omega
  dsimp only
  rw [this, if_neg (by omega), if_neg (by omega)]

/-- A piece with less than `10m + 8` letters around the middle occurs also at another number. -/
lemma fr_repeat {m K s₀ ℓ : ℕ} (hm : 1 ≤ m) (hK : K + 1 < 2 ^ (6 * m + 1)) (h1 : s₀ ≤ 10 * m + 16)
    (h2 : 10 * m + 16 < s₀ + ℓ) (hℓ : ℓ < 10 * m + 8) :
    ∃ K' < 2 ^ (6 * m + 1), K' ≠ K ∧ ∀ s, s₀ ≤ s → s < s₀ + ℓ → fr m K' s = fr m K s := by
  obtain ⟨a, ha, c1, c2, c3, c4⟩ : ∃ a < 6 * m + 1,
      (∀ s, s₀ ≤ s → 7 ≤ s → s < 5 * m + 10 →
        6 * m < a + (3 * ((s - 7) / 5) + ((s - 7) % 5 + 1) / 2)) ∧
      (∀ s, s₀ ≤ s → 5 * m + 17 ≤ s → (s - 14) % 5 ≠ 1 → (s - 14) % 5 ≠ 3 →
        6 * m < a + (3 * ((s - 14) / 5) + (s - 14) % 5 / 2)) ∧
      (∀ s, s < s₀ + ℓ → s < 15 * m + 14 → 5 * m + 17 ≤ s → (s - 14) % 5 ≠ 1 → (s - 14) % 5 ≠ 3 →
        a + (3 * ((s - 14) / 5) + (s - 14) % 5 / 2) < 12 * m + 1) ∧
      (∀ s, s < s₀ + ℓ → 15 * m + 21 ≤ s →
        a + (3 * ((s - (15 * m + 21)) / 5) + (s - (15 * m + 21)) % 5 / 2) < 3 * m + 1) := by
    by_cases p1 : s₀ < 5 * m + 10
    · refine ⟨6 * m + 1 - (3 * ((s₀ - 7) / 5) + ((s₀ - 7) % 5 + 1) / 2), ?_, ?_, ?_, ?_, ?_⟩ <;>
        intros <;> omega
    by_cases p2 : s₀ < 5 * m + 17
    · refine ⟨3 * m - 1, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega
    · refine ⟨6 * m + 1 - (3 * ((s₀ - 14) / 5) + ((s₀ - 14) % 5 + 1) / 2), ?_, ?_, ?_, ?_, ?_⟩ <;>
        intros <;> omega
  obtain ⟨K', hK', hne, low, high⟩ := exists_flip ha hK
  refine ⟨K', hK', hne, fun s hs hs' => ?_⟩
  unfold fr
  by_cases q0 : s < 15 * m + 14
  · rw [if_pos q0, if_pos q0]
    unfold blk
    by_cases q1 : s < 7
    · rw [if_pos q1, if_pos q1]
    rw [if_neg q1, if_neg q1]
    by_cases q2 : s < 5 * m + 10
    · rw [if_pos q2, if_pos q2]
      refine tag_congr_low hm (by omega) fun j hj => low j ?_
      have := c1 s hs (by omega) q2
      omega
    rw [if_neg q2, if_neg q2]
    by_cases q3 : s < 5 * m + 17
    · rw [if_pos q3, if_pos q3]
    rw [if_neg q3, if_neg q3]
    unfold mid
    dsimp only
    by_cases q4 : (s - 14) % 5 = 1 ∨ (s - 14) % 5 = 3
    · rw [if_pos q4, if_pos q4]
    rw [if_neg q4, if_neg q4]
    have := c2 s hs (by omega) (by omega) (by omega)
    have := c3 s hs' q0 (by omega) (by omega) (by omega)
    split_ifs with q5
    · rw [low _ (by omega)]
    · rw [high _ (by omega) (by omega)]
  · rw [if_neg q0, if_neg q0]
    unfold blk
    by_cases q1 : s - (15 * m + 14) < 7
    · rw [if_pos q1, if_pos q1]
    rw [if_neg q1, if_neg q1, if_pos (by omega), if_pos (by omega)]
    have := c4 s hs' (by omega)
    rw [show s - (15 * m + 14) - 7 = s - (15 * m + 21) by omega]
    exact tag_congr_high hm (by omega) fun j hj hj' => high j (by omega) (by omega)

/-- Start of window number `i`. -/
def st (m i : ℕ) : ℕ := (if i ≤ 3 * m + 1 then 7 else 14) + 5 * (i / 3) + 2 * (i % 3)

lemma toNat_inj {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
  revert a b; decide

/-- The windows of `10m + 8` letters show the number `K`. -/
lemma window_decode {m K K' i : ℕ} (hm : 1 ≤ m) (h1 : 1 ≤ i) (h2 : i ≤ 6 * m) (h3 : i ≠ 3 * m)
    (h4 : i ≠ 3 * m + 1) (hK : K < 2 ^ (6 * m + 1)) (hK' : K' < 2 ^ (6 * m + 1))
    (h : ∀ s, st m i ≤ s → s < st m i + (10 * m + 8) → fr m K' s = fr m K s) : K' = K := by
  have low : ∀ i', i ≤ i' → 3 * m + 2 ≤ i' → i' ≤ 6 * m →
      K'.testBit (6 * m - i') = K.testBit (6 * m - i') := by
    intro i' a b c
    have := h (14 + 5 * (i' / 3) + 2 * (i' % 3)) (by unfold st; split_ifs <;> omega)
      (by unfold st; split_ifs <;> omega)
    rw [fr_low b c, fr_low b c] at this
    exact toNat_inj this
  have high : ∀ i', i' ≤ i + 6 * m → 6 * m + 1 ≤ i' → i' < 9 * m →
      (K' + 1).testBit (12 * m + 1 - i') = (K + 1).testBit (12 * m + 1 - i') := by
    intro i' a b c
    have := h (14 + 5 * (i' / 3) + 2 * (i' % 3)) (by unfold st; split_ifs <;> omega)
      (by unfold st; split_ifs <;> omega)
    rw [fr_high b c, fr_high b c] at this
    exact toNat_inj this
  apply eq_of_bits (a := 6 * m + 1 - i) hK hK'
  · intro j hj
    by_cases hi : i ≤ 3 * m + 1
    · refine tag_decode_low (x := i) hm (fun j hj => ?_) (fun i' a b => ?_) j (by omega)
      · have := low (6 * m - j) (by omega) (by omega) (by omega)
        rwa [show 6 * m - (6 * m - j) = j by omega] at this
      · rw [← fr_tag (by omega), ← fr_tag (by omega)]
        exact h _ (by unfold st; rw [if_pos hi]; omega) (by unfold st; rw [if_pos hi]; omega)
    · have := low (6 * m - j) (by omega) (by omega) (by omega)
      rwa [show 6 * m - (6 * m - j) = j by omega] at this
  · intro j hj hj'
    have hi1 : ∀ j, 3 * m + 2 ≤ j → 6 * m + 1 ≤ j + i → j ≤ 6 * m →
        (K' + 1).testBit j = (K + 1).testBit j := by
      intro j a b c
      have := high (12 * m + 1 - j) (by omega) (by omega) (by omega)
      rwa [show 12 * m + 1 - (12 * m + 1 - j) = j by omega] at this
    by_cases hs : 3 * m + 2 ≤ j
    · exact hi1 j hs (by omega) (by omega)
    · have := tag_decode_high (K := K' + 1) (K' := K + 1) (y := i + 1 - 3 * m) hm (by omega)
        (fun j a b => hi1 j a (by omega) b) (fun i' a => by
          rw [← fr_tag' (by omega), ← fr_tag' (by omega)]
          exact h _ (by unfold st; split_ifs <;> omega) (by unfold st; split_ifs <;> omega))
        (3 * m + 1 - j) (by omega)
      rwa [show 3 * m + 1 - (3 * m + 1 - j) = j by omega] at this

/-! ### Places in the word -/

lemma W_blk {z m K s : ℕ} (hs : s < 15 * m + 14)
    (hK : K < 2 ^ (6 * m + 1) ∨ K = 2 ^ (6 * m + 1) ∧ s < 5 * m + 10) :
    W z m (z + (15 * m + 14) * K + s) = blk m K s := by
  have h1 : (15 * m + 14) * K + s < (15 * m + 14) * 2 ^ (6 * m + 1) + (5 * m + 10) := by
    rcases hK with hK | ⟨rfl, hK⟩
    · have := Nat.mul_le_mul_left (15 * m + 14) (show K + 1 ≤ 2 ^ (6 * m + 1) from hK)
      rw [mul_add_one] at this
      omega
    · omega
  have h2 : z + (15 * m + 14) * K + s - z = (15 * m + 14) * K + s := by omega
  unfold W
  rw [if_neg (by omega), h2, if_pos h1, Nat.mul_add_div (by omega), Nat.mul_add_mod,
    Nat.div_eq_of_lt hs, Nat.mod_eq_of_lt hs, add_zero]

lemma W_fr {z m K s : ℕ} (hs : s < 20 * m + 24) (hK : K < 2 ^ (6 * m + 1)) :
    W z m (z + (15 * m + 14) * K + s) = fr m K s := by
  unfold fr
  split_ifs with h
  · exact W_blk h (Or.inl hK)
  · rw [← W_blk (z := z) (K := K + 1) (s := s - (15 * m + 14)) (by omega) (by omega)]
    congr 1
    rw [mul_add_one]
    omega

lemma W_end {z m j : ℕ} (h : z + ((15 * m + 14) * 2 ^ (6 * m + 1) + (5 * m + 10)) ≤ j) :
    W z m j = 2 := by
  unfold W
  rw [if_neg (by omega), if_neg (by omega)]

/-- Five letters `2` followed by another letter occur only in the markers. -/
lemma marker {z m u : ℕ} (hm : 1 ≤ m) (h : ∀ j < 5, W z m (u + j) = 2) (h5 : W z m (u + 5) ≠ 2) :
    ∃ K, (K ≤ 2 ^ (6 * m + 1) ∧ u = z + (15 * m + 14) * K + 1 ∧ W z m (u + 5) = 0) ∨
      (K < 2 ^ (6 * m + 1) ∧ u = z + (15 * m + 14) * K + (5 * m + 11) ∧ W z m (u + 5) = 1) := by
  have hz : z ≤ u := by
    by_contra hc
    have := h 0 (by omega)
    unfold W at this
    rw [if_pos (by omega)] at this
    omega
  have hu : u + 5 < z + ((15 * m + 14) * 2 ^ (6 * m + 1) + (5 * m + 10)) := by
    by_contra hc
    exact h5 (W_end (by omega))
  obtain ⟨K, o, ho, e⟩ : ∃ K o, o < 15 * m + 14 ∧ u = z + (15 * m + 14) * K + o :=
    ⟨(u - z) / (15 * m + 14), (u - z) % (15 * m + 14), Nat.mod_lt _ (by omega), by
      have := Nat.div_add_mod (u - z) (15 * m + 14); omega⟩
  have hK : K < 2 ^ (6 * m + 1) ∨ K = 2 ^ (6 * m + 1) ∧ o + 5 < 5 * m + 10 := by
    rcases lt_trichotomy K (2 ^ (6 * m + 1)) with h | h | h
    · exact Or.inl h
    · subst h; exact Or.inr ⟨rfl, by omega⟩
    · exfalso
      have := Nat.mul_le_mul_left (15 * m + 14) (show 2 ^ (6 * m + 1) + 1 ≤ K from h)
      rw [mul_add_one] at this
      omega
  have key : ∀ s, o ≤ s → s < o + 5 → s < 15 * m + 14 → blk m K s = 2 := by
    intro s a b c
    rw [← W_blk (z := z) c (by omega), show z + (15 * m + 14) * K + s = u + (s - o) by omega]
    exact h _ (by omega)
  refine ⟨K, ?_⟩
  by_cases o1 : o = 1
  · left
    refine ⟨by omega, by omega, ?_⟩
    rw [show u + 5 = z + (15 * m + 14) * K + 6 by omega, W_blk (by omega) (by omega)]
    simp [blk]
  by_cases o2 : o = 5 * m + 11
  · right
    refine ⟨by omega, by omega, ?_⟩
    rw [show u + 5 = z + (15 * m + 14) * K + (5 * m + 16) by omega, W_blk (by omega) (by omega)]
    unfold blk
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
  exfalso
  by_cases o3 : o = 0
  · have := key 0 (by omega) (by omega) (by omega)
    simp [blk] at this
  by_cases o4 : o ≤ 6
  · have := key 6 (by omega) (by omega) (by omega)
    simp [blk] at this
  by_cases o5 : o ≤ 5 * m + 10
  · obtain ⟨s, s1, s2, s3⟩ : ∃ s, o ≤ s ∧ s < o + 5 ∧ (s - 7) % 5 = 3 :=
      ⟨o + (8 - (o - 7) % 5) % 5, by omega, by omega, by omega⟩
    have := key s s1 s2 (by omega)
    unfold blk at this
    rw [if_neg (by omega)] at this
    by_cases s4 : s < 5 * m + 10
    · rw [if_pos s4] at this
      unfold tag at this
      simp only [s3] at this
      norm_num at this
      exact absurd this (cw_lt _ _ _).ne
    · rw [if_neg s4, if_pos (by omega), if_pos (by omega)] at this
      omega
  by_cases o6 : o ≤ 5 * m + 16
  · have := key (5 * m + 16) (by omega) (by omega) (by omega)
    unfold blk at this
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega),
      if_pos (by omega)] at this
    omega
  · have := key o (by omega) (by omega) (by omega)
    unfold blk at this
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at this
    exact absurd this (mid_lt _ _ _).ne

lemma fr_marker₁ {m K j : ℕ} (hj : j < 5) : fr m K (15 * m + 14 + 1 + j) = 2 := by
  unfold fr blk
  rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]

lemma fr_marker₁' {m K : ℕ} : fr m K (15 * m + 14 + 1 + 5) = 0 := by
  unfold fr blk
  rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]

lemma fr_marker₂ {m K j : ℕ} (hm : 1 ≤ m) (hj : j < 5) : fr m K (5 * m + 11 + j) = 2 := by
  unfold fr blk
  rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega),
    if_neg (by omega)]

lemma fr_marker₂' {m K : ℕ} (hm : 1 ≤ m) : fr m K (5 * m + 11 + 5) = 1 := by
  unfold fr blk
  rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega),
    if_pos (by omega)]

section Word
variable {z m n : ℕ}

/-- The windows are unique in the whole word. -/
lemma window_U (hm : 1 ≤ m) (hn : z + ((15 * m + 14) * 2 ^ (6 * m + 1) + (5 * m + 10)) ≤ n)
    {K i : ℕ} (hK : K < 2 ^ (6 * m + 1)) (h1 : 1 ≤ i) (h2 : i ≤ 6 * m) (h3 : i ≠ 3 * m)
    (h4 : i ≠ 3 * m + 1) :
    U (W z m) n (z + (15 * m + 14) * K + st m i) (10 * m + 8) := by
  have hst : st m i + (10 * m + 8) ≤ 20 * m + 22 := by unfold st; split_ifs <;> omega
  have hb := Nat.mul_le_mul_left (15 * m + 14) (show K + 1 ≤ 2 ^ (6 * m + 1) from hK)
  rw [mul_add_one] at hb
  refine ⟨by omega, by omega, fun i' hi' e => ?_⟩
  have e' : ∀ s, st m i ≤ s → s < st m i + (10 * m + 8) → W z m (i' + (s - st m i)) = fr m K s := by
    intro s a b
    rw [e _ (by omega), ← W_fr (z := z) (by omega) hK]
    congr 1; omega
  have fin : ∀ K' < 2 ^ (6 * m + 1), i' = z + (15 * m + 14) * K' + st m i →
      i' = z + (15 * m + 14) * K + st m i := by
    intro K' hK' hi
    have : K' = K := window_decode hm h1 h2 h3 h4 hK hK' fun s a b => by
      rw [← e' s a b, ← W_fr (z := z) (by omega) hK']
      congr 1; omega
    rw [hi, this]
  by_cases hi : i ≤ 3 * m + 1
  · have hs1 : st m i ≤ 5 * m + 8 ∧ 7 ≤ st m i := by unfold st; split_ifs; omega
    obtain ⟨K', h | h⟩ := marker (z := z) (m := m) (u := i' + (5 * m + 11 - st m i)) hm
      (fun j hj => by
        rw [← fr_marker₂ (m := m) (K := K) hm hj, ← e' _ (by omega) (by omega)]; congr 1; omega)
      (by
        rw [show i' + (5 * m + 11 - st m i) + 5 = i' + (5 * m + 11 + 5 - st m i) by omega,
          e' _ (by omega) (by omega), fr_marker₂' hm]; omega)
    · exfalso
      have := h.2.2
      rw [show i' + (5 * m + 11 - st m i) + 5 = i' + (5 * m + 11 + 5 - st m i) by omega,
          e' _ (by omega) (by omega), fr_marker₂' hm] at this
      omega
    · exact fin K' h.1 (by omega)
  · have hs1 : st m i ≤ 10 * m + 14 ∧ 5 * m + 18 ≤ st m i := by
      unfold st; split_ifs; omega
    obtain ⟨K', h | h⟩ := marker (z := z) (m := m) (u := i' + (15 * m + 14 + 1 - st m i)) hm
      (fun j hj => by
        rw [← fr_marker₁ (m := m) (K := K) hj, ← e' _ (by omega) (by omega)]; congr 1; omega)
      (by
        rw [show i' + (15 * m + 14 + 1 - st m i) + 5 = i' + (15 * m + 14 + 1 + 5 - st m i) by omega,
          e' _ (by omega) (by omega), fr_marker₁']; omega)
    · rcases K' with _ | K'
      · exfalso
        have a := e' (st m i) le_rfl (by omega)
        have b := fr_lt m K (st m i)
        rw [← a, Nat.sub_self, add_zero] at b
        unfold W at b
        rw [if_pos (by omega)] at b
        omega
      · refine fin K' (by omega) ?_
        have := h.2.1
        rw [mul_add_one] at this
        omega
    · exfalso
      have := h.2.2
      rw [show i' + (15 * m + 14 + 1 - st m i) + 5 = i' + (15 * m + 14 + 1 + 5 - st m i) by omega,
          e' _ (by omega) (by omega), fr_marker₁'] at this
      omega

/-- The marker `0222220` with the tag behind it is unique, except for the tag of `0`. -/
lemma tag_U (hm : 1 ≤ m) (hn : z + ((15 * m + 14) * 2 ^ (6 * m + 1) + (5 * m + 10)) ≤ n)
    {K : ℕ} (h0 : 1 ≤ K) (hK : K < 2 ^ (6 * m + 1)) :
    U (W z m) n (z + (15 * m + 14) * K) (5 * m + 10) := by
  have hb := Nat.mul_le_mul_left (15 * m + 14) (show K + 1 ≤ 2 ^ (6 * m + 1) from hK)
  rw [mul_add_one] at hb
  refine ⟨by omega, by omega, fun i' hi' e => ?_⟩
  have e' : ∀ s < 5 * m + 10, W z m (i' + s) = blk m K s := by
    intro s a
    rw [e s a, W_blk (by omega) (Or.inl hK)]
  have m1 : ∀ j < 5, W z m (i' + 1 + j) = 2 := fun j hj => by
    rw [add_assoc, e' _ (by omega)]
    unfold blk
    rw [if_pos (by omega), if_neg (by omega)]
  have m2 : W z m (i' + 1 + 5) = 0 := by
    rw [add_assoc, e' _ (by omega)]
    simp [blk]
  obtain ⟨K', h | h⟩ := marker hm m1 (by omega)
  · have hi : i' = z + (15 * m + 14) * K' := by omega
    have hbits := tag_decode (K := K') (K' := K) hm fun q hq => by
      have a := e' (7 + q) (by omega)
      rw [hi, W_blk (by omega) (by omega)] at a
      unfold blk at a
      rwa [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega),
        show 7 + q - 7 = q by omega] at a
    have hmod : K' % 2 ^ (6 * m + 1) = K % 2 ^ (6 * m + 1) := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      by_cases hj : j < 6 * m + 1
      · rw [hbits j (by omega)]
      · simp [hj]
    rw [Nat.mod_eq_of_lt hK] at hmod
    rcases h.1.lt_or_eq with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at hmod
      rw [hi, hmod]
    · rw [h', Nat.mod_self] at hmod
      omega
  · omega

/-- The height in the middle between two tags is at least `10m + 8`. -/
lemma height_mid (hm : 1 ≤ m) (hn : z + ((15 * m + 14) * 2 ^ (6 * m + 1) + (5 * m + 10)) ≤ n)
    {K : ℕ} (hK : K + 1 < 2 ^ (6 * m + 1)) :
    10 * m + 8 ≤ height (W z m) n (z + (15 * m + 14) * K + (10 * m + 16)) := by
  have hb : ∀ K' < 2 ^ (6 * m + 1),
      (15 * m + 14) * K' + (15 * m + 14) ≤ (15 * m + 14) * 2 ^ (6 * m + 1) := fun K' h => by
    have := Nat.mul_le_mul_left (15 * m + 14) (show K' + 1 ≤ 2 ^ (6 * m + 1) from h)
    rwa [mul_add_one] at this
  have hbK := hb K (by omega)
  refine le_height (by omega) fun i ℓ h1 h2 h3 h4 h5 => ?_
  obtain ⟨s₀, rfl⟩ : ∃ s₀, i = z + (15 * m + 14) * K + s₀ :=
    ⟨i - (z + (15 * m + 14) * K), by omega⟩
  obtain ⟨K', a, b, c⟩ := fr_repeat (s₀ := s₀) (ℓ := ℓ) hm hK (by omega) (by omega) h4
  have hbK' := hb K' a
  have := h5.2.2 (z + (15 * m + 14) * K' + s₀) (by omega) fun j hj => by
    rw [add_assoc _ s₀ j, add_assoc _ s₀ j, W_fr (by omega) a, W_fr (by omega) (by omega)]
    exact c _ (by omega) (by omega)
  exact b (Nat.eq_of_mul_eq_mul_left (show 0 < 15 * m + 14 by omega) (by omega))

/-- The height near the end of the last run is at least `r`. -/
lemma height_end {r : ℕ} (hr : 2 ≤ r)
    (hn : z + ((15 * m + 14) * 2 ^ (6 * m + 1) + (5 * m + 10)) + r = n) :
    r ≤ height (W z m) n (n - 2) := by
  refine le_height (by omega) fun i ℓ h1 h2 h3 h4 h5 => ?_
  have := h5.2.2 (if i = n - r then n - r + 1 else n - r) (by split_ifs <;> omega) (by
    intro j hj
    rw [W_end (by split_ifs <;> omega), W_end (by omega)])
  split_ifs at this <;> omega

/-- The height changes at least `10m - 4` times from tag to tag. -/
lemma changes_tag (hm : 1 ≤ m) (hn : z + ((15 * m + 14) * 2 ^ (6 * m + 1) + (5 * m + 10)) ≤ n)
    (k : ℕ) (hk : k + 1 < 2 ^ (6 * m + 1)) :
    k * (10 * m - 4) ≤ (changes (W z m) n (z + (15 * m + 14) * (k + 1))).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih := ih (by omega)
    have hb := Nat.mul_le_mul_left (15 * m + 14) (show k + 1 + 1 + 1 ≤ 2 ^ (6 * m + 1) from hk)
    rw [mul_add_one, mul_add_one] at hb
    have t1 := height_le (tag_U hm hn (K := k + 1) (by omega) (by omega)) le_rfl (by omega)
    have t2 := height_le (tag_U hm hn (K := k + 1 + 1) (by omega) (by omega)) le_rfl (by omega)
    have t3 := height_mid hm hn (K := k + 1) (by omega)
    have d1 := (height_diff (T := W z m) (n := n)
      (show z + (15 * m + 14) * (k + 1) ≤ z + (15 * m + 14) * (k + 1) + (10 * m + 16) by omega)
      (by omega)).1
    have d2 := (height_diff (T := W z m) (n := n)
      (show z + (15 * m + 14) * (k + 1) + (10 * m + 16) ≤ z + (15 * m + 14) * (k + 1 + 1) by
        rw [mul_add_one _ (k + 1)]; omega)
      (by rw [mul_add_one _ (k + 1)]; omega)).2
    rw [add_one_mul]
    omega

/-- **The count.** With `N = 2 ^ (6m + 1)` and a last run of `r ≥ 2` letters. -/
lemma card_W {r : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r)
    (hn : z + ((15 * m + 14) * 2 ^ (6 * m + 1) + (5 * m + 10)) + r = n) :
    (2 ^ (6 * m + 1) - 1) * (6 * m - 3) + (2 ^ (6 * m + 1) - 2) * (10 * m - 4) + r ≤
      (SUSs (word (W z m) n)).card + (5 * m + 10) := by
  classical
  have hN : 2 ≤ 2 ^ (6 * m + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  let idx : ℕ → ℕ := fun t => if t < 3 * m - 2 then t + 2 else t + 4
  let f : ℕ × ℕ → ℕ × ℕ := fun I => (z + (15 * m + 14) * I.1 + st m (idx I.2), 10 * m + 8)
  let D : Finset (ℕ × ℕ) := Finset.range (2 ^ (6 * m + 1) - 1) ×ˢ Finset.range (6 * m - 3)
  have hst : ∀ t < 6 * m - 3, 2 ≤ idx t ∧ idx t ≤ 6 * m ∧ idx t ≠ 3 * m ∧ idx t ≠ 3 * m + 1 ∧
      11 ≤ st m (idx t) ∧ st m (idx t) ≤ 10 * m + 14 := by
    intro t ht
    have : 2 ≤ idx t ∧ idx t ≤ 6 * m ∧ idx t ≠ 3 * m ∧ idx t ≠ 3 * m + 1 := by
      simp only [idx]; split_ifs <;> omega
    unfold st
    refine ⟨this.1, this.2.1, this.2.2.1, this.2.2.2, ?_, ?_⟩ <;> split_ifs <;> omega
  have hinj : Set.InjOn f D := by
    rintro ⟨K, t⟩ hI ⟨K', t'⟩ hI' e
    simp only [D, Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hI hI'
    simp only [f, Prod.mk.injEq, and_true] at e
    have a := hst t hI.2
    have a' := hst t' hI'.2
    have e1 : (15 * m + 14) * K + st m (idx t) = (15 * m + 14) * K' + st m (idx t') := by omega
    have e2 := congrArg (· / (15 * m + 14)) e1
    simp only [Nat.mul_add_div (show 0 < 15 * m + 14 by omega)] at e2
    rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at e2
    have e3 : K = K' := by omega
    subst e3
    have e4 : st m (idx t) = st m (idx t') := by omega
    have e5 : idx t = idx t' := by
      unfold st at e4; split_ifs at e4 <;> omega
    have e6 : t = t' := by
      simp only [idx] at e5; split_ifs at e5 <;> omega
    rw [e6]
  have hA : ∀ I ∈ D.image f, I ∈ SUSs (word (W z m) n) ∧ ¬ U (W z m) n I.1 (I.2 - 1) ∧
      ¬ U (W z m) n (I.1 + 1) (I.2 - 1) := by
    intro I hI
    obtain ⟨⟨K, t⟩, hJ, rfl⟩ := Finset.mem_image.1 hI
    simp only [D, Finset.mem_product, Finset.mem_range] at hJ
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hst t hJ.2
    have hU := window_U (z := z) (n := n) hm (by omega) (K := K) (by omega) (by omega) a2 a3 a4
    have hh := height_mid (z := z) (n := n) hm (by omega) (K := K) (by omega)
    simp only [f]
    refine ⟨mem_SUSs_word.2 ⟨z + (15 * m + 14) * K + (10 * m + 16), hU, by omega, by omega,
      le_antisymm hh (height_le hU (by omega) (by omega))⟩, fun h => ?_, fun h => ?_⟩
    · have := height_le (p := z + (15 * m + 14) * K + (10 * m + 16)) h (by omega) (by omega)
      omega
    · have := height_le (p := z + (15 * m + 14) * K + (10 * m + 16)) h (by omega) (by omega)
      omega
  have hcount := card_SUSs_ge (D.image f) hA (x := n - 2) (by omega)
  rw [Finset.card_image_of_injOn hinj] at hcount
  have hD : D.card = (2 ^ (6 * m + 1) - 1) * (6 * m - 3) := by simp [D]
  have hk := changes_tag (z := z) (n := n) hm (by omega) (2 ^ (6 * m + 1) - 2) (by omega)
  rw [show 2 ^ (6 * m + 1) - 2 + 1 = 2 ^ (6 * m + 1) - 1 by omega] at hk
  have hb := Nat.mul_le_mul_left (15 * m + 14)
    (show 2 ^ (6 * m + 1) - 1 + 1 ≤ 2 ^ (6 * m + 1) by omega)
  rw [mul_add_one] at hb
  have ht := height_le (tag_U (z := z) (n := n) hm (by omega) (K := 2 ^ (6 * m + 1) - 1) (by omega)
    (by omega)) le_rfl (by omega)
  have he := height_end (z := z) (m := m) hr hn
  have hd := (height_diff (T := W z m) (n := n)
    (show z + (15 * m + 14) * (2 ^ (6 * m + 1) - 1) ≤ n - 2 by omega) (by omega)).1
  omega

end Word

/-! ## 6. Linear excess: the theorems -/

lemma two_pow_ge {m : ℕ} (hm : 1 ≤ m) : 128 * m ≤ 2 ^ (6 * m + 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have : 2 ^ (6 * (m + 1) + 1) = 64 * 2 ^ (6 * m + 1) := by ring
    omega

/-- The count, without subtractions of natural numbers. -/
lemma card_W' {z m r : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r) :
    (2 : ℝ) ^ (6 * m + 1) * (16 * m - 7) + r - 31 * m + 1 ≤
      (SUSs (word (W z m) (z + ((15 * m + 14) * 2 ^ (6 * m + 1) + (5 * m + 10)) + r))).card := by
  have h := card_W (z := z) hm hr rfl
  have hN := two_pow_ge hm
  generalize (SUSs (word (W z m) _)).card = P at h ⊢
  have e : ((2 ^ (6 * m + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (6 * m + 1) := by push_cast; rfl
  rw [← e]
  generalize 2 ^ (6 * m + 1) = N at h hN ⊢
  have h' : (((N - 1) * (6 * m - 3) + (N - 2) * (10 * m - 4) + r : ℕ) : ℝ) ≤
      ((P + (5 * m + 10) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast [Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_sub (show 2 ≤ N by omega),
    Nat.cast_sub (show 3 ≤ 6 * m by omega), Nat.cast_sub (show 4 ≤ 10 * m by omega)] at h'
  linarith

lemma mem_word_W {z m r : ℕ} (hm : 1 ≤ m) (x : ℕ) :
    x ∈ word (W z m) (z + ((15 * m + 14) * 2 ^ (6 * m + 1) + (5 * m + 10)) + r) ↔ x < z + 3 := by
  have hN := two_pow_ge hm
  have hb := Nat.mul_le_mul_left (15 * m + 14) (show 1 ≤ 2 ^ (6 * m + 1) by omega)
  simp only [word, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, _, rfl⟩
    unfold W
    split_ifs
    · omega
    · exact (blk_lt _ _ _).trans_le (by omega)
    · omega
  · intro hx
    by_cases h : 3 ≤ x
    · refine ⟨x - 3, by omega, ?_⟩
      unfold W
      rw [if_pos (by omega)]
      omega
    · have key : ∀ s < 15 * m + 14, W z m (z + s) = blk m 0 s := fun s hs => by
        have := W_blk (z := z) (m := m) (K := 0) hs (by omega)
        simpa using this
      obtain rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 := by omega
      · exact ⟨z + 0, by omega, by rw [key _ (by omega)]; simp [blk]⟩
      · refine ⟨z + (5 * m + 16), by omega, ?_⟩
        rw [key _ (by omega)]
        unfold blk
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega),
          if_pos (by omega)]
      · exact ⟨z + 1, by omega, by rw [key _ (by omega)]; simp [blk]⟩

/-- **Linear excess.** For every alphabet size `σ ≥ 3` and all large `n` there is a word of length
`n` with exactly `σ` different letters and at least `(1 + 1/1000) n` SUSs. -/
theorem linear_excess {σ : ℕ} (hσ : 3 ≤ σ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ w : List (Fin σ), w.length = n ∧ (∀ a, a ∈ w) ∧
      (1 + 1 / 1000 : ℝ) * n ≤ (SUSs w).card := by
  obtain ⟨z, rfl⟩ : ∃ z, σ = z + 3 := ⟨σ - 3, by omega⟩
  let base : ℕ → ℕ := fun m => z + ((15 * m + 14) * 2 ^ (6 * m + 1) + (5 * m + 10)) + 2
  refine ⟨base (1000 + z), fun n hn => ?_⟩
  have hb : ∀ m, m ≤ base m := fun m => by simp only [base]; omega
  have hle : 1000 + z ≤ n := (hb _).trans hn
  set m := Nat.findGreatest (fun m => base m ≤ n) n with hmdef
  have hm1 : base m ≤ n := Nat.findGreatest_spec (P := fun m => base m ≤ n) hle hn
  have hm2 : 1000 + z ≤ m := Nat.le_findGreatest hle hn
  have hm3 : n < base (m + 1) := by
    by_contra hc
    have hc : base (m + 1) ≤ n := by omega
    have := Nat.le_findGreatest (P := fun m => base m ≤ n) ((hb _).trans hc) hc
    omega
  obtain ⟨r, hr⟩ : ∃ r, n = z + ((15 * m + 14) * 2 ^ (6 * m + 1) + (5 * m + 10)) + r :=
    ⟨n - (z + ((15 * m + 14) * 2 ^ (6 * m + 1) + (5 * m + 10))), by simp only [base] at hm1; omega⟩
  have hr2 : 2 ≤ r := by simp only [base] at hm1; omega
  obtain ⟨v, a1, a2, a3⟩ := exists_fin_word (mem_word_W (z := z) (m := m) (r := r) (by omega))
  refine ⟨v, by rw [a1, length_word, hr], a2, ?_⟩
  rw [a3]
  refine le_trans ?_ (card_W' (by omega) hr2)
  have hN := two_pow_ge (show 1 ≤ m by omega)
  have hn' : n < z + ((15 * m + 29) * (64 * 2 ^ (6 * m + 1)) + (5 * m + 15)) + 2 := by
    have : 2 ^ (6 * (m + 1) + 1) = 64 * 2 ^ (6 * m + 1) := by ring
    simp only [base] at hm3
    rw [this, show 15 * (m + 1) + 14 = 15 * m + 29 by ring,
      show 5 * (m + 1) + 10 = 5 * m + 15 by ring] at hm3
    exact hm3
  have e : ((2 ^ (6 * m + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (6 * m + 1) := by push_cast; rfl
  rw [← e]
  generalize 2 ^ (6 * m + 1) = N at *
  have r1 : (n : ℝ) = z + ((15 * m + 14) * N + (5 * m + 10)) + r := by rw [hr]; push_cast; ring
  have r2 : (n : ℝ) < z + ((15 * m + 29) * (64 * N) + (5 * m + 15)) + 2 := by exact_mod_cast hn'
  have r3 : (1000 : ℝ) + z ≤ m := by exact_mod_cast hm2
  have r4 : (128 : ℝ) * m ≤ N := by exact_mod_cast hN
  have r5 : (0 : ℝ) ≤ z := by positivity
  have r6 : (1000 : ℝ) * N ≤ m * N := by nlinarith
  have r7 : (8192 : ℝ) * m ≤ m * N := by nlinarith
  linarith

/-- For infinitely many lengths the factor is as near to `16/15` as we want. -/
theorem factor_sixteen_fifteenths {σ : ℕ} (hσ : 3 ≤ σ) {c : ℝ} (hc : c < 16 / 15) (n₀ : ℕ) :
    ∃ n ≥ n₀, ∃ w : List (Fin σ), w.length = n ∧ (∀ a, a ∈ w) ∧ c * n < (SUSs w).card := by
  obtain ⟨z, rfl⟩ : ∃ z, σ = z + 3 := ⟨σ - 3, by omega⟩
  obtain ⟨M, hM⟩ := exists_nat_ge (23 / (16 - 15 * max c 0))
  have hc' : max c 0 < 16 / 15 := max_lt hc (by norm_num)
  have hc0 : 0 ≤ max c 0 := le_max_right _ _
  have hcc : c ≤ max c 0 := le_max_left _ _
  generalize max c 0 = d at *
  let m := M + n₀ + z + 1
  obtain ⟨v, a1, a2, a3⟩ := exists_fin_word (mem_word_W (z := z) (m := m) (r := 2) (by omega))
  refine ⟨_, ?_, v, by rw [a1, length_word], a2, ?_⟩
  · simp only [m]; omega
  rw [a3]
  refine lt_of_lt_of_le ?_ (card_W' (by omega) le_rfl)
  have hN := two_pow_ge (show 1 ≤ m by omega)
  have hz : z ≤ m := by omega
  have hMm : (M : ℝ) ≤ m := by exact_mod_cast (show M ≤ m by omega)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have e : ((2 ^ (6 * m + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (6 * m + 1) := by push_cast; rfl
  rw [← e]
  generalize 2 ^ (6 * m + 1) = N at *
  generalize m = m at *
  have r2 : (z : ℝ) ≤ m := by exact_mod_cast hz
  have r4 : (128 : ℝ) * m ≤ N := by exact_mod_cast hN
  have r3 : 23 ≤ (16 - 15 * d) * m := by
    rw [div_le_iff₀ (by linarith)] at hM
    nlinarith
  push_cast
  have r5 : (N : ℝ) * 23 ≤ N * ((16 - 15 * d) * m) := mul_le_mul_of_nonneg_left r3 (by positivity)
  have r6 : c * (z + ((15 * m + 14) * N + (5 * m + 10)) + 2) ≤
      d * (z + ((15 * m + 14) * N + (5 * m + 10)) + 2) :=
    mul_le_mul_of_nonneg_right hcc (by positivity)
  have r7 : d * N ≤ 16 / 15 * N := mul_le_mul_of_nonneg_right hc'.le (by positivity)
  have r8 : d * (z + 5 * m + 12) ≤ 16 / 15 * (z + 5 * m + 12) :=
    mul_le_mul_of_nonneg_right hc'.le (by positivity)
  nlinarith

end ShortestUniqueSubstrings

#print axioms ShortestUniqueSubstrings.card_abbbc
#print axioms ShortestUniqueSubstrings.card_aabaaaabb
#print axioms ShortestUniqueSubstrings.conjecture_false_binary
#print axioms ShortestUniqueSubstrings.conjecture_false
#print axioms ShortestUniqueSubstrings.linear_excess
#print axioms ShortestUniqueSubstrings.factor_sixteen_fifteenths
