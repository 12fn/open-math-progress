import Mathlib

/-!
# The mean squared diagonal of a convex polygon

For every convex `n`-gon with `n ≥ 4`, the mean of the squared lengths of the diagonals is at least `2/3` of the
mean of the squared lengths of the sides. The constant is the best one for every `n`.

* `two_thirds_le`: the inequality. `pairs_ge`: the same for the sum over all pairs of vertices, `n ≥ 3`.
* `eq_iff`, `convex_of_flat`: equality holds exactly for the flat polygons `A, M, …, M, B`, `M` the midpoint of `A B`.
* `pairs_eq_iff`: the same polygons have equality in `pairs_ge`, for `n ≥ 4`.
* `two_thirds_lt`: no equality for strictly convex polygons.
* `isLeast_ratio`, `isGLB_ratio`: `2/3` is the minimum in the wide sense and the infimum in the strict sense.

What a reader has to check are the definitions `orient`, `StrictlyConvexPolygon`, `ConvexPolygon`,
`diagonals`, `meanSqSide`, `meanSqDiagonal`, and the statements of these theorems.
-/

open Finset Topology
noncomputable section
namespace SquaredDiagonals

/-- The plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Twice the signed area of the triangle `A B C`: positive exactly if `A, B, C` is a left turn. -/
def orient (A B C : Plane) : ℝ :=
  (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)

/-- `P 0, P 1, …, P (n-1)` are the vertices of a strictly convex polygon, in counterclockwise order:
every three vertices, taken in their order, make a left turn. -/
def StrictlyConvexPolygon {n : ℕ} (P : Fin n → Plane) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → 0 < orient (P i) (P j) (P k)

/-- Convex polygons in the wide sense: limits of strictly convex polygons with the same number of vertices. -/
def ConvexPolygon {n : ℕ} (P : Fin n → Plane) : Prop :=
  P ∈ closure {Q : Fin n → Plane | StrictlyConvexPolygon Q}

/-- The pairs `i < j` that are not neighbours in the cyclic order. (`i + 1` is taken modulo `n`.) -/
def diagonals (n : ℕ) [NeZero n] : Finset (Fin n × Fin n) :=
  univ.filter fun p => p.1 < p.2 ∧ p.2 ≠ p.1 + 1 ∧ p.1 ≠ p.2 + 1

/-- The mean of the squared lengths of the `n` sides `P i P (i+1)`. -/
def meanSqSide {n : ℕ} [NeZero n] (P : Fin n → Plane) : ℝ :=
  (∑ i, dist (P i) (P (i + 1)) ^ 2) / n

/-- The mean of the squared lengths of the diagonals. -/
def meanSqDiagonal {n : ℕ} [NeZero n] (P : Fin n → Plane) : ℝ :=
  (∑ p ∈ diagonals n, dist (P p.1) (P p.2) ^ 2) / (diagonals n).card

/-! ## 1. Four points: no direction separates two crossing diagonals -/

/-- For `i < j < k < l`, the pairs `x i, x k` and `x j, x l` are not separated by a number. -/
def FourPoint {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ i j k l : Fin n, i < j → j < k → k < l →
    min (x i) (x k) ≤ max (x j) (x l) ∧ min (x j) (x l) ≤ max (x i) (x k)

/-- The projection of the plane to a line, not normalised. -/
def proj (u v : ℝ) (A : Plane) : ℝ := u * A 0 + v * A 1

lemma StrictlyConvexPolygon.fourPoint {n : ℕ} {P : Fin n → Plane} (h : StrictlyConvexPolygon P) (u v : ℝ) :
    FourPoint fun i => proj u v (P i) := by
  intro i j k l hij hjk hkl
  have h1 := h j k l hjk hkl
  have h2 := h i j k hij hjk
  have h3 := h i k l (hij.trans hjk) hkl
  have h4 := h i j l hij (hjk.trans hkl)
  have e1 : orient (P j) (P k) (P l) + orient (P i) (P j) (P l)
      = orient (P i) (P k) (P l) + orient (P i) (P j) (P k) := by unfold orient; ring
  have e2 : orient (P j) (P k) (P l) * proj u v (P i) + orient (P i) (P j) (P l) * proj u v (P k)
      = orient (P i) (P k) (P l) * proj u v (P j) + orient (P i) (P j) (P k) * proj u v (P l) := by
    unfold orient proj; ring
  dsimp only
  generalize proj u v (P i) = a at *
  generalize proj u v (P j) = b at *
  generalize proj u v (P k) = c at *
  generalize proj u v (P l) = d at *
  generalize orient (P j) (P k) (P l) = p at *
  generalize orient (P i) (P j) (P l) = q at *
  generalize orient (P i) (P k) (P l) = r at *
  generalize orient (P i) (P j) (P k) = s at *
  constructor
  · by_contra hc
    push Not at hc
    obtain ⟨m, hm1, hm2⟩ := exists_between hc
    obtain ⟨k1, k2⟩ := max_lt_iff.1 hm1
    obtain ⟨k3, k4⟩ := lt_min_iff.1 hm2
    nlinarith [mul_pos h1 (sub_pos.2 k3), mul_pos h4 (sub_pos.2 k4), mul_pos h3 (sub_pos.2 k1),
      mul_pos h2 (sub_pos.2 k2), congrArg (m * ·) e1]
  · by_contra hc
    push Not at hc
    obtain ⟨m, hm1, hm2⟩ := exists_between hc
    obtain ⟨k1, k2⟩ := max_lt_iff.1 hm1
    obtain ⟨k3, k4⟩ := lt_min_iff.1 hm2
    nlinarith [mul_pos h1 (sub_pos.2 k1), mul_pos h4 (sub_pos.2 k2), mul_pos h3 (sub_pos.2 k3),
      mul_pos h2 (sub_pos.2 k4), congrArg (m * ·) e1]

lemma continuous_proj (u v : ℝ) : Continuous (proj u v) := by unfold proj; fun_prop

lemma ConvexPolygon.fourPoint {n : ℕ} {P : Fin n → Plane} (h : ConvexPolygon P) (u v : ℝ) :
    FourPoint fun i => proj u v (P i) := by
  have hc : IsClosed {Q : Fin n → Plane | FourPoint fun i => proj u v (Q i)} := by
    have hp : ∀ i, Continuous fun Q : Fin n → Plane => proj u v (Q i) := fun i =>
      (continuous_proj u v).comp (continuous_apply i)
    simp only [FourPoint, Set.ofPred_forall, Set.ofPred_and]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k =>
      isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    exact (isClosed_le ((hp i).min (hp k)) ((hp j).max (hp l))).inter
      (isClosed_le ((hp j).min (hp l)) ((hp i).max (hp k)))
  exact closure_minimal (fun Q hQ => hQ.fourPoint u v) hc h

/-! ## 2. Numbers that go up once and down once -/

/-- A monotone chain: intermediate steps do not increase the sum of the squared steps. -/
lemma chain_up (y : ℕ → ℝ) (p q : ℕ) (hpq : p ≤ q) (h : ∀ i, p ≤ i → i < q → y i ≤ y (i + 1)) :
    ∑ i ∈ Ico p q, (y i - y (i + 1)) ^ 2 ≤ (y q - y p) ^ 2 ∧ y p ≤ y q := by
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ q hq ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi hi' => h i hi (by omega)
    have h3 := h q hq (by omega)
    rw [sum_Ico_succ_top hq]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3)]

lemma chain_down (y : ℕ → ℝ) (p q : ℕ) (hpq : p ≤ q) (h : ∀ i, p ≤ i → i < q → y (i + 1) ≤ y i) :
    ∑ i ∈ Ico p q, (y i - y (i + 1)) ^ 2 ≤ (y q - y p) ^ 2 ∧ y q ≤ y p := by
  have := chain_up (fun i => - y i) p q hpq fun i h1 h2 => neg_le_neg (h i h1 h2)
  constructor
  · calc _ = ∑ i ∈ Ico p q, (-y i - -y (i + 1)) ^ 2 := sum_congr rfl fun i _ => by ring
      _ ≤ _ := this.1
      _ = _ := by ring
  · linarith [this.2]

/-- `y 0, …, y n` with `y n = y 0` goes up until `b` and down afterwards. -/
structure UpDown (n b : ℕ) (y : ℕ → ℝ) : Prop where
  pos : 0 < b
  lt : b < n
  up : ∀ i, i < b → y i ≤ y (i + 1)
  down : ∀ i, b ≤ i → i < n → y (i + 1) ≤ y i
  per : y n = y 0

lemma UpDown.steps_left {n b : ℕ} {y : ℕ → ℝ} (h : UpDown n b y) {t : ℕ} (ht : t ≤ b) :
    ∑ i ∈ range n, (y i - y (i + 1)) ^ 2 ≤ (y t - y 0) ^ 2 + (y b - y t) ^ 2 + (y b - y 0) ^ 2 := by
  have h1 := (chain_up y 0 t (by omega) fun i _ hi => h.up i (by omega)).1
  have h2 := (chain_up y t b ht fun i _ hi => h.up i (by omega)).1
  have h3 := (chain_down y b n h.lt.le fun i hi hi' => h.down i hi hi').1
  rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le b) h.lt.le,
    ← sum_Ico_consecutive _ (Nat.zero_le t) ht]
  rw [h.per] at h3
  nlinarith

lemma UpDown.steps_right {n b : ℕ} {y : ℕ → ℝ} (h : UpDown n b y) {s : ℕ} (hs : b ≤ s) (hs' : s ≤ n) :
    ∑ i ∈ range n, (y i - y (i + 1)) ^ 2 ≤ (y b - y 0) ^ 2 + (y b - y s) ^ 2 + (y s - y 0) ^ 2 := by
  have h1 := (chain_up y 0 b (by omega) fun i _ hi => h.up i (by omega)).1
  have h2 := (chain_down y b s hs fun i hi hi' => h.down i (by omega) (by omega)).1
  have h3 := (chain_down y s n hs' fun i hi hi' => h.down i (by omega) (by omega)).1
  rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le b) h.lt.le, ← sum_Ico_consecutive _ hs hs']
  rw [h.per] at h3
  nlinarith

lemma UpDown.steps_both {n b : ℕ} {y : ℕ → ℝ} (h : UpDown n b y) {t s : ℕ} (ht : t ≤ b) (hs : b ≤ s)
    (hs' : s ≤ n) : ∑ i ∈ range n, (y i - y (i + 1)) ^ 2
      ≤ (y t - y 0) ^ 2 + (y b - y t) ^ 2 + (y b - y s) ^ 2 + (y s - y 0) ^ 2 := by
  have h1 := (chain_up y 0 t (by omega) fun i _ hi => h.up i (by omega)).1
  have h1' := (chain_up y t b ht fun i _ hi => h.up i (by omega)).1
  have h2 := (chain_down y b s hs fun i hi hi' => h.down i (by omega) (by omega)).1
  have h3 := (chain_down y s n hs' fun i hi hi' => h.down i (by omega) (by omega)).1
  rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le b) h.lt.le, ← sum_Ico_consecutive _ hs hs',
    ← sum_Ico_consecutive _ (Nat.zero_le t) ht]
  rw [h.per] at h3
  nlinarith

/-- One further point `t` between the extremes: the inequality with the exact remainder. -/
lemma UpDown.key {n b : ℕ} {y : ℕ → ℝ} (h : UpDown n b y) (c : ℝ) {t : ℕ} (ht0 : t ≠ 0) (htb : t ≠ b)
    (htn : t < n) : ∑ i ∈ range n, (y i - y (i + 1)) ^ 2 + (y 0 + y t + y b - 3 * c) ^ 2
      + 3 * ∑ i ∈ range n \ {0, t, b}, (y i - c) ^ 2 ≤ 3 * ∑ i ∈ range n, (y i - c) ^ 2 := by
  have hsub : ({0, t, b} : Finset ℕ) ⊆ range n := by
    intro i; simp only [mem_insert, mem_singleton, mem_range]; have := h.lt; omega
  have hb := h.pos
  have e : ∑ i ∈ ({0, t, b} : Finset ℕ), (y i - c) ^ 2 = (y 0 - c) ^ 2 + (y t - c) ^ 2 + (y b - c) ^ 2 := by
    rw [sum_insert (by simp; omega), sum_insert (by simpa using htb), sum_singleton, add_assoc]
  have hs := sum_sdiff (f := fun i => (y i - c) ^ 2) hsub
  rw [e] at hs
  have : ∑ i ∈ range n, (y i - y (i + 1)) ^ 2 ≤ (y t - y 0) ^ 2 + (y b - y t) ^ 2 + (y b - y 0) ^ 2 := by
    rcases le_total t b with h' | h'
    · exact h.steps_left h'
    · have := h.steps_right h' htn.le; nlinarith
  nlinarith

lemma UpDown.le {n b : ℕ} {y : ℕ → ℝ} (h : UpDown n b y) (hn : 3 ≤ n) (c : ℝ) :
    ∑ i ∈ range n, (y i - y (i + 1)) ^ 2 ≤ 3 * ∑ i ∈ range n, (y i - c) ^ 2 := by
  obtain ⟨t, h0, h1, h2⟩ : ∃ t, t ≠ 0 ∧ t ≠ b ∧ t < n := by
    by_cases hb : b = 1
    · exact ⟨2, by omega, by omega, by omega⟩
    · exact ⟨1, by omega, by omega, by omega⟩
  have := h.key c h0 h1 h2
  have : 0 ≤ ∑ i ∈ range n \ {0, t, b}, (y i - c) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [sq_nonneg (y 0 + y t + y b - 3 * c)]

/-- Equality: all other numbers are the middle of the extremes, and the extremes are neighbours. -/
lemma UpDown.eq_case {n b : ℕ} {y : ℕ → ℝ} (h : UpDown n b y) (hn : 4 ≤ n) (c : ℝ) (hne : y 0 ≠ y b)
    (he : 3 * ∑ i ∈ range n, (y i - c) ^ 2 ≤ ∑ i ∈ range n, (y i - y (i + 1)) ^ 2) :
    (∀ t, t ≠ 0 → t ≠ b → t < n → y t = c) ∧ y 0 + y b = 2 * c ∧ (b = 1 ∨ b + 1 = n) := by
  have hbn := h.lt
  have hb0 := h.pos
  have key : ∀ t s, t ≠ 0 → t ≠ b → t < n → s ≠ 0 → s ≠ b → s < n → s ≠ t →
      y s = c ∧ y 0 + y t + y b = 3 * c := by
    intro t s h1 h2 h3 h4 h5 h6 h7
    have k := h.key c h1 h2 h3
    have hs : (y s - c) ^ 2 ≤ ∑ i ∈ range n \ {0, t, b}, (y i - c) ^ 2 :=
      single_le_sum (f := fun i => (y i - c) ^ 2) (fun _ _ => sq_nonneg _) (by simp; omega)
    have a1 : (y s - c) ^ 2 = 0 := by nlinarith [sq_nonneg (y s - c), sq_nonneg (y 0 + y t + y b - 3 * c)]
    have a2 : (y 0 + y t + y b - 3 * c) ^ 2 = 0 := by
      nlinarith [sq_nonneg (y s - c), sq_nonneg (y 0 + y t + y b - 3 * c)]
    exact ⟨by linarith [pow_eq_zero_iff (two_ne_zero) |>.1 a1], by linarith [pow_eq_zero_iff (two_ne_zero) |>.1 a2]⟩
  have other : ∀ t, ∃ s, s ≠ 0 ∧ s ≠ b ∧ s < n ∧ s ≠ t := by
    intro t
    by_cases h1 : 1 ≠ b ∧ 1 ≠ t
    · exact ⟨1, by omega, h1.1, by omega, h1.2⟩
    by_cases h2 : 2 ≠ b ∧ 2 ≠ t
    · exact ⟨2, by omega, h2.1, by omega, h2.2⟩
    · exact ⟨3, by omega, by omega, by omega, by omega⟩
  have mid : ∀ t, t ≠ 0 → t ≠ b → t < n → y t = c := by
    intro t h1 h2 h3
    obtain ⟨s, h4, h5, h6, h7⟩ := other t
    exact (key s t h4 h5 h6 h1 h2 h3 h7.symm).1
  obtain ⟨t, h1, h2, h3, -⟩ := other 0
  obtain ⟨s, h4, h5, h6, h7⟩ := other t
  have hsum : y 0 + y b = 2 * c := by linarith [(key t s h1 h2 h3 h4 h5 h6 h7).2, mid t h1 h2 h3]
  refine ⟨mid, hsum, ?_⟩
  by_contra hcon
  push Not at hcon
  have k := h.steps_both (t := 1) (s := b + 1) (by omega) (by omega) (by omega)
  rw [mid 1 (by omega) (by omega) (by omega), mid (b + 1) (by omega) (by omega) (by omega)] at k
  have hsub : ({0, b} : Finset ℕ) ⊆ range n := by intro i; simp; omega
  have hs := sum_le_sum_of_subset_of_nonneg (f := fun i => (y i - c) ^ 2) hsub fun _ _ _ => sq_nonneg _
  rw [sum_pair (by omega)] at hs
  have : 0 < (y 0 - y b) ^ 2 := by positivity [sub_ne_zero.2 hne]
  have e : y b = 2 * c - y 0 := by linarith
  rw [e] at this k hs
  nlinarith

/-! ## 3. Cyclic sequences with the four-point property -/

section Cyclic
variable {n : ℕ} [NeZero n]

/-- The sequence `x`, read from place `a` on. -/
def shift (x : Fin n → ℝ) (a : Fin n) (i : ℕ) : ℝ := x (a + Fin.ofNat n i)

lemma shift_fin (x : Fin n → ℝ) (a i : Fin n) : shift x a i = x (a + i) := by simp [shift]

lemma shift_succ (x : Fin n → ℝ) (a i : Fin n) : shift x a (i + 1) = x (a + i + 1) := by
  unfold shift
  congr 1
  ext
  simp [Fin.val_add, add_assoc]

lemma sum_shift (x : Fin n → ℝ) (a : Fin n) (c : ℝ) :
    ∑ i ∈ range n, (shift x a i - c) ^ 2 = ∑ i, (x i - c) ^ 2 := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => (shift x a i - c) ^ 2)]
  simp only [shift_fin]
  exact Equiv.sum_comp (Equiv.addLeft a) fun i => (x i - c) ^ 2

lemma sum_shift_steps (x : Fin n → ℝ) (a : Fin n) :
    ∑ i ∈ range n, (shift x a i - shift x a (i + 1)) ^ 2 = ∑ i, (x i - x (i + 1)) ^ 2 := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => (shift x a i - shift x a (i + 1)) ^ 2)]
  simp only [shift_fin, shift_succ]
  exact Equiv.sum_comp (Equiv.addLeft a) fun i => (x i - x (i + 1)) ^ 2

lemma FourPoint.shift {x : Fin n → ℝ} (h : FourPoint x) (a : Fin n) {i j k l : ℕ} (hij : i < j)
    (hjk : j < k) (hkl : k < l) (hl : l < n) :
    min (shift x a j) (shift x a l) ≤ max (shift x a i) (shift x a k) := by
  have hv : ∀ m, m < n → (a + Fin.ofNat n m).val = if a.val + m < n then a.val + m else a.val + m - n := by
    intro m hm
    have ha := a.isLt
    rw [Fin.val_add]
    simp only [Fin.ofNat_eq_cast, Fin.val_natCast, Nat.mod_eq_of_lt hm]
    split_ifs with h'
    · exact Nat.mod_eq_of_lt h'
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have vi := hv i (by omega)
  have vj := hv j (by omega)
  have vk := hv k (by omega)
  have vl := hv l (by omega)
  have ha := a.isLt
  unfold SquaredDiagonals.shift
  generalize a + Fin.ofNat n i = i' at *
  generalize a + Fin.ofNat n j = j' at *
  generalize a + Fin.ofNat n k = k' at *
  generalize a + Fin.ofNat n l = l' at *
  by_cases ci : a.val + l < n ∨ n ≤ a.val + i
  · exact (h i' j' k' l' (by rw [Fin.lt_def]; split_ifs at * <;> omega)
      (by rw [Fin.lt_def]; split_ifs at * <;> omega) (by rw [Fin.lt_def]; split_ifs at * <;> omega)).2
  by_cases cj : n ≤ a.val + j
  · have := (h j' k' l' i' (by rw [Fin.lt_def]; split_ifs at * <;> omega)
      (by rw [Fin.lt_def]; split_ifs at * <;> omega) (by rw [Fin.lt_def]; split_ifs at * <;> omega)).1
    rwa [max_comm] at this
  by_cases ck : n ≤ a.val + k
  · have := (h k' l' i' j' (by rw [Fin.lt_def]; split_ifs at * <;> omega)
      (by rw [Fin.lt_def]; split_ifs at * <;> omega) (by rw [Fin.lt_def]; split_ifs at * <;> omega)).2
    rwa [min_comm, max_comm] at this
  · have := (h l' i' j' k' (by rw [Fin.lt_def]; split_ifs at * <;> omega)
      (by rw [Fin.lt_def]; split_ifs at * <;> omega) (by rw [Fin.lt_def]; split_ifs at * <;> omega)).1
    rwa [min_comm] at this

/-- Read from the place of the minimum, the sequence goes up to the maximum and then down. -/
lemma FourPoint.upDown {x : Fin n → ℝ} (h : FourPoint x) {a b : Fin n} (ha : ∀ i, x a ≤ x i)
    (hb : ∀ i, x i ≤ x b) (hne : x a ≠ x b) : UpDown n (b - a).val (SquaredDiagonals.shift x a) := by
  have h0 : SquaredDiagonals.shift x a 0 = x a := by simp [SquaredDiagonals.shift]
  have hB : SquaredDiagonals.shift x a (b - a).val = x b := by rw [shift_fin]; congr 1; abel
  have hmin : ∀ i, x a ≤ SquaredDiagonals.shift x a i := fun i => ha _
  have hmax : ∀ i, SquaredDiagonals.shift x a i ≤ x b := fun i => hb _
  have hper : SquaredDiagonals.shift x a n = SquaredDiagonals.shift x a 0 := by
    simp [SquaredDiagonals.shift]
  have hlt := (b - a).isLt
  generalize (b - a).val = B at *
  refine ⟨?_, hlt, ?_, ?_, hper⟩
  · rcases Nat.eq_zero_or_pos B with h' | h'
    · rw [h', h0] at hB; exact absurd hB hne
    · exact h'
  · intro i hi
    rcases Nat.eq_zero_or_pos i with h' | h'
    · rw [h', h0]; exact hmin _
    rcases Nat.lt_or_ge (i + 1) B with h'' | h''
    · have := h.shift a h' (Nat.lt_succ_self i) h'' hlt
      rwa [hB, h0, min_eq_left (hmax _), max_eq_right (hmin _)] at this
    · rw [show i + 1 = B by omega, hB]; exact hmax _
  · intro i hi hi'
    rcases Nat.lt_or_ge (i + 1) n with h' | h'
    · rcases Nat.lt_or_ge B i with h'' | h''
      · have hB0 : 0 < B := by
          rcases Nat.eq_zero_or_pos B with h' | h'
          · rw [h', h0] at hB; exact absurd hB hne
          · exact h'
        have := h.shift a hB0 h'' (Nat.lt_succ_self i) h'
        rwa [hB, h0, min_eq_right (hmax _), max_eq_right (hmin _)] at this
      · rw [show i = B by omega, hB]; exact hmax _
    · rw [show i + 1 = n by omega, hper, h0]; exact hmin _

lemma exists_min_max (x : Fin n → ℝ) : ∃ a b, (∀ i, x a ≤ x i) ∧ ∀ i, x i ≤ x b :=
  ⟨_, _, (Finite.exists_min x).choose_spec, (Finite.exists_max x).choose_spec⟩

/-- **The inequality on a line.** -/
lemma FourPoint.le {x : Fin n → ℝ} (h : FourPoint x) (hn : 3 ≤ n) (c : ℝ) :
    ∑ i, (x i - x (i + 1)) ^ 2 ≤ 3 * ∑ i, (x i - c) ^ 2 := by
  obtain ⟨a, b, ha, hb⟩ := exists_min_max x
  by_cases hne : x a = x b
  · have hc : ∀ i, x i = x a := fun i => le_antisymm (hne ▸ hb i) (ha i)
    simp only [fun i => hc (i + 1), hc, sub_self]
    have : 0 ≤ ∑ i : Fin n, (x a - c) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    simpa using this
  · have := (h.upDown ha hb hne).le hn c
    rwa [sum_shift, sum_shift_steps] at this

/-- **Equality on a line.** -/
lemma FourPoint.eq_case {x : Fin n → ℝ} (h : FourPoint x) (hn : 4 ≤ n) (c : ℝ) (hx : ∃ i j, x i ≠ x j)
    (he : 3 * ∑ i, (x i - c) ^ 2 ≤ ∑ i, (x i - x (i + 1)) ^ 2) :
    ∃ a, (∀ j, j ≠ a → j ≠ a + 1 → x j = c) ∧ x a + x (a + 1) = 2 * c := by
  obtain ⟨a, b, ha, hb⟩ := exists_min_max x
  have hne : x a ≠ x b := by
    intro hab
    obtain ⟨i, j, hij⟩ := hx
    exact hij (le_antisymm ((hb i).trans (hab ▸ ha j)) ((hb j).trans (hab ▸ ha i)))
  have h0 : SquaredDiagonals.shift x a 0 = x a := by simp [SquaredDiagonals.shift]
  have hB : SquaredDiagonals.shift x a (b - a).val = x b := by rw [shift_fin]; congr 1; abel
  obtain ⟨h1, h2, h3⟩ := (h.upDown ha hb hne).eq_case hn c (by rwa [h0, hB])
    (by rwa [sum_shift, sum_shift_steps])
  rw [h0, hB] at h2
  have h1' : ∀ j, j ≠ a → j ≠ b → x j = c := by
    intro j hja hjb
    have := h1 (j - a).val (fun h => hja (sub_eq_zero.1 (Fin.ext h)))
      (fun h => hjb (sub_left_injective (Fin.ext h))) (j - a).isLt
    rw [shift_fin] at this
    rwa [show a + (j - a) = j by abel] at this
  have one : ((1 : Fin n) : ℕ) = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rcases h3 with h3 | h3
  · have e : b = a + 1 := by
      have : b - a = 1 := Fin.ext (by rw [h3, one])
      rw [← this]; abel
    subst e
    exact ⟨a, h1', h2⟩
  · have e : a = b + 1 := by
      have : (b - a) + 1 = 0 := Fin.ext (by rw [Fin.val_add, one, h3]; simp)
      have h' : b + 1 - a = 0 := by rw [← this]; abel
      exact (sub_eq_zero.1 h').symm
    subst e
    exact ⟨b, fun j hj hj' => h1' j hj' hj, by linarith⟩

/-- The flat sequence has equality. -/
lemma flat_eq {x : Fin n → ℝ} (hn : 3 ≤ n) {c : ℝ} {a : Fin n} (h : ∀ j, j ≠ a → j ≠ a + 1 → x j = c)
    (hs : x a + x (a + 1) = 2 * c) :
    ∑ i, (x i - x (i + 1)) ^ 2 = 3 * ∑ i, (x i - c) ^ 2 ∧ ∑ i, x i = n * c := by
  have one : ((1 : Fin n) : ℕ) = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have two : ((1 + 1 : Fin n) : ℕ) = 2 := by rw [Fin.val_add, one, Nat.mod_eq_of_lt (by omega)]
  have n1 : (1 : Fin n) ≠ 0 := fun h => by
    have := congrArg Fin.val h; rw [one, Fin.val_zero] at this; omega
  have n2 : (1 + 1 : Fin n) ≠ 0 := fun h => by
    have := congrArg Fin.val h; rw [two, Fin.val_zero] at this; omega
  have d1 : a ≠ a + 1 := fun h => n1 (by simpa using h.symm)
  have d2 : a + 1 + 1 ≠ a := fun h => n2 (by rw [add_assoc] at h; simpa using h)
  have d3 : a + 1 + 1 ≠ a + 1 := fun h => n1 (by simpa using h)
  have d4 : a - 1 ≠ a := fun h => n1 (by simpa using h)
  have d5 : a - 1 ≠ a + 1 := fun h => d2 (by rw [← h]; abel)
  have e1 : ∑ i, (x i - c) ^ 2 = (x a - c) ^ 2 + (x (a + 1) - c) ^ 2 := by
    rw [← sum_pair (f := fun i => (x i - c) ^ 2) d1]
    symm
    apply sum_subset (subset_univ _)
    intro j _ hj
    simp only [mem_insert, mem_singleton, not_or] at hj
    rw [h j hj.1 hj.2]; ring
  have e3 : ∑ i, (x i - c) = (x a - c) + (x (a + 1) - c) := by
    rw [← sum_pair (f := fun i => (x i - c)) d1]
    symm
    apply sum_subset (subset_univ _)
    intro j _ hj
    simp only [mem_insert, mem_singleton, not_or] at hj
    rw [h j hj.1 hj.2]; ring
  have e2 : ∑ i, (x i - x (i + 1)) ^ 2
      = (x (a - 1) - x (a - 1 + 1)) ^ 2 + ((x a - x (a + 1)) ^ 2 + (x (a + 1) - x (a + 1 + 1)) ^ 2) := by
    rw [← sum_pair (f := fun i => (x i - x (i + 1)) ^ 2) d1,
      ← sum_insert (f := fun i => (x i - x (i + 1)) ^ 2) (by simp [d4, d5])]
    symm
    apply sum_subset (subset_univ _)
    intro j _ hj
    simp only [mem_insert, mem_singleton, not_or] at hj
    rw [h j hj.2.1 hj.2.2, h (j + 1) (fun h => hj.1 (by rw [← h]; abel)) (fun h => hj.2.1 (by simpa using h))]
    ring
  rw [e2, e1, h _ d2 d3, h _ d4 d5, sub_add_cancel]
  constructor
  · have : x (a + 1) = 2 * c - x a := by linarith
    rw [this]; ring
  · rw [sum_sub_distrib] at e3
    simp at e3
    linarith

/-! ## 4. Sides, diagonals and all pairs -/

/-- All pairs `i < j` are the diagonals and the `n` sides. -/
lemma sum_pairs (hn : 3 ≤ n) (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i) :
    ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2), f p.1 p.2
      = ∑ p ∈ diagonals n, f p.1 p.2 + ∑ i, f i (i + 1) := by
  have hv : ∀ i : Fin n, ((i + 1 : Fin n) : ℕ) = if i.val + 1 < n then i.val + 1 else 0 := by
    intro i
    have := i.isLt
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [show i.val + 1 = n by omega, Nat.mod_self]
  have hsub : diagonals n ⊆ univ.filter (fun p : Fin n × Fin n => p.1 < p.2) := by
    intro p; simp only [diagonals, mem_filter]; tauto
  rw [← sum_sdiff hsub, add_comm]
  congr 1
  symm
  refine sum_nbij (fun i => if i < i + 1 then (i, i + 1) else (i + 1, i)) ?_ ?_ ?_ ?_
  · intro i _
    have h1 := hv i
    have := i.isLt
    simp only [diagonals, mem_sdiff, mem_filter, mem_univ, true_and]
    split_ifs with h
    · exact ⟨h, by tauto⟩
    · refine ⟨?_, by tauto⟩
      simp only [Fin.lt_def] at *
      split_ifs at * <;> omega
  · intro i _ j _ hij
    have h1 := hv i
    have h2 := hv j
    have := i.isLt
    have := j.isLt
    simp only [Fin.lt_def] at hij
    split_ifs at hij h1 h2 <;> simp only [Prod.mk.injEq, Fin.ext_iff] at hij <;>
      exact Fin.ext (by omega)
  · rintro ⟨i, j⟩ hij
    simp only [diagonals, coe_sdiff, coe_filter, mem_univ, true_and, Set.mem_sdiff, Set.mem_ofPred_eq,
      not_and, not_not] at hij
    obtain ⟨h1, h2⟩ := hij
    simp only [coe_univ, Set.image_univ, Set.mem_range]
    by_cases h : j = i + 1
    · exact ⟨i, by rw [if_pos (h ▸ h1), h]⟩
    · have h3 := by simpa using h2 h1 h
      exact ⟨j, by rw [← h3, if_neg (lt_asymm h1)]⟩
  · intro i _
    split_ifs
    · rfl
    · exact hf _ _

omit [NeZero n] in
lemma sum_sum_eq (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, f i j = 2 * ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2), f p.1 p.2
      + ∑ i, f i i := by
  have h1 : ∑ i, f i i = ∑ i, ∑ j, if i = j then f i j else 0 := by simp
  have h2 : ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2), f p.1 p.2
      = ∑ i, ∑ j, if i < j then f i j else 0 := by rw [sum_filter, Fintype.sum_prod_type]
  have h3 : ∑ i, ∑ j, (if i < j then f i j else 0) = ∑ i, ∑ j, if j < i then f i j else 0 := by
    rw [sum_comm]; simp only [hf]
  rw [two_mul, h2]
  nth_rewrite 2 [h3]
  rw [h1, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.ne', h.not_gt]

/-- There are `n (n - 3) / 2` diagonals. -/
lemma card_diagonals (hn : 3 ≤ n) : ((diagonals n).card : ℝ) = n * (n - 3) / 2 := by
  have h1 := sum_pairs hn (fun _ _ => 1) fun _ _ => rfl
  have h2 := sum_sum_eq (n := n) (fun _ _ => 1) fun _ _ => rfl
  simp at h1 h2
  nlinarith

/-- The sum over all pairs is `n` times the sum of the squared deviations from the mean. -/
lemma pairs_mean (x : Fin n → ℝ) :
    ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2), (x p.1 - x p.2) ^ 2
      = n * ∑ i, (x i - (∑ j, x j) / n) ^ 2 := by
  have h2 := sum_sum_eq (fun i j => (x i - x j) ^ 2) fun i j => by ring
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have e : ∀ c : ℝ, ∑ i, (x i - c) ^ 2 = ∑ i, x i ^ 2 - 2 * c * ∑ i, x i + n * c ^ 2 := by
    intro c
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    congr 2
    exact sum_congr rfl fun i _ => by ring
  have e3 : ∑ i, ∑ j, (x i - x j) ^ 2 = 2 * n * ∑ i, x i ^ 2 - 2 * (∑ i, x i) ^ 2 := by
    rw [sum_comm]
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, add_zero] at h2
  rw [e3] at h2
  rw [e]
  field_simp
  linarith

lemma dist_sq (A B : Plane) : dist A B ^ 2 = (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Real.dist_eq, sq_abs]

/-- The sum of the squared sides. -/
def sideSum (P : Fin n → Plane) : ℝ := ∑ i, dist (P i) (P (i + 1)) ^ 2

/-- The sum of the squared distances of all pairs of vertices. -/
def pairSum (P : Fin n → Plane) : ℝ :=
  ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2), dist (P p.1) (P p.2) ^ 2

/-- `3 ∑ (x i - mean)² - ∑ (x i - x (i+1))²` for the projection of the polygon with the numbers `u, v`. -/
def defect (P : Fin n → Plane) (u v : ℝ) : ℝ :=
  3 * ∑ i, (proj u v (P i) - (∑ j, proj u v (P j)) / n) ^ 2
    - ∑ i, (proj u v (P i) - proj u v (P (i + 1))) ^ 2

lemma defect_add (P : Fin n → Plane) : defect P 1 0 + defect P 0 1 = 3 / n * pairSum P - sideSum P := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have h0 := pairs_mean fun i => P i 0
  have h1 := pairs_mean fun i => P i 1
  have : pairSum P = n * ∑ i, (P i 0 - (∑ j, P j 0) / n) ^ 2 + n * ∑ i, (P i 1 - (∑ j, P j 1) / n) ^ 2 := by
    rw [← h0, ← h1, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => dist_sq _ _
  rw [this]
  have : sideSum P = ∑ i, (P i 0 - P (i + 1) 0) ^ 2 + ∑ i, (P i 1 - P (i + 1) 1) ^ 2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => dist_sq _ _
  rw [this]
  simp only [defect, proj, one_mul, zero_mul, add_zero, zero_add]
  rw [← mul_add, ← mul_assoc, div_mul_cancel₀ _ hn]
  ring

lemma defect_nonneg {P : Fin n → Plane} (h : ConvexPolygon P) (hn : 3 ≤ n) (u v : ℝ) : 0 ≤ defect P u v :=
  sub_nonneg.2 ((h.fourPoint u v).le hn _)

/-- The defect is a quadratic form in `u, v`. -/
lemma defect_form (P : Fin n → Plane) : ∃ β, ∀ u v,
    defect P u v = u ^ 2 * defect P 1 0 + v ^ 2 * defect P 0 1 + u * v * β := by
  refine ⟨6 * ∑ i, (P i 0 - (∑ j, P j 0) / n) * (P i 1 - (∑ j, P j 1) / n)
    - 2 * ∑ i, (P i 0 - P (i + 1) 0) * (P i 1 - P (i + 1) 1), fun u v => ?_⟩
  have e : (∑ j, proj u v (P j)) / n = u * ((∑ j, P j 0) / n) + v * ((∑ j, P j 1) / n) := by
    simp only [proj, sum_add_distrib, ← mul_sum]; ring
  simp only [defect, e]
  simp only [proj, one_mul, zero_mul, add_zero, zero_add]
  generalize (∑ j, P j 0) / (n : ℝ) = c
  generalize (∑ j, P j 1) / (n : ℝ) = d
  simp only [mul_sub, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- **All pairs.** For a convex polygon with `n ≥ 3` vertices, the sum of the squared distances of all pairs
of vertices is at least `n / 3` times the sum of the squared sides. -/
theorem pairs_ge {P : Fin n → Plane} (h : ConvexPolygon P) (hn : 3 ≤ n) :
    (n : ℝ) / 3 * ∑ i, dist (P i) (P (i + 1)) ^ 2
      ≤ ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2), dist (P p.1) (P p.2) ^ 2 := by
  have h1 := defect_add P
  have h2 := defect_nonneg h hn 1 0
  have h3 := defect_nonneg h hn 0 1
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  change (n : ℝ) / 3 * sideSum P ≤ pairSum P
  have : 0 ≤ 3 / (n : ℝ) * pairSum P - sideSum P := by linarith
  have := mul_nonneg hn'.le this
  have e : (n : ℝ) * (3 / n * pairSum P - sideSum P) = 3 * pairSum P - n * sideSum P := by
    field_simp
  rw [e] at this
  linarith

/-- The means in terms of the defects. -/
lemma mean_eq (P : Fin n → Plane) (hn : 4 ≤ n) :
    meanSqDiagonal P - 2 / 3 * meanSqSide P = 2 / (3 * (n - 3)) * (defect P 1 0 + defect P 0 1) := by
  have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have a1 : (n : ℝ) ≠ 0 := by linarith
  have a2 : (n : ℝ) - 3 ≠ 0 := by linarith
  have h := sum_pairs (by omega) (fun i j => dist (P i) (P j) ^ 2) fun i j => by rw [dist_comm]
  have hs : meanSqSide P = sideSum P / n := rfl
  have hd : meanSqDiagonal P = (pairSum P - sideSum P) / (n * (n - 3) / 2) := by
    rw [meanSqDiagonal, card_diagonals (by omega)]
    congr 1
    exact eq_sub_of_add_eq h.symm
  rw [hs, hd, defect_add]
  field_simp
  ring

/-- **The inequality.** For `n ≥ 4` and every convex polygon, the mean squared diagonal is at least
two thirds of the mean squared side. -/
theorem two_thirds_le {P : Fin n → Plane} (h : ConvexPolygon P) (hn : 4 ≤ n) :
    2 / 3 * meanSqSide P ≤ meanSqDiagonal P := by
  have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := mean_eq P hn
  have h2 := defect_nonneg h (by omega) 1 0
  have h3 := defect_nonneg h (by omega) 0 1
  have : 0 ≤ 2 / (3 * ((n : ℝ) - 3)) * (defect P 1 0 + defect P 0 1) :=
    mul_nonneg (div_nonneg (by norm_num) (by linarith)) (by linarith)
  linarith

/-! ## 5. Equality -/

/-- Finitely many vectors: some direction is orthogonal to none of them, except to the zero vectors. -/
lemma exists_direction {ι : Type*} [Finite ι] (a b : ι → ℝ) :
    ∃ s : ℝ, ∀ i, a i + s * b i = 0 → a i = 0 ∧ b i = 0 := by
  obtain ⟨s, hs⟩ := (Set.finite_range fun i => -a i / b i).exists_notMem
  refine ⟨s, fun i hi => ?_⟩
  by_cases hb : b i = 0
  · rw [hb] at hi; exact ⟨by linarith, hb⟩
  · exact absurd ⟨i, by dsimp only; rw [div_eq_iff hb]; linarith⟩ hs

/-- **Equality.** For `n ≥ 4` and a convex polygon whose vertices are not all the same point, equality holds
exactly if two neighbours are the ends of a segment and all other vertices are its midpoint. -/
theorem eq_iff {P : Fin n → Plane} (h : ConvexPolygon P) (hn : 4 ≤ n) (hP : ∃ i j, P i ≠ P j) :
    meanSqDiagonal P = 2 / 3 * meanSqSide P
      ↔ ∃ a, ∀ j, j ≠ a → j ≠ a + 1 → P j = midpoint ℝ (P a) (P (a + 1)) := by
  have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hm := mean_eq P hn
  have h2 := defect_nonneg h (by omega) 1 0
  have h3 := defect_nonneg h (by omega) 0 1
  have hpos : 0 < 2 / (3 * ((n : ℝ) - 3)) := div_pos (by norm_num) (by linarith)
  constructor
  · intro he
    have h0 : defect P 1 0 + defect P 0 1 = 0 := by
      have : 2 / (3 * ((n : ℝ) - 3)) * (defect P 1 0 + defect P 0 1) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hpos.ne'
    have d1 : defect P 1 0 = 0 := by linarith
    have d2 : defect P 0 1 = 0 := by linarith
    obtain ⟨β, hβ⟩ := defect_form P
    have b1 := hβ 1 1 ▸ defect_nonneg h (by omega) 1 1
    have b2 := hβ 1 (-1) ▸ defect_nonneg h (by omega) 1 (-1)
    have d : ∀ u v, defect P u v = 0 := by
      intro u v
      have : β = 0 := by rw [d1, d2] at b1 b2; linarith
      rw [hβ, d1, d2, this]; ring
    obtain ⟨s, hs⟩ := exists_direction
      (fun t : Fin n × Fin n × Fin n => P t.1 0 + P t.2.1 0 - 2 * P t.2.2 0)
      (fun t : Fin n × Fin n × Fin n => P t.1 1 + P t.2.1 1 - 2 * P t.2.2 1)
    have hs' : ∀ i j k, proj 1 s (P i) + proj 1 s (P j) = 2 * proj 1 s (P k) →
        P k = midpoint ℝ (P i) (P j) := by
      intro i j k hijk
      have := hs (i, j, k) (by simp only [proj] at hijk ⊢; linarith)
      simp only at this
      ext c
      fin_cases c
      · simp [midpoint_eq_smul_add]; linarith [this.1]
      · simp [midpoint_eq_smul_add]; linarith [this.2]
    have hinj : ∀ i k, proj 1 s (P i) = proj 1 s (P k) → P i = P k := by
      intro i k hik
      have := hs' i i k (by linarith)
      rw [this]; simp
    obtain ⟨i, j, hij⟩ := hP
    obtain ⟨a, ha, ha'⟩ := (h.fourPoint 1 s).eq_case hn _ ⟨i, j, fun h => hij (hinj i j h)⟩
      (sub_nonpos.1 (d 1 s).le)
    exact ⟨a, fun j hj hj' => hs' _ _ _ (by rw [ha j hj hj']; exact ha')⟩
  · rintro ⟨a, ha⟩
    have hz : ∀ u v, defect P u v = 0 := by
      intro u v
      have hc : ∀ j, j ≠ a → j ≠ a + 1 →
          proj u v (P j) = (proj u v (P a) + proj u v (P (a + 1))) / 2 := by
        intro j hj hj'
        rw [ha j hj hj']
        simp [proj, midpoint_eq_smul_add]; ring
      obtain ⟨e1, e2⟩ := flat_eq (x := fun i => proj u v (P i)) (by omega) hc (by ring)
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      rw [defect, e2, mul_div_cancel_left₀ _ hn0]
      linarith
    rw [hz, hz] at hm
    linarith

/-- **Equality for all pairs.** For `n ≥ 4`, equality in `pairs_ge` holds for the same polygons as in `eq_iff`. -/
theorem pairs_eq_iff {P : Fin n → Plane} (h : ConvexPolygon P) (hn : 4 ≤ n) (hP : ∃ i j, P i ≠ P j) :
    ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2), dist (P p.1) (P p.2) ^ 2
        = (n : ℝ) / 3 * ∑ i, dist (P i) (P (i + 1)) ^ 2
      ↔ ∃ a, ∀ j, j ≠ a → j ≠ a + 1 → P j = midpoint ℝ (P a) (P (a + 1)) := by
  rw [← eq_iff h hn hP]
  change pairSum P = (n : ℝ) / 3 * sideSum P ↔ _
  have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have a1 : (n : ℝ) ≠ 0 := by linarith
  have a2 : (n : ℝ) - 3 ≠ 0 := by linarith
  have m := mean_eq P hn
  rw [defect_add] at m
  have e : meanSqDiagonal P - 2 / 3 * meanSqSide P
      = 2 / (n * (n - 3)) * (pairSum P - n / 3 * sideSum P) := by
    rw [m]; field_simp
  have hc : (2 / (n * (n - 3)) : ℝ) ≠ 0 := by positivity
  constructor
  · intro k
    rw [k, sub_self, mul_zero] at e
    linarith
  · intro k
    rw [k, sub_self] at e
    have := (mul_eq_zero.1 e.symm).resolve_left hc
    linarith

/-- **Strictly convex polygons** never have equality. -/
theorem two_thirds_lt {P : Fin n → Plane} (h : StrictlyConvexPolygon P) (hn : 4 ≤ n) :
    2 / 3 * meanSqSide P < meanSqDiagonal P := by
  have hne : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k → orient (P i) (P j) (P k) ≠ 0 := by
    have e1 : ∀ A B C : Plane, orient A B C = - orient B A C := by intros; unfold orient; ring
    have e2 : ∀ A B C : Plane, orient A B C = - orient A C B := by intros; unfold orient; ring
    intro i j k h1 h2 h3
    rcases lt_or_gt_of_ne h1 with a | a <;> rcases lt_or_gt_of_ne h2 with b | b <;>
      rcases lt_or_gt_of_ne h3 with c | c
    · exact (h i j k a b).ne'
    · exact absurd (a.trans b) c.not_gt
    · rw [e2]; exact neg_ne_zero.2 (h i k j c b).ne'
    · rw [e2, e1, neg_neg]; exact (h k i j c a).ne'
    · rw [e1]; exact neg_ne_zero.2 (h j i k a c).ne'
    · rw [e1, e2, neg_neg]; exact (h j k i b c).ne'
    · exact absurd (b.trans a) c.not_gt
    · rw [e1, e2, e1, neg_neg]; exact neg_ne_zero.2 (h k j i b a).ne'
  have hc : ConvexPolygon P := subset_closure h
  refine lt_of_le_of_ne (two_thirds_le hc hn) fun he => ?_
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let i3 : Fin n := ⟨3, by omega⟩
  have hP : ∃ i j, P i ≠ P j := by
    refine ⟨i0, i1, fun h' => hne i0 i1 i2 (by simp [i0, i1]) (by simp [i1, i2]) (by simp [i0, i2]) ?_⟩
    rw [h']; unfold orient; ring
  obtain ⟨a, ha⟩ := (eq_iff hc hn hP).1 he.symm
  obtain ⟨j, j1, j2⟩ : ∃ j : Fin n, j ≠ a ∧ j ≠ a + 1 := by
    by_contra hcon
    push Not at hcon
    have a0 := hcon i0
    have a1 := hcon i1
    have a2 := hcon i2
    simp only [Fin.ext_iff, i0, i1, i2, ne_eq] at a0 a1 a2
    omega
  have hj := ha j j1 j2
  have h01 : a ≠ a + 1 := by
    intro h'
    have h1 : (1 : Fin n) = 0 := by simpa using h'.symm
    have := congrArg Fin.val h1
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega), Fin.val_zero] at this
    omega
  refine hne a (a + 1) j h01 (Ne.symm j2) (Ne.symm j1) ?_
  rw [hj]
  simp [orient, midpoint_eq_smul_add]
  ring

/-! ## 6. The flat polygon is a limit of strictly convex ones, and 2/3 is the best constant -/

omit [NeZero n] in
/-- The polygon `A, M, …, M, B` with `M` the midpoint of `A B`. -/
def flat (n : ℕ) (A B : Plane) (i : Fin n) : Plane :=
  if i.val = 0 then A else if i.val + 1 = n then B else midpoint ℝ A B

omit [NeZero n] in
/-- The places of the vertices of a slightly bent polygon on the segment from -1 to 1. -/
def place (n : ℕ) (e : ℝ) (i : Fin n) : ℝ :=
  if i.val = 0 then -1 else if i.val + 1 = n then 1 else e * i.val

omit [NeZero n] in
/-- The vertices are put on a flat parabola through `A` and `B`. -/
def bent (n : ℕ) (A B : Plane) (e : ℝ) (i : Fin n) : Plane :=
  !₂[(A 0 + B 0) / 2 + place n e i * ((B 0 - A 0) / 2) - e * (place n e i ^ 2 - 1) * ((B 1 - A 1) / 2),
    (A 1 + B 1) / 2 + place n e i * ((B 1 - A 1) / 2) + e * (place n e i ^ 2 - 1) * ((B 0 - A 0) / 2)]

omit [NeZero n] in
lemma place_lt {e : ℝ} (he : 0 < e) (he' : e * n < 1) {i j : Fin n} (hij : i < j) :
    place n e i < place n e j := by
  have hj := j.isLt
  have hij' : i.val < j.val := hij
  have hjn : e * j.val < 1 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hj.le) he.le) he'
  have hin : e * i.val < e * j.val := mul_lt_mul_of_pos_left (by exact_mod_cast hij') he
  have hi0 : 0 ≤ e * i.val := by positivity
  unfold place
  split_ifs <;> first | omega | linarith

omit [NeZero n] in
lemma bent_strictlyConvex {A B : Plane} (hAB : A ≠ B) {e : ℝ} (he : 0 < e) (he' : e * n < 1) :
    StrictlyConvexPolygon (bent n A B e) := by
  intro i j k hij hjk
  have h1 := sub_pos.2 (place_lt he he' hij)
  have h2 := sub_pos.2 (place_lt he he' hjk)
  have h3 := sub_pos.2 (place_lt he he' (hij.trans hjk))
  have hd : 0 < (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 := by
    rw [← dist_sq]; exact pow_pos (dist_pos.2 hAB.symm) 2
  have : orient (bent n A B e i) (bent n A B e j) (bent n A B e k)
      = e * ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) / 4 * ((place n e j - place n e i)
        * (place n e k - place n e j) * (place n e k - place n e i)) := by
    simp only [orient, bent, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [this]
  positivity

omit [NeZero n] in
lemma tendsto_bent (A B : Plane) :
    Filter.Tendsto (bent n A B) (𝓝[>] 0) (𝓝 (flat n A B)) := by
  have hc : Continuous (bent n A B) := by
    refine continuous_pi fun i => ?_
    have hp : Continuous fun e => place n e i := by unfold place; split_ifs <;> fun_prop
    unfold bent
    fun_prop
  have h0 : bent n A B 0 = flat n A B := by
    funext i
    ext c
    unfold bent flat place
    fin_cases c <;> split_ifs <;> simp [midpoint_eq_smul_add] <;> ring
  rw [← h0]
  exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds

lemma eventually_strict {A B : Plane} (hAB : A ≠ B) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), StrictlyConvexPolygon (bent n A B e) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / n by positivity)] with e he
  exact bent_strictlyConvex hAB he.1 ((lt_div_iff₀ hn).1 he.2)

theorem flat_convex {A B : Plane} (hAB : A ≠ B) : ConvexPolygon (flat n A B) :=
  mem_closure_of_tendsto (tendsto_bent A B) (eventually_strict hAB)

/-- The numbering may begin at any vertex. -/
lemma StrictlyConvexPolygon.rotate {P : Fin n → Plane} (h : StrictlyConvexPolygon P) (hn : 3 ≤ n) :
    StrictlyConvexPolygon fun i => P (i + 1) := by
  have hv : ∀ i : Fin n, ((i + 1 : Fin n) : ℕ) = if i.val + 1 < n then i.val + 1 else 0 := by
    intro i
    have := i.isLt
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [show i.val + 1 = n by omega, Nat.mod_self]
  intro i j k hij hjk
  have vi := hv i
  have vj := hv j
  have vk := hv k
  have := k.isLt
  simp only [Fin.lt_def] at hij hjk
  by_cases hk : k.val + 1 < n
  · exact h _ _ _ (by rw [Fin.lt_def]; split_ifs at * <;> omega)
      (by rw [Fin.lt_def]; split_ifs at * <;> omega)
  · have := h (k + 1) (i + 1) (j + 1) (by rw [Fin.lt_def]; split_ifs at * <;> omega)
      (by rw [Fin.lt_def]; split_ifs at * <;> omega)
    have e : ∀ A B C : Plane, orient A B C = orient C A B := by intros; unfold orient; ring
    dsimp only
    rwa [e]

lemma ConvexPolygon.rotate {P : Fin n → Plane} (h : ConvexPolygon P) (hn : 3 ≤ n) (c : Fin n) :
    ConvexPolygon fun i => P (i + c) := by
  have one : ∀ {Q : Fin n → Plane}, ConvexPolygon Q → ConvexPolygon fun i => Q (i + 1) := by
    intro Q hQ
    have hc : Continuous fun (R : Fin n → Plane) (i : Fin n) => R (i + 1) := by fun_prop
    exact map_mem_closure hc hQ fun R hR => StrictlyConvexPolygon.rotate hR hn
  have all : ∀ m : ℕ, ConvexPolygon fun i => P (i + Fin.ofNat n m) := by
    intro m
    induction m with
    | zero => simpa using h
    | succ m ih =>
      have := one ih
      convert this using 3 with i
      ext
      simp only [Fin.val_add, Fin.ofNat_eq_cast, Fin.val_natCast, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod]
      congr 1; omega
  simpa using all c.val

/-- Every polygon of the shape in `eq_iff` is convex. -/
theorem convex_of_flat {P : Fin n → Plane} (hn : 3 ≤ n) {a : Fin n} (hne : P a ≠ P (a + 1))
    (h : ∀ j, j ≠ a → j ≠ a + 1 → P j = midpoint ℝ (P a) (P (a + 1))) : ConvexPolygon P := by
  have hf := (flat_convex (n := n) hne.symm).rotate hn (-(a + 1))
  convert hf using 1
  funext j
  have h0 : (j + -(a + 1)).val = 0 ↔ j = a + 1 := by
    rw [← Fin.val_zero n, ← Fin.ext_iff, ← sub_eq_add_neg, sub_eq_zero]
  have h1 : (j + -(a + 1)).val + 1 = n ↔ j = a := by
    have e : j + -(a + 1) + 1 = j - a := by abel
    have hv := congrArg Fin.val e
    have hlt := (j + -(a + 1)).isLt
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)] at hv
    rw [← sub_eq_zero (a := j), Fin.ext_iff, ← hv, Fin.val_zero]
    constructor
    · intro h'; rw [h', Nat.mod_self]
    · intro h'
      by_contra hc
      rw [Nat.mod_eq_of_lt (lt_of_le_of_ne hlt hc)] at h'
      exact Nat.succ_ne_zero _ h'
  simp only [flat, h0, h1]
  split_ifs with c1 c2
  · rw [c1]
  · rw [c2]
  · rw [h j c2 c1, midpoint_comm]

lemma meanSqSide_pos {P : Fin n → Plane} (hP : ∃ i j, P i ≠ P j) : 0 < meanSqSide P := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  refine div_pos (lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) fun h0 => ?_) hn
  have hs : ∀ i, P (i + 1) = P i := by
    intro i
    have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (dist (P i) (P (i + 1)))).1 h0.symm i (mem_univ _)
    exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)).symm
  have hall : ∀ m : ℕ, P (Fin.ofNat n m) = P 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← ih, ← hs (Fin.ofNat n m)]
      congr 1
      ext
      simp [Fin.val_add]
  obtain ⟨i, j, hij⟩ := hP
  apply hij
  have hi := hall i.val
  have hj := hall j.val
  simp only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self] at hi hj
  rw [hi, hj]

lemma flat_ratio (hn : 4 ≤ n) {A B : Plane} (hAB : A ≠ B) :
    (∃ i j, flat n A B i ≠ flat n A B j) ∧ meanSqDiagonal (flat n A B) / meanSqSide (flat n A B) = 2 / 3 := by
  let l : Fin n := ⟨n - 1, by omega⟩
  have hl : l + 1 = 0 := by
    ext
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)]
    simp [l, show n - 1 + 1 = n by omega]
  have f0 : flat n A B 0 = A := by simp [flat]
  have fl : flat n A B l = B := by
    simp only [flat, l]; rw [if_neg (by omega), if_pos (by omega)]
  have hP : ∃ i j, flat n A B i ≠ flat n A B j := ⟨0, l, by rw [f0, fl]; exact hAB⟩
  refine ⟨hP, ?_⟩
  rw [div_eq_iff (meanSqSide_pos hP).ne']
  refine (eq_iff (flat_convex hAB) hn hP).2 ⟨l, fun j h1 h2 => ?_⟩
  rw [hl] at h2 ⊢
  rw [f0, fl, midpoint_comm]
  have h1' : j.val + 1 ≠ n := fun h => h1 (Fin.ext (by simp only [l]; omega))
  have h2' : j.val ≠ 0 := fun h => h2 (Fin.ext (by rw [h, Fin.val_zero]))
  simp [flat, h1', h2']

/-- **The minimum.** For every `n ≥ 4`, the number `2/3` is the least value of (mean squared diagonal) divided
by (mean squared side) for convex polygons in the wide sense, not all vertices at one point. -/
theorem isLeast_ratio (hn : 4 ≤ n) :
    IsLeast {r : ℝ | ∃ P : Fin n → Plane, ConvexPolygon P ∧ (∃ i j, P i ≠ P j) ∧
      r = meanSqDiagonal P / meanSqSide P} (2 / 3) := by
  constructor
  · have hAB : (!₂[0, 0] : Plane) ≠ !₂[1, 0] := fun h => by simpa using congrFun (congrArg (⇑) h) 0
    exact ⟨_, flat_convex hAB, (flat_ratio hn hAB).1, (flat_ratio hn hAB).2.symm⟩
  · rintro r ⟨P, hc, hP, rfl⟩
    exact (le_div_iff₀ (meanSqSide_pos hP)).2 (two_thirds_le hc hn)

/-- **The infimum.** For strictly convex polygons with `n ≥ 4` vertices, `2/3` is the greatest lower bound
of the same quotient. (By `two_thirds_lt` it is not attained.) -/
theorem isGLB_ratio (hn : 4 ≤ n) :
    IsGLB {r : ℝ | ∃ P : Fin n → Plane, StrictlyConvexPolygon P ∧ r = meanSqDiagonal P / meanSqSide P}
      (2 / 3) := by
  have hAB : (!₂[0, 0] : Plane) ≠ !₂[1, 0] := fun h => by simpa using congrFun (congrArg (⇑) h) 0
  constructor
  · rintro r ⟨P, hs, rfl⟩
    have h0 : 0 ≤ meanSqSide P := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    have hlt := two_thirds_lt hs hn
    rcases h0.eq_or_lt with h | h
    · exfalso
      by_cases hP : ∃ i j, P i ≠ P j
      · exact (meanSqSide_pos hP).ne h
      · push Not at hP
        have : meanSqDiagonal P = 0 := by
          simp only [meanSqDiagonal, fun i => hP i 0, dist_self]; simp
        linarith
    · exact (le_div_iff₀ h).2 hlt.le
  · intro b hb
    have hpos := meanSqSide_pos (flat_ratio (n := n) hn hAB).1
    have hcont : Filter.Tendsto (fun P : Fin n → Plane => meanSqDiagonal P / meanSqSide P)
        (𝓝 (flat n !₂[0, 0] !₂[1, 0])) (𝓝 (2 / 3)) := by
      rw [← (flat_ratio (n := n) hn hAB).2]
      have c1 : Continuous fun P : Fin n → Plane => meanSqDiagonal P := by
        unfold meanSqDiagonal; fun_prop
      have c2 : Continuous fun P : Fin n → Plane => meanSqSide P := by unfold meanSqSide; fun_prop
      exact (c1.tendsto _).div (c2.tendsto _) hpos.ne'
    refine ge_of_tendsto (hcont.comp (tendsto_bent (n := n) _ _)) ?_
    filter_upwards [eventually_strict (n := n) hAB] with e he
    exact hb ⟨_, he, rfl⟩

end Cyclic

end SquaredDiagonals

#print axioms SquaredDiagonals.two_thirds_le
#print axioms SquaredDiagonals.pairs_ge
#print axioms SquaredDiagonals.eq_iff
#print axioms SquaredDiagonals.pairs_eq_iff
#print axioms SquaredDiagonals.convex_of_flat
#print axioms SquaredDiagonals.two_thirds_lt
#print axioms SquaredDiagonals.isLeast_ratio
#print axioms SquaredDiagonals.isGLB_ratio
