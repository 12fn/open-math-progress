import Mathlib

/-!
# The diameter of the lifted TASEP

`N` particles sit on a ring of `L` sites, one of them is active. In a step the active particle advances if the next
site is free; otherwise the particle on the next site becomes active. Then, in a pullback move, the pointer goes back
to the preceding particle. X. Zhang and W. Krauth (J. Stat. Phys. 191 (2024) 103, Conjecture 1) conjectured that
the largest distance between two states is `N (L - N) + 2 N - 3`, and that exactly one ordered pair `(A, B)` has
this distance, up to translations. Zixuan He (Zenodo 10.5281/zenodo.24701785) showed that this fails for `N = 1` and
`N = 2` and that it holds for `N = L - 1 ≥ 3`.

* Section 1: the model on the ring `ZMod L`, the states `A` and `B`, and the statement `Conjecture1 N L`.
* Sections 2 to 6: positions `w : ℤ → ℤ` of labelled particles on the unrolled ring, and the paths of the paper.
  `upper` is the upper bound for labelled particles.
* Sections 7 and 8: the steps on the ring are the steps of the labelled particles, and every state has labels.
* Section 10: the lower bound `lower_AB` (Lemma 3 of X. Zhang and W. Krauth, here for `N ≥ 2`).
* Section 11: `conjecture1`, the theorem for all `3 ≤ N < L`.
-/

set_option autoImplicit false
namespace LiftedTasep

/-! ## 1. The model and the statement -/

/-- Occupied sites of the ring `ZMod L` and the site of the active particle. -/
@[ext] structure State (L : ℕ) where
  sites : Set (ZMod L)
  ptr : ZMod L

/-- `N` particles, one of them active. -/
def Valid (N : ℕ) {L : ℕ} (s : State L) : Prop := s.sites.ncard = N ∧ s.ptr ∈ s.sites

open Classical in
/-- First part of a step. If the next site is free, the active particle advances. If it is occupied,
nothing moves. In both cases the active particle is then the one on the next site. -/
noncomputable def State.advance {L : ℕ} (s : State L) : State L :=
  ⟨if s.ptr + 1 ∈ s.sites then s.sites else insert (s.ptr + 1) (s.sites \ {s.ptr}), s.ptr + 1⟩

/-- `q` is the first occupied site behind `p`. -/
def Precedes {L : ℕ} (S : Set (ZMod L)) (q p : ZMod L) : Prop :=
  q ∈ S ∧ ∃ k : ℕ, 1 ≤ k ∧ q + k = p ∧ ∀ j : ℕ, 1 ≤ j → j < k → q + j ∉ S

/-- One step: forward move or pullback move. -/
def Step {L : ℕ} (s t : State L) : Prop :=
  t = s.advance ∨ t.sites = s.advance.sites ∧ Precedes t.sites t.ptr s.advance.ptr

/-- Paths with `n` steps. -/
inductive Path {L : ℕ} (s : State L) : ℕ → State L → Prop
  | refl : Path s 0 s
  | step {n t u} : Path s n t → Step t u → Path s (n + 1) u

/-- `d` is the least number of steps from `s` to `t`. -/
def IsDist {L : ℕ} (s t : State L) (d : ℕ) : Prop := IsLeast {n | Path s n t} d

def State.shift {L : ℕ} (c : ZMod L) (s : State L) : State L := ⟨(· + c) '' s.sites, s.ptr + c⟩

/-- Particles on `1, ..., N`, pointer on site `1`. -/
def A (N L : ℕ) : State L := ⟨(fun i : ℕ => (i : ZMod L)) '' Set.Icc 1 N, 1⟩

/-- Particles on `L - N + 1, ..., L`, pointer on site `L - 1`. -/
def B (N L : ℕ) : State L :=
  ⟨(fun i : ℕ => (i : ZMod L)) '' Set.Icc (L - N + 1) L, ((L - 1 : ℕ) : ZMod L)⟩

/-- Conjecture 1 of Zhang and Krauth for `N` particles on `L` sites: all distances are finite, the largest
one is `N (L - N) + 2 N - 3`, and exactly the translates of `(A, B)` have this distance. -/
def Conjecture1 (N L : ℕ) : Prop :=
  (∀ X Y : State L, Valid N X → Valid N Y → ∃ d, IsDist X Y d) ∧
  IsGreatest {d | ∃ X Y : State L, Valid N X ∧ Valid N Y ∧ IsDist X Y d} (N * (L - N) + 2 * N - 3) ∧
  ∀ X Y : State L, Valid N X → Valid N Y →
    (IsDist X Y (N * (L - N) + 2 * N - 3) ↔ ∃ c, X = (A N L).shift c ∧ Y = (B N L).shift c)

section labels

/-! ## 2. Labelled particles, sweeps and climbs -/

/-- Positions `w i` of the labels `i`. -/
structure Cfg (N L : ℤ) (w : ℤ → ℤ) : Prop where
  lt : ∀ i, w i < w (i + 1)
  per : ∀ i, w (i + N) = w i + L

/-- The particle `a` advances by one site. -/
def bump (N : ℤ) (w : ℤ → ℤ) (a : ℤ) : ℤ → ℤ := fun j => if N ∣ j - a then w j + 1 else w j

/-- `Run N w a w' a' P`: a path with `P` passes from `w`, pointer on `a`, to `w'`, pointer on `a'`. -/
inductive Run (N : ℤ) : (ℤ → ℤ) → ℤ → (ℤ → ℤ) → ℤ → ℤ → Prop
  | refl (w a) : Run N w a w a 0
  | adv {w a w' a' P} : Run N w a w' a' P → w' a' + 1 < w' (a' + 1) → Run N w a (bump N w' a') a' P
  | pull {w a w' a' P} : Run N w a w' a' P → w' a' + 1 < w' (a' + 1) →
      Run N w a (bump N w' a') (a' - 1) P
  | pass {w a w' a' P} : Run N w a w' a' P → w' (a' + 1) = w' a' + 1 → Run N w a w' (a' + 1) (P + 1)
  | wrap {w a w' a' P} (k : ℤ) : Run N w a w' a' P → Run N w a w' (a' + k * N) P

variable {N L : ℤ}

lemma nd {d : ℤ} (h1 : 0 < d) (h2 : d < N) : ¬ N ∣ d :=
  fun h => absurd (Int.le_of_dvd h1 h) (by omega)

lemma nd' {d : ℤ} (h1 : d ≠ 0) (h2 : d < N) (h3 : -N < d) : ¬ N ∣ d := by
  rcases lt_or_gt_of_ne h1 with h | h
  · intro h'; exact nd (N := N) (d := -d) (by omega) (by omega) ((dvd_neg).2 h')
  · exact nd h h2

lemma Run.trans {w a w' a' w'' a'' P Q} (h : Run N w a w' a' P) (h' : Run N w' a' w'' a'' Q) :
    Run N w a w'' a'' (P + Q) := by
  induction h' with
  | refl => simpa using h
  | adv _ h2 ih => exact ih.adv h2
  | pull _ h2 ih => exact ih.pull h2
  | pass _ h2 ih => rw [← add_assoc]; exact ih.pass h2
  | wrap k _ ih => exact ih.wrap k

lemma Run.cast {w a w' a' P a'' Q} (h : Run N w a w' a' P) (h1 : a' = a'') (h2 : P = Q) :
    Run N w a w' a'' Q := by subst h1 h2; exact h

lemma Cfg.add_le {w} (h : Cfg N L w) (i : ℤ) (n : ℕ) : w i + n ≤ w (i + n) := by
  induction n with
  | zero => simp
  | succ n ih => have := h.lt (i + n); push_cast; rw [← add_assoc i]; omega

lemma Cfg.add_le' {w} (h : Cfg N L w) {i j : ℤ} (hij : i ≤ j) : w i + (j - i) ≤ w j := by
  have := h.add_le i (j - i).toNat
  rw [Int.toNat_of_nonneg (by omega)] at this
  simpa using this

lemma bump_self (w : ℤ → ℤ) (a : ℤ) : bump N w a a = w a + 1 := by simp [bump]

lemma bump_of_nd {w : ℤ → ℤ} {a j : ℤ} (h : ¬ N ∣ j - a) : bump N w a j = w j := by simp [bump, h]

lemma Cfg.per_mul {w} (h : Cfg N L w) (k j : ℤ) : w (j + k * N) = w j + k * L := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih => rw [show j + (↑m + 1) * N = j + m * N + N by ring, h.per, ih]; ring
  | pred m ih =>
    have := h.per (j + (-↑m - 1) * N)
    rw [show j + (-↑m - 1) * N + N = j + -↑m * N by ring, ih] at this
    linarith

lemma Cfg.bump (hN : 2 ≤ N) {w a} (h : Cfg N L w) (ha : w a + 1 < w (a + 1)) :
    Cfg N L (bump N w a) := by
  constructor
  · intro i
    have h0 := h.lt i
    unfold LiftedTasep.bump
    by_cases h1 : N ∣ i - a
    · have h2 : ¬ N ∣ i + 1 - a := by
        intro h3
        have : N ∣ 1 := by have := dvd_sub h3 h1; ring_nf at this; exact this
        have := Int.le_of_dvd (by norm_num) this
        omega
      obtain ⟨k, hk⟩ := h1
      have e1 := h.per_mul k a
      have e2 := h.per_mul k (a + 1)
      rw [if_pos ⟨k, hk⟩, if_neg h2, show i = a + k * N by linarith,
        show a + k * N + 1 = a + 1 + k * N by ring, e1, e2]; omega
    · rw [if_neg h1]; split_ifs <;> omega
  · intro i
    have h0 := h.per i
    have : N ∣ i + N - a ↔ N ∣ i - a := by
      rw [show i + N - a = i - a + N by ring]; exact dvd_add_self_right
    unfold LiftedTasep.bump
    simp only [this]
    split_ifs <;> omega

lemma Run.cfg (hN : 2 ≤ N) {w a w' a' P} (h : Run N w a w' a' P) (hw : Cfg N L w) : Cfg N L w' := by
  induction h with
  | refl => exact hw
  | adv _ h2 ih => exact ih.bump hN h2
  | pull _ h2 ih => exact ih.bump hN h2
  | pass _ _ ih => exact ih
  | wrap _ _ ih => exact ih

lemma le_bump (w : ℤ → ℤ) (a j : ℤ) : w j ≤ LiftedTasep.bump N w a j := by
  unfold LiftedTasep.bump; split_ifs <;> omega

lemma Run.le {w a w' a' P} (h : Run N w a w' a' P) (j : ℤ) : w j ≤ w' j := by
  induction h with
  | refl => exact le_rfl
  | adv _ _ ih => exact ih.trans (le_bump _ _ _)
  | pull _ _ ih => exact ih.trans (le_bump _ _ _)
  | pass _ _ ih => exact ih
  | wrap _ _ ih => exact ih

lemma Cfg.ext (hN : 0 < N) {w y} (hw : Cfg N L w) (hy : Cfg N L y) (c : ℤ)
    (h : ∀ j, c ≤ j → j < c + N → w j = y j) : w = y := by
  funext j
  have h1 := Int.emod_add_mul_ediv (j - c) N
  have h2 := Int.emod_nonneg (j - c) hN.ne'
  have h3 := Int.emod_lt_of_pos (j - c) hN
  have e : j = (c + (j - c) % N) + (j - c) / N * N := by linarith [mul_comm N ((j - c) / N)]
  rw [e, hw.per_mul, hy.per_mul, h _ (by omega) (by omega)]

/-- One label advances `n` times. -/
lemma move (hN : 2 ≤ N) {w : ℤ → ℤ} {a : ℤ} (n : ℕ) (h : w a + n < w (a + 1)) :
    ∃ w', Run N w a w' a 0 ∧ w' a = w a + n ∧ ∀ j, ¬ N ∣ j - a → w' j = w j := by
  induction n with
  | zero => exact ⟨w, .refl _ _, by simp, fun _ _ => rfl⟩
  | succ n ih =>
    push_cast at h
    obtain ⟨w', h1, h2, h3⟩ := ih (by omega)
    have h4 := h3 (a + 1) (by rw [show a + 1 - a = 1 by ring]; exact nd (by norm_num) (by omega))
    refine ⟨_, h1.adv (by omega), by rw [bump_self, h2]; push_cast; ring, fun j hj => ?_⟩
    rw [bump_of_nd hj, h3 j hj]

lemma move_to (hN : 2 ≤ N) {w : ℤ → ℤ} {a : ℤ} (p : ℤ) (h0 : w a ≤ p) (h : p < w (a + 1)) :
    ∃ w', Run N w a w' a 0 ∧ w' a = p ∧ ∀ j, ¬ N ∣ j - a → w' j = w j := by
  obtain ⟨w', h1, h2, h3⟩ := move hN (p - w a).toNat (w := w) (a := a)
    (by rw [Int.toNat_of_nonneg (by omega)]; omega)
  exact ⟨w', h1, by rw [h2, Int.toNat_of_nonneg (by omega)]; ring, h3⟩

lemma move_pull (hN : 2 ≤ N) {w : ℤ → ℤ} {a : ℤ} (p : ℤ) (h0 : w a < p) (h : p < w (a + 1)) :
    ∃ w', Run N w a w' (a - 1) 0 ∧ w' a = p ∧ ∀ j, ¬ N ∣ j - a → w' j = w j := by
  obtain ⟨w', h1, h2, h3⟩ := move_to hN (w := w) (a := a) (p - 1) (by omega) (by omega)
  have h4 := h3 (a + 1) (by rw [show a + 1 - a = 1 by ring]; exact nd (by norm_num) (by omega))
  exact ⟨_, h1.pull (by omega), by rw [bump_self, h2]; ring, fun j hj => by rw [bump_of_nd hj, h3 j hj]⟩

/-- The pointer goes down from `i` to `i - n`, and the labels move to `t`. -/
lemma sweepN (hN : 2 ≤ N) {w : ℤ → ℤ} (i : ℤ) (t : ℤ → ℤ) (n : ℕ) (hn : n ≤ N)
    (h1 : ∀ o, i - n < o → o ≤ i → w o < t o) (h2 : ∀ o, i - n < o → o < i → t o < t (o + 1))
    (h3 : t i < w (i + 1)) :
    ∃ w', Run N w i w' (i - n) 0 ∧ (∀ o, i - n < o → o ≤ i → w' o = t o) ∧
      ∀ o, i - N < o → o ≤ i - n → w' o = w o := by
  induction n with
  | zero => exact ⟨w, by simpa using Run.refl w i, fun o _ _ => by push_cast at *; omega, fun _ _ _ => rfl⟩
  | succ n ih =>
    push_cast at *
    obtain ⟨w', r, a1, a2⟩ := ih (by omega) (fun o ho => h1 o (by omega)) (fun o ho => h2 o (by omega))
    have e1 := a2 (i - n) (by omega) (by omega)
    have e2 : t (i - n) < w' (i - n + 1) := by
      by_cases hn0 : n = 0
      · subst hn0; have := r.le (i + 1); simp at *; omega
      · rw [a1 (i - n + 1) (by omega) (by omega)]; exact h2 _ (by omega) (by omega)
    obtain ⟨w'', r', b1, b2⟩ := move_pull hN (t (i - n)) (by rw [e1]; exact h1 _ (by omega) (by omega)) e2
    refine ⟨w'', (r.trans r').cast (by ring) (by ring), fun o ho ho' => ?_, fun o ho ho' => ?_⟩
    · by_cases h : o = i - n
      · rw [h, b1]
      · rw [b2 o (nd (by omega) (by omega)), a1 o (by omega) ho']
    · rw [b2 o (nd' (by omega) (by omega) (by omega)), a2 o ho (by omega)]

/-- The pointer goes up from `f` to `f + n`, and the labels move to `u`. -/
lemma climbN (hN : 2 ≤ N) {w : ℤ → ℤ} (f : ℤ) (u : ℤ → ℤ) (n : ℕ) (hn : n < N)
    (h1 : ∀ o, f ≤ o → o ≤ f + n → w o ≤ u o) (h2 : ∀ o, f ≤ o → o < f + n → w (o + 1) = u o + 1)
    (h3 : u (f + n) < w (f + n + 1)) :
    ∃ w', Run N w f w' (f + n) n ∧ (∀ o, f ≤ o → o ≤ f + n → w' o = u o) ∧
      ∀ o, f + n < o → o < f + N → w' o = w o := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at *
    obtain ⟨w', r, b1, b2⟩ := move_to hN (u f) (h1 f le_rfl le_rfl) h3
    refine ⟨w', r, fun o _ _ => ?_, fun o _ _ => b2 o (nd (by omega) (by omega))⟩
    rw [show o = f by omega, b1]
  | succ n ih =>
    push_cast at *
    have e := h2 (f + n) (by omega) (by omega)
    obtain ⟨w', r, a1, a2⟩ := ih (by omega) (fun o ho ho' => h1 o ho (by omega))
      (fun o ho ho' => h2 o ho (by omega)) (by omega)
    have e1 := a1 (f + n) (by omega) le_rfl
    have e2 := a2 (f + n + 1) (by omega) (by omega)
    have r2 := r.pass (by omega)
    have e3 := r.le (f + n + 1 + 1)
    have e4 := h1 (f + n + 1) (by omega) (by omega)
    rw [← add_assoc] at h3
    obtain ⟨w'', r', b1, b2⟩ := move_to hN (u (f + n + 1)) (by omega) (lt_of_lt_of_le h3 e3)
    refine ⟨w'', (r2.trans r').cast (by ring) (by ring), fun o ho ho' => ?_, fun o ho ho' => ?_⟩
    · by_cases h : o = f + n + 1
      · rw [h, b1]
      · rw [b2 o (nd' (by omega) (by omega) (by omega)), a1 o (by omega) (by omega)]
    · rw [b2 o (nd (by omega) (by omega)), a2 o (by omega) ho']

lemma climb (hN : 2 ≤ N) {w : ℤ → ℤ} (f b : ℤ) (u : ℤ → ℤ) (hfb : f ≤ b) (hn : b < f + N)
    (h1 : ∀ o, f ≤ o → o ≤ b → w o ≤ u o) (h2 : ∀ o, f ≤ o → o < b → w (o + 1) = u o + 1)
    (h3 : u b < w (b + 1)) :
    ∃ w', Run N w f w' b (b - f) ∧ (∀ o, f ≤ o → o ≤ b → w' o = u o) ∧
      ∀ o, b < o → o < f + N → w' o = w o := by
  obtain ⟨n, hn'⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hfb)
  obtain rfl : b = f + n := by omega
  simpa using climbN hN f u n (by omega) h1 h2 h3

lemma sweep (hN : 2 ≤ N) {w : ℤ → ℤ} (i g : ℤ) (t : ℤ → ℤ) (hg : g ≤ i) (hn : i - N ≤ g)
    (h1 : ∀ o, g < o → o ≤ i → w o < t o) (h2 : ∀ o, g < o → o < i → t o < t (o + 1))
    (h3 : t i < w (i + 1)) :
    ∃ w', Run N w i w' g 0 ∧ (∀ o, g < o → o ≤ i → w' o = t o) ∧
      ∀ o, i - N < o → o ≤ g → w' o = w o := by
  obtain ⟨n, hn'⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hg)
  obtain rfl : g = i - n := by omega
  exact sweepN hN i t n (by omega) h1 h2 h3

lemma push (hN : 2 ≤ N) {w} (hw : Cfg N L w) (a i : ℤ) (hai : a ≤ i) (hi : i < a + N) :
    ∃ w', Run N w a w' i (i - a) ∧ (∀ o, a ≤ o → o < i → w' o = w (o + 1) - 1) ∧
      ∀ o, i ≤ o → o < a + N → w' o = w o := by
  obtain ⟨w', r, b1, b2⟩ := climb hN (w := w) a i (fun o => if o < i then w (o + 1) - 1 else w o) hai hi
    (fun o _ _ => by have := hw.lt o; split_ifs <;> omega)
    (fun o _ h => by rw [if_pos h]; ring)
    (by rw [if_neg (lt_irrefl i)]; exact hw.lt i)
  refine ⟨w', r, fun o ho ho' => ?_, fun o ho ho' => ?_⟩
  · rw [b1 o ho ho'.le, if_pos ho']
  · by_cases h : o = i
    · rw [b1 o (by omega) (by omega), if_neg (by omega)]
    · exact b2 o (by omega) ho'

/-! ## 3. The lemmas on blocks, chains and turns -/

lemma Cfg.sub {w} (h : Cfg N L w) (i : ℤ) : w (i - N) = w i - L := by
  have := h.per (i - N); rw [sub_add_cancel] at this; omega

/-- Block Lemma, part (a). -/
lemma blockA (hN : 2 ≤ N) {y} (hy : Cfg N L y) (n : ℕ) : ∀ {w} (_ : Cfg N L w) (f l a b : ℤ),
    l - f ≤ n → f ≤ a → a ≤ l → f ≤ b → b ≤ l → l < f + N →
    (∀ i, f ≤ i → i < l → w (i + 1) ≤ y i) → w l ≤ y l → y l < w (l + 1) →
    ∃ w', Run N w a w' b ((l - a) + (b - f)) ∧ (∀ o, f ≤ o → o ≤ l → w' o = y o) ∧
      ∀ o, l < o → o < f + N → w' o = w o := by
  induction n with
  | zero =>
    intro w hw f l a b h0 h1 h2 h3 h4 h5 h6 h7 h8
    obtain rfl : l = f := by push_cast at h0; omega
    obtain rfl : a = l := by omega
    obtain rfl : b = a := by omega
    obtain ⟨w', r, e1, e2⟩ := move_to hN (y b) h7 h8
    exact ⟨w', r.cast rfl (by ring), fun o _ _ => by rw [show o = b by omega, e1],
      fun o _ _ => e2 o (nd (by omega) (by omega))⟩
  | succ n ih =>
    intro w hw f l a b h0 h1 h2 h3 h4 h5 h6 h7 h8
    push_cast at h0
    by_cases hfl : f = l
    · exact ih hw f l a b (by omega) h1 h2 h3 h4 h5 h6 h7 h8
    by_cases hc : ∃ k, a ≤ k ∧ f + 1 ≤ k ∧ k ≤ b ∧ y (k - 1) + 2 ≤ w (k + 1)
    · obtain ⟨k, ⟨k1, k2, k3, k4⟩, kmin⟩ := Int.exists_least_of_bdd ⟨a, fun z hz => hz.1⟩ hc
      obtain ⟨w1, r1, p1, p2⟩ := push hN hw a k k1 (by omega)
      have hw1 := r1.cfg hN hw
      have low : ∀ o, f ≤ o → o < a → w1 o = w o := fun o ho ho' => by
        have e := p2 (o + N) (by omega) (by omega); rw [hw1.per, hw.per] at e; omega
      obtain ⟨w2, r2, q1, q2⟩ := sweep hN (w := w1) k f (fun o => y (o - 1) + 1) (by omega) (by omega)
        (fun o ho ho' => by
          have e1 := h6 (o - 1) (by omega) (by omega)
          rw [sub_add_cancel] at e1
          by_cases hoa : a ≤ o
          · by_cases hok : o = k
            · rw [hok, p2 k le_rfl (by omega)]; rw [hok] at e1; omega
            · rw [p1 o hoa (by omega)]
              have : ¬ y (o - 1) + 2 ≤ w (o + 1) := fun hh => by
                have := kmin o ⟨hoa, by omega, by omega, hh⟩; omega
              omega
          · rw [low o (by omega) (by omega)]; omega)
        (fun o _ _ => by have := hy.lt (o - 1); rw [sub_add_cancel] at this; rw [add_sub_cancel_right]; omega)
        (by have := r1.le (k + 1); omega)
      have hw2 := r2.cfg hN hw1
      obtain ⟨w3, r3, s1, s2⟩ := climb hN (w := w2) f k (fun o => if o < k then y o else y (k - 1) + 1)
        (by omega) (by omega)
        (fun o ho ho' => by
          by_cases hof : o = f
          · subst hof
            rw [q2 o (by omega) le_rfl, if_pos (by omega)]
            have e1 := h6 o le_rfl (by omega)
            by_cases hoa : a ≤ o
            · rw [p1 o hoa (by omega)]; omega
            · rw [low o le_rfl (by omega)]; have := hw.lt o; omega
          · rw [q1 o (by omega) ho']
            split_ifs
            · have := hy.lt (o - 1); rw [sub_add_cancel] at this; omega
            · rw [show o = k by omega])
        (fun o ho ho' => by rw [q1 (o + 1) (by omega) (by omega), if_pos ho', add_sub_cancel_right])
        (by rw [if_neg (lt_irrefl k)]; have := r1.le (k + 1); have := r2.le (k + 1); omega)
      have hw3 := r3.cfg hN hw2
      have up : ∀ o, k < o → o < f + N → w3 o = w o := fun o ho ho' => by
        rw [s2 o ho ho']
        have e := q2 (o - N) (by omega) (by omega)
        rw [hw2.sub, hw1.sub] at e
        rw [← p2 o (by omega) (by omega)]; omega
      have e3 : w3 k = y (k - 1) + 1 := by rw [s1 k (by omega) le_rfl, if_neg (lt_irrefl k)]
      have e4 := hy.lt (k - 1)
      rw [sub_add_cancel] at e4
      obtain ⟨w4, r4, t1, t2⟩ := ih hw3 k l k b (by omega) le_rfl (by omega) k3 h4 (by omega)
        (fun i hi hi' => by rw [up (i + 1) (by omega) (by omega)]; exact h6 i (by omega) hi')
        (by
          by_cases hkl : k = l
          · rw [← hkl, e3]; omega
          · rw [up l (by omega) (by omega)]; exact h7)
        (by have := r1.le (l + 1); have := r2.le (l + 1); have := r3.le (l + 1); omega)
      have hw4 := r4.cfg hN hw3
      refine ⟨w4, (((r1.trans r2).trans r3).trans r4).cast rfl (by ring), fun o ho ho' => ?_, fun o ho ho' => ?_⟩
      · by_cases hok : k ≤ o
        · exact t1 o hok ho'
        · have e := t2 (o + N) (by omega) (by omega)
          rw [hw4.per, hw3.per, s1 o ho (by omega), if_pos (by omega)] at e; omega
      · rw [t2 o ho (by omega), up o (by omega) ho']
    · have hbl : b < l := by
        by_contra hh
        obtain rfl : b = l := by omega
        have e4 := hy.lt (b - 1)
        rw [sub_add_cancel] at e4
        exact hc ⟨b, h2, by omega, le_rfl, by omega⟩
      obtain ⟨w1, r1, p1, p2⟩ := push hN hw a l h2 (by omega)
      have hw1 := r1.cfg hN hw
      have low : ∀ o, f ≤ o → o < a → w1 o = w o := fun o ho ho' => by
        have e := p2 (o + N) (by omega) (by omega); rw [hw1.per, hw.per] at e; omega
      obtain ⟨w2, r2, q1, q2⟩ := sweep hN (w := w1) l f (fun o => if o ≤ b then y (o - 1) + 1 else y o)
        (by omega) (by omega)
        (fun o ho ho' => by
          have e1 := h6 (o - 1) (by omega) (by omega)
          have e2 := hy.lt (o - 1)
          rw [sub_add_cancel] at e1 e2
          by_cases hoa : a ≤ o
          · by_cases hok : o = l
            · rw [hok, p2 l le_rfl (by omega), if_neg (by omega)]; rw [hok] at e1 e2; omega
            · rw [p1 o hoa (by omega)]
              have e3 := h6 o (by omega) (by omega)
              split_ifs with hob
              · have : ¬ y (o - 1) + 2 ≤ w (o + 1) := fun hh => hc ⟨o, hoa, by omega, hob, hh⟩
                omega
              · omega
          · rw [low o (by omega) (by omega)]; split_ifs <;> omega)
        (fun o _ _ => by
          have e1 := hy.lt (o - 1); have e2 := hy.lt o; rw [sub_add_cancel] at e1
          rw [add_sub_cancel_right]; split_ifs <;> omega)
        (by rw [if_neg (by omega)]; have := r1.le (l + 1); omega)
      have hw2 := r2.cfg hN hw1
      obtain ⟨w3, r3, s1, s2⟩ := climb hN (w := w2) f b y h3 (by omega)
        (fun o ho ho' => by
          by_cases hof : o = f
          · subst hof
            rw [q2 o (by omega) le_rfl]
            have e1 := h6 o le_rfl (by omega)
            by_cases hoa : a ≤ o
            · rw [p1 o hoa (by omega)]; omega
            · rw [low o le_rfl (by omega)]; have := hw.lt o; omega
          · rw [q1 o (by omega) (by omega), if_pos ho']
            have := hy.lt (o - 1); rw [sub_add_cancel] at this; omega)
        (fun o ho ho' => by rw [q1 (o + 1) (by omega) (by omega), if_pos (by omega), add_sub_cancel_right])
        (by rw [q1 (b + 1) (by omega) (by omega), if_neg (by omega)]; exact hy.lt b)
      refine ⟨w3, ((r1.trans r2).trans r3).cast rfl (by ring), fun o ho ho' => ?_, fun o ho ho' => ?_⟩
      · by_cases hob : o ≤ b
        · exact s1 o ho hob
        · rw [s2 o (by omega) (by omega), q1 o (by omega) ho', if_neg hob]
      · rw [s2 o (by omega) ho']
        have e := q2 (o - N) (by omega) (by omega)
        rw [hw2.sub, hw1.sub] at e
        rw [← p2 o (by omega) (by omega)]; omega

/-- Block Lemma, part (b). -/
lemma blockB (hN : 2 ≤ N) {y} (hy : Cfg N L y) {w} (hw : Cfg N L w) (f l a : ℤ)
    (h1 : f ≤ a) (h2 : a ≤ l) (h5 : l < f + N)
    (h6 : ∀ i, f ≤ i → i < l → w (i + 1) ≤ y i) (h7 : w l < y l) (h8 : y l < w (l + 1)) :
    ∃ w', Run N w a w' (f - 1) (l - a) ∧ (∀ o, f ≤ o → o ≤ l → w' o = y o) ∧
      ∀ o, l < o → o < f + N → w' o = w o := by
  obtain ⟨w1, r1, p1, p2⟩ := push hN hw a l h2 (by omega)
  have hw1 := r1.cfg hN hw
  have low : ∀ o, f ≤ o → o < a → w1 o = w o := fun o ho ho' => by
    have e := p2 (o + N) (by omega) (by omega); rw [hw1.per, hw.per] at e; omega
  obtain ⟨w2, r2, q1, q2⟩ := sweep hN (w := w1) l (f - 1) y (by omega) (by omega)
    (fun o ho ho' => by
      by_cases hol : o = l
      · rw [hol, p2 l le_rfl (by omega)]; exact h7
      · have e1 := h6 o (by omega) (by omega)
        by_cases hoa : a ≤ o
        · rw [p1 o hoa (by omega)]; omega
        · rw [low o (by omega) (by omega)]; have := hw.lt o; omega)
    (fun o _ _ => hy.lt o) (by have := r1.le (l + 1); omega)
  have hw2 := r2.cfg hN hw1
  refine ⟨w2, (r1.trans r2).cast rfl (by ring), fun o ho ho' => q1 o (by omega) ho', fun o ho ho' => ?_⟩
  have e := q2 (o - N) (by omega) (by omega)
  rw [hw2.sub, hw1.sub] at e
  rw [← p2 o (by omega) (by omega)]; omega

/-- Chain Lemma, with a simple last condition. -/
lemma chain0 (hN : 2 ≤ N) {y} (hy : Cfg N L y) (n : ℕ) : ∀ {w} (_ : Cfg N L w) (p e : ℤ),
    e - p ≤ n → p ≤ e → e < p + N → (∀ i, p ≤ i → i ≤ e → w i ≤ y i) →
    (∀ i, p ≤ i → i < e → w (i + 1) - 1 ≤ y i) →
    (y e < w (e + 1) ∨ e = p + N - 1 ∧ ∃ i, p ≤ i ∧ i < e ∧ y i = w (i + 1) - 1) →
    ∃ w' P, Run N w p w' e P ∧ P ≤ 2 * (e - p) ∧
      ((∃ i, p ≤ i ∧ i < e ∧ y i = w (i + 1) - 1) → P ≤ 2 * (e - p) - 1) ∧
      (∀ o, p ≤ o → o ≤ e → w' o = y o) ∧ ∀ o, e < o → o < p + N → w' o = w o := by
  induction n with
  | zero =>
    intro w hw p e h0 h1 h2 h3 h4 h5
    obtain rfl : e = p := by push_cast at h0; omega
    have h5' : y e < w (e + 1) := by
      rcases h5 with h | ⟨_, i, _, _, _⟩
      · exact h
      · omega
    obtain ⟨w', r, e1, e2⟩ := move_to hN (y e) (h3 e le_rfl le_rfl) h5'
    exact ⟨w', 0, r, by omega, fun ⟨i, _, _, _⟩ => by omega, fun o _ _ => by rw [show o = e by omega, e1],
      fun o _ _ => e2 o (nd (by omega) (by omega))⟩
  | succ n ih =>
    intro w hw p e h0 h1 h2 h3 h4 h5
    push_cast at h0
    obtain ⟨l, ⟨l1, l2, l3⟩, lmin⟩ := Int.exists_least_of_bdd
      (P := fun l => p ≤ l ∧ l ≤ e ∧ (l = e ∨ y l = w (l + 1) - 1)) ⟨p, fun z hz => hz.1⟩
      ⟨e, h1, le_rfl, Or.inl rfl⟩
    have hyl : y l < w (l + 1) := by
      rcases l3 with h | h
      · rcases h5 with h' | ⟨_, i, i1, i2, i3⟩
        · rw [h]; exact h'
        · have := lmin i ⟨i1, i2.le, Or.inr i3⟩; omega
      · omega
    obtain ⟨w1, r1, a1, a2⟩ := blockA hN hy (l - p).toNat hw p l p l (by omega) le_rfl l1 l1 le_rfl (by omega)
      (fun i hi hi' => by
        have := h4 i hi (by omega)
        have : ¬ y i = w (i + 1) - 1 := fun hh => by
          have := lmin i ⟨hi, by omega, Or.inr hh⟩; omega
        omega) (h3 l l1 l2) hyl
    have hw1 := r1.cfg hN hw
    by_cases hle : l = e
    · subst hle
      refine ⟨w1, _, r1, by omega, fun ⟨i, i1, i2, i3⟩ => ?_, a1, a2⟩
      have := lmin i ⟨i1, i2.le, Or.inr i3⟩; omega
    · have l4 : y l = w (l + 1) - 1 := l3.resolve_left hle
      have e1 := a2 (l + 1) (by omega) (by omega)
      have r2 := r1.pass (by rw [e1, a1 l l1 le_rfl]; omega)
      obtain ⟨w2, P, r3, b1, _, b3, b4⟩ := ih hw1 (l + 1) e (by omega) (by omega) (by omega)
        (fun i hi hi' => by rw [a2 i (by omega) (by omega)]; exact h3 i (by omega) hi')
        (fun i hi hi' => by rw [a2 (i + 1) (by omega) (by omega)]; exact h4 i (by omega) hi')
        (Or.inl (by
          rcases h5 with h | ⟨h, _⟩
          · exact lt_of_lt_of_le h (r1.le _)
          · have e2 := a1 p le_rfl l1
            rw [show e + 1 = p + N by omega, hw1.per, e2, ← hy.per, show p + N = e + 1 by omega]
            exact hy.lt e))
      have hw2 := r3.cfg hN hw1
      refine ⟨w2, _, r2.trans r3, by omega, fun _ => by omega, fun o ho ho' => ?_, fun o ho ho' => ?_⟩
      · by_cases hol : l + 1 ≤ o
        · exact b3 o hol ho'
        · have e := b4 (o + N) (by omega) (by omega)
          rw [hw2.per, hw1.per, a1 o ho (by omega)] at e; omega
      · rw [b4 o ho (by omega), a2 o (by omega) ho']

/-- Chain Lemma for a whole period. -/
lemma chain (hN : 2 ≤ N) {y w} (hy : Cfg N L y) (hw : Cfg N L w) (p : ℤ) (h3 : ∀ i, w i ≤ y i)
    (h4 : ∀ i, p ≤ i → i < p + N - 1 → w (i + 1) - 1 ≤ y i)
    (h5 : y (p + N - 1) < w (p + N) ∨ ∃ i, p ≤ i ∧ i < p + N - 1 ∧ y i = w (i + 1) - 1) :
    ∃ P, Run N w p y (p + N - 1) P ∧ P ≤ 2 * (N - 1) ∧
      ((∃ i, p ≤ i ∧ i < p + N - 1 ∧ y i = w (i + 1) - 1) → P ≤ 2 * (N - 1) - 1) := by
  obtain ⟨w', P, r, a1, a2, a3, _⟩ := chain0 hN hy (N - 1).toNat hw p (p + N - 1) (by omega) (by omega)
    (by omega) (fun i _ _ => h3 i) h4 (by rw [sub_add_cancel]; exact h5.imp id fun h => ⟨rfl, h⟩)
  have := (r.cfg hN hw).ext (by omega) hy p (fun j h h' => a3 j h (by omega))
  subst this
  exact ⟨P, r, by omega, fun h => by have := a2 h; omega⟩

lemma Cfg.shift {y} (hy : Cfg N L y) (s : ℤ) : Cfg N L (fun o => y (o + s)) :=
  ⟨fun i => by have := hy.lt (i + s); rwa [show i + 1 + s = i + s + 1 by ring],
   fun i => by rw [show i + N + s = i + s + N by ring, hy.per]⟩

/-- Turn Lemma. -/
lemma turn (hN : 2 ≤ N) {y w} (hy : Cfg N L y) (hw : Cfg N L w) (i c : ℤ) (h1 : i ≤ c) (h2 : c < i + N)
    (h3 : w i ≤ y i) (h4 : y i + 2 ≤ w (i + 1))
    (h5 : ∀ o, i - N < o → o < i → w o < if o + N ≤ c then y o + 1 else y (o + 1)) :
    Run N w i (fun o => y (o + 1)) c (c - i) := by
  obtain ⟨w1, r1, a1, a2⟩ := move_pull hN (w := w) (a := i) (y i + 1) (by omega) (by omega)
  have hw1 := r1.cfg hN hw
  obtain ⟨w2, r2, b1, b2⟩ := sweep hN (w := w1) (i - 1) (i - N) (fun o => if o + N ≤ c then y o + 1 else y (o + 1))
    (by omega) (by omega)
    (fun o ho ho' => by rw [a2 o (nd' (by omega) (by omega) (by omega))]; exact h5 o ho (by omega))
    (fun o _ _ => by have e1 := hy.lt o; have e2 := hy.lt (o + 1); split_ifs <;> omega)
    (by have e1 := hy.lt (i - 1); rw [sub_add_cancel] at *; rw [a1]; split_ifs <;> omega)
  have hw2 := r2.cfg hN hw1
  have e0 : w2 i = y i + 1 := by
    have e := b2 (i - N) (by omega) le_rfl; rw [hw2.sub, hw1.sub, a1] at e; omega
  have e1 : ∀ o, i < o → o < i + N → w2 o = if o ≤ c then y o + 1 else y (o + 1) := fun o ho ho' => by
    have e := b1 (o - N) (by omega) (by omega)
    rw [hw2.sub, sub_add_cancel, hy.sub, show o - N + 1 = o + 1 - N by ring, hy.sub] at e
    split_ifs at e ⊢ <;> omega
  obtain ⟨w3, r3, c1, c2⟩ := climb hN (w := w2) i c (fun o => y (o + 1)) h1 h2
    (fun o ho ho' => by
      have := hy.lt o
      by_cases h : o = i
      · rw [h] at this ⊢; omega
      · rw [e1 o (by omega) (by omega), if_pos ho']; omega)
    (fun o ho ho' => by rw [e1 (o + 1) (by omega) (by omega), if_pos (by omega)])
    (by
      by_cases h : c + 1 = i + N
      · rw [h, hw2.per, hy.per]; omega
      · rw [e1 (c + 1) (by omega) (by omega), if_neg (by omega)]; exact hy.lt _)
  have := (r3.cfg hN hw2).ext (by omega) (hy.shift 1) i (fun o ho ho' => by
    by_cases h : o ≤ c
    · exact c1 o ho h
    · rw [c2 o (by omega) ho', e1 o (by omega) ho', if_neg h])
  rw [← this]
  exact (((r1.trans r2).wrap 1).cast (by ring) rfl |>.trans r3).cast rfl (by ring)

/-- Turn at the first wall `i`. -/
lemma turn_wall (hN : 2 ≤ N) {x y} (hx : Cfg N L x) (hy : Cfg N L y) (hxy : ∀ i, x i ≤ y i) (a i c : ℤ)
    (h1 : a ≤ i) (h2 : i < a + N) (h3 : y i + 2 ≤ x (i + 1)) (h4 : ∀ o, a ≤ o → o < i → x (o + 1) - 1 ≤ y o)
    (h5 : i ≤ c) (h6 : c < i + N) : Run N x a (fun o => y (o + 1)) c (c - a) := by
  obtain ⟨w, r, p1, p2⟩ := push hN hx a i h1 h2
  have hw := r.cfg hN hx
  refine (r.trans (turn hN hy hw i c h5 h6 (by rw [p2 i le_rfl h2]; exact hxy i)
    (h3.trans (r.le _)) fun o ho ho' => ?_)).cast rfl (by ring)
  have := hy.lt o
  by_cases hoa : a ≤ o
  · have := h4 o hoa ho'
    rw [p1 o hoa ho']; split_ifs <;> omega
  · have e := p2 (o + N) (by omega) (by omega)
    rw [hw.per, hx.per] at e
    have := hxy o
    split_ifs <;> omega

/-- Turn at a loose label `k`. -/
lemma turn_loose (hN : 2 ≤ N) {x y} (hx : Cfg N L x) (hy : Cfg N L y) (hxy : ∀ i, x i ≤ y i) (a k b : ℤ)
    (h1 : a ≤ k) (h2 : k ≤ b) (h3 : b ≤ a + N - 2) (h4 : ∀ o, x (o + 1) - 1 ≤ y o)
    (h5 : y (k - 1) + 3 ≤ x (k + 1)) : Run N x a (fun o => y (o + 1)) (b - 1) (b - a) := by
  obtain ⟨w, r, p1, p2⟩ := push hN hx a k h1 (by omega)
  have hw := r.cfg hN hx
  have low : ∀ o, k - N < o → o < a → w o = x o := fun o ho ho' => by
    have e := p2 (o + N) (by omega) (by omega); rw [hw.per, hx.per] at e; omega
  have e1 := h4 (k - 1)
  rw [sub_add_cancel] at e1
  obtain ⟨w1, r1, a1, a2⟩ := move_pull hN (w := w) (a := k) (y (k - 1) + 2)
    (by rw [p2 k le_rfl (by omega)]; omega) (by have := r.le (k + 1); omega)
  have hw1 := r1.cfg hN hw
  refine ((r.trans r1).trans (turn hN hy hw1 (k - 1) (b - 1) (by omega) (by omega) ?_ ?_ fun o ho ho' => ?_)).cast
    rfl (by ring)
  · rw [a2 (k - 1) (by rw [show k - 1 - k = -1 by ring]; exact nd' (by omega) (by omega) (by omega))]
    by_cases h : a ≤ k - 1
    · rw [p1 (k - 1) h (by omega), sub_add_cancel]; omega
    · rw [low (k - 1) (by omega) (by omega)]; exact hxy _
  · rw [sub_add_cancel, a1]
  · have e2 := h4 o
    have e3 := hy.lt o
    have e4 := hxy o
    by_cases hok : o = k - N
    · have e5 := h4 k
      rw [hok, hw1.sub, a1]
      rw [hok, hy.sub] at e3
      rw [hy.sub]
      split_ifs <;> omega
    · rw [a2 o (nd' (by omega) (by omega) (by omega))]
      by_cases hoa : a ≤ o
      · rw [p1 o hoa (by omega)]; split_ifs <;> omega
      · rw [low o (by omega) (by omega)]; split_ifs <;> omega

lemma pass_up {w : ℤ → ℤ} (a : ℤ) (n : ℕ) (h : ∀ o, a ≤ o → o < a + n → w (o + 1) = w o + 1) :
    Run N w a w (a + n) n := by
  induction n with
  | zero => simpa using Run.refl w a
  | succ n ih =>
    push_cast at *
    exact ((ih fun o h1 h2 => h o h1 (by omega)).pass (h _ (by omega) (by omega))).cast (by ring) rfl

lemma pass_up' {w : ℤ → ℤ} (a b : ℤ) (hab : a ≤ b) (h : ∀ o, a ≤ o → o < b → w (o + 1) = w o + 1) :
    Run N w a w b (b - a) := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hab)
  obtain rfl : b = a + n := by omega
  simpa using pass_up a n h

/-- One nonstatic block `[f, l]`; the target pointer is on `b ≥ f`. -/
lemma directA (hN : 2 ≤ N) {x y} (hx : Cfg N L x) (hy : Cfg N L y) (f l a b : ℤ) (h0 : f ≤ l) (h1 : l < f + N)
    (h2 : a ≤ l) (h3 : f ≤ b)
    (h6 : ∀ i, f ≤ i → i < l → x (i + 1) ≤ y i) (h7 : x l ≤ y l) (h8 : y l < x (l + 1))
    (s : ∀ o, l < o → o < f + N → y o = x o)
    (t1 : ∀ o, a ≤ o → o < f → x (o + 1) = x o + 1) (t2 : ∀ o, l ≤ o → o < b → y (o + 1) = y o + 1) :
    Run N x a y b ((l - a) + (b - f)) := by
  obtain ⟨w, r, a1, a2⟩ := blockA hN hy (l - f).toNat hx f l (max a f) (min b l) (by omega) (by omega) (by omega)
    (by omega) (by omega) h1 h6 h7 h8
  have := (r.cfg hN hx).ext (by omega) hy f (fun o ho ho' => by
    by_cases h : o ≤ l
    · exact a1 o ho h
    · rw [a2 o (by omega) ho', s o (by omega) ho'])
  subst this
  have r1 := pass_up' (N := N) a (max a f) (by omega) (fun o h h' => t1 o h (by omega))
  have r2 := pass_up' (N := N) (min b l) b (by omega) (fun o h h' => t2 o (by omega) h')
  exact ((r1.trans r).trans r2).cast rfl (by omega)

lemma directB (hN : 2 ≤ N) {x y} (hx : Cfg N L x) (hy : Cfg N L y) (f l a : ℤ) (h0 : f ≤ l) (h1 : l < f + N)
    (h2 : a ≤ l)
    (h6 : ∀ i, f ≤ i → i < l → x (i + 1) ≤ y i) (h7 : x l < y l) (h8 : y l < x (l + 1))
    (s : ∀ o, l < o → o < f + N → y o = x o)
    (t1 : ∀ o, a ≤ o → o < f → x (o + 1) = x o + 1) :
    Run N x a y (f - 1) (l - a) := by
  obtain ⟨w, r, a1, a2⟩ := blockB hN hy hx f l (max a f) (by omega) (by omega) h1 h6 h7 h8
  have := (r.cfg hN hx).ext (by omega) hy f (fun o ho ho' => by
    by_cases h : o ≤ l
    · exact a1 o ho h
    · rw [a2 o (by omega) ho', s o (by omega) ho'])
  subst this
  have r1 := pass_up' (N := N) a (max a f) (by omega) (fun o h h' => t1 o h (by omega))
  exact (r1.trans r).cast rfl (by omega)

/-! ## 4. Counting, and the case without walls -/

/-- The sum of all displacements over one period. -/
def dsum (N : ℤ) (x y : ℤ → ℤ) (c : ℤ) : ℤ := ∑ k ∈ Finset.range N.toNat, (y (c + k) - x (c + k))

lemma dsum_eq {x y} (hx : Cfg N L x) (hy : Cfg N L y) (hN : 0 ≤ N) (c : ℤ) : dsum N x y c = dsum N x y 0 := by
  have step : ∀ c, dsum N x y (c + 1) = dsum N x y c := fun c => by
    have h1 := Finset.sum_range_succ (fun k : ℕ => y (c + k) - x (c + k)) N.toNat
    have h2 := Finset.sum_range_succ' (fun k : ℕ => y (c + k) - x (c + k)) N.toNat
    have h3 : dsum N x y (c + 1) = ∑ k ∈ Finset.range N.toNat, (y (c + ((k + 1 : ℕ) : ℤ)) - x (c + ((k + 1 : ℕ) : ℤ))) := by
      unfold dsum
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show c + 1 + (k : ℤ) = c + ((k + 1 : ℕ) : ℤ) by push_cast; ring]
    rw [Int.toNat_of_nonneg hN, hx.per, hy.per] at h1
    rw [h3]
    unfold dsum
    simp only [Nat.cast_zero, add_zero] at h2
    linarith
  induction c using Int.induction_on with
  | zero => rfl
  | succ m ih => rw [step, ih]
  | pred m ih => rw [← ih, ← step (-(m : ℤ) - 1), sub_add_cancel]

lemma rep (hN : 0 < N) (i c : ℤ) : ∃ k, c ≤ i + k * N ∧ i + k * N < c + N := by
  have h1 := Int.emod_add_mul_ediv (i - c) N
  have h2 := Int.emod_nonneg (i - c) hN.ne'
  have h3 := Int.emod_lt_of_pos (i - c) hN
  exact ⟨-((i - c) / N), by nlinarith, by nlinarith⟩

lemma dsum_two {x y} (hx : Cfg N L x) (hy : Cfg N L y) (M u v : ℤ) (h1 : u < v) (h2 : v < u + N)
    (h : ∀ o, y o - x o ≤ M) : dsum N x y 0 + 2 * M ≤ N * M + (y u - x u) + (y v - x v) := by
  rw [← dsum_eq hx hy (by omega) u]
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h1.le)
  obtain rfl : v = u + r := by omega
  have key := Finset.sum_le_sum_of_subset_of_nonneg (s := {0, r}) (t := Finset.range N.toNat)
    (f := fun k : ℕ => M - (y (u + k) - x (u + k)))
    (by intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk; rw [Finset.mem_range]; omega)
    (fun k _ _ => sub_nonneg.2 (h _))
  rw [Finset.sum_pair (by omega), Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    show ((N.toNat : ℕ) : ℤ) = N from Int.toNat_of_nonneg (by omega)] at key
  simp only [Nat.cast_zero, add_zero] at key
  unfold dsum
  linarith

lemma dsum_one {x y} (hx : Cfg N L x) (hy : Cfg N L y) (hN : 0 < N) (M u : ℤ)
    (h : ∀ o, y o - x o ≤ M) : dsum N x y 0 + M ≤ N * M + (y u - x u) := by
  rw [← dsum_eq hx hy hN.le u]
  have key := Finset.sum_le_sum_of_subset_of_nonneg (s := {0}) (t := Finset.range N.toNat)
    (f := fun k : ℕ => M - (y (u + k) - x (u + k)))
    (by intro k hk; simp only [Finset.mem_singleton] at hk; rw [Finset.mem_range]; omega)
    (fun k _ _ => sub_nonneg.2 (h _))
  rw [Finset.sum_singleton, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    show ((N.toNat : ℕ) : ℤ) = N from Int.toNat_of_nonneg (by omega)] at key
  simp only [Nat.cast_zero, add_zero] at key
  unfold dsum
  linarith

lemma dsum_block {x y} (hx : Cfg N L x) (hy : Cfg N L y) (M f l : ℤ) (h1 : f ≤ l) (h2 : l < f + N)
    (h : ∀ o, y o - x o ≤ M) (h0 : ∀ o, l < o → o < f + N → y o = x o) :
    dsum N x y 0 ≤ (l - f + 1) * M := by
  rw [← dsum_eq hx hy (by omega) f]
  unfold dsum
  rw [← Finset.sum_subset (s₁ := Finset.range (l - f + 1).toNat)
    (by intro k hk; rw [Finset.mem_range] at hk ⊢; omega)
    (fun k hk hk' => by rw [Finset.mem_range] at hk hk'; rw [h0 (f + k) (by omega) (by omega), sub_self])]
  have := Finset.sum_le_card_nsmul (Finset.range (l - f + 1).toNat) (fun k : ℕ => y (f + k) - x (f + k)) M
    (fun k _ => h _)
  rwa [Finset.card_range, nsmul_eq_mul, Int.toNat_of_nonneg (by omega)] at this

lemma dsum_three {x y : ℤ → ℤ} {L : ℤ} (hx : Cfg 3 L x) (hy : Cfg 3 L y) (c : ℤ) :
    dsum 3 x y 0 = (y c - x c) + (y (c + 1) - x (c + 1)) + (y (c + 2) - x (c + 2)) := by
  rw [← dsum_eq hx hy (by norm_num) c]
  simp [dsum, Finset.sum_range_succ]
  ring

/-- One cut at `j`. -/
lemma cut1 (hN : 0 < N) {x y} (hx : Cfg N L x) (hy : Cfg N L y) (j o : ℤ) :
    y o - x o ≤ L - N - (x (j + 1) - 1 - y j) := by
  obtain ⟨k, k1, k2⟩ := rep hN o (j + 1)
  have e1 := hx.per_mul k o
  have e2 := hy.per_mul k o
  have e3 := hx.add_le' k1
  have e4 := hy.add_le' (i := o + k * N) (j := j + N) (by omega)
  rw [hy.per] at e4
  omega

/-- Two cuts at `j1 < j2`. -/
lemma cut2 {x y} (hx : Cfg N L x) (hy : Cfg N L y) (j1 j2 u v : ℤ)
    (h1 : j1 < u) (h2 : u ≤ j2) (h3 : j2 < v) (h4 : v ≤ j1 + N) :
    (y u - x u) + (y v - x v) ≤ L - N - (x (j1 + 1) - 1 - y j1) - (x (j2 + 1) - 1 - y j2) := by
  have e1 := hx.add_le' (i := j1 + 1) (j := u) (by omega)
  have e2 := hx.add_le' (i := j2 + 1) (j := v) (by omega)
  have e3 := hy.add_le' h2
  have e4 := hy.add_le' h4
  rw [hy.per] at e4
  omega

/-- There is a path to the target that is shorter than the formula. -/
def Good (N L : ℤ) (x : ℤ → ℤ) (a : ℤ) (y : ℤ → ℤ) (b : ℤ) : Prop :=
  (∃ P a', Run N x a y a' P ∧ N ∣ a' - b ∧ P + dsum N x y 0 < N * (L - N) + 2 * N - 3) ∨
  (∃ P a', Run N x a (fun o => y (o + 1)) a' P ∧ N ∣ a' + 1 - b ∧
    P + (dsum N x y 0 + L) < N * (L - N) + 2 * N - 3)

lemma Good.congr {x a y b b'} (h : Good N L x a y b) (hb : N ∣ b - b') : Good N L x a y b' := by
  rcases h with ⟨P, a', r, h1, h2⟩ | ⟨P, a', r, h1, h2⟩
  · exact Or.inl ⟨P, a', r, by have := dvd_add h1 hb; rwa [sub_add_sub_cancel] at this, h2⟩
  · exact Or.inr ⟨P, a', r, by have := dvd_add h1 hb; rwa [sub_add_sub_cancel] at this, h2⟩

lemma Run.start {w a k w' a' P} (h : Run N w (a + k * N) w' a' P) : Run N w a w' a' P :=
  (((Run.refl w a).wrap k).trans h).cast rfl (by ring)

lemma Good.start {x a k y b} (h : Good N L x (a + k * N) y b) : Good N L x a y b := by
  rcases h with ⟨P, a', r, h⟩ | ⟨P, a', r, h⟩
  · exact Or.inl ⟨P, a', r.start, h⟩
  · exact Or.inr ⟨P, a', r.start, h⟩

/-- Three particles, no static label, not all in one block, `b = a + 1`. -/
lemma three {x y} {L : ℤ} (hx : Cfg 3 L x) (hy : Cfg 3 L y) (a : ℤ) (h0 : ∀ o, x o < y o)
    (h2 : ∀ i, y i < x (i + 1) → ∃ i', i - 3 < i' ∧ i' < i ∧ y i' < x (i' + 1))
    (hJ : ∃ i, y i < x (i + 1)) : ∃ P a', Run 3 x a y a' P ∧ 3 ∣ a' - (a + 1) ∧ P ≤ 1 := by
  by_cases hj : y a < x (a + 1)
  · obtain ⟨w, r, p1, p2⟩ := sweep (N := 3) (by norm_num) (w := x) a (a - 2) y (by omega) (by omega)
      (fun o _ _ => h0 o) (fun o _ _ => hy.lt o) hj
    have e := p2 (a - 2) (by omega) le_rfl
    obtain ⟨w', r', q1, q2⟩ := move_to (N := 3) (by norm_num) (w := w) (a := a - 2) (y (a - 2))
      (by rw [e]; exact (h0 _).le) (by rw [p1 (a - 2 + 1) (by omega) (by omega)]; exact hy.lt _)
    have hw' := (r.trans r').cfg (by norm_num) hx
    have := hw'.ext (by norm_num) hy (a - 2) (fun o ho ho' => by
      by_cases h : o = a - 2
      · rw [h, q1]
      · rw [q2 o (nd (by omega) (by omega)), p1 o (by omega) (by omega)])
    subst this
    exact ⟨_, _, r.trans r', ⟨-1, by ring⟩, by norm_num⟩
  · have hb : y (a + 1) < x (a + 1 + 1) := by
      obtain ⟨i, hi⟩ := hJ
      have s : ∀ i, y i < x (i + 1) → ∀ k, y (i + k * 3) < x (i + k * 3 + 1) := fun i hi k => by
        rw [show i + k * 3 + 1 = i + 1 + k * 3 by ring, hx.per_mul, hy.per_mul]; omega
      obtain ⟨k, k1, k2⟩ := rep (N := 3) (by norm_num) i (a + 1)
      have h3 := s i hi k
      by_cases e : i + k * 3 = a + 1
      · rwa [e] at h3
      · obtain ⟨i', i1, i2, i3⟩ := h2 _ h3
        by_cases e' : i' = a + 1
        · rwa [e'] at i3
        · have h5 : i + k * 3 = a + 3 ∨ i + k * 3 = a + 2 := by omega
          rcases h5 with h5 | h5
          · have := s _ h3 (-1); rw [h5, show a + 3 + -1 * 3 = a by ring] at this; exact absurd this hj
          · rw [show i' = a by omega] at i3; exact absurd i3 hj
    obtain ⟨w, r, p1, p2⟩ := push (N := 3) (by norm_num) hx a (a + 1) (by omega) (by omega)
    have hw := r.cfg (by norm_num) hx
    have e1 := p1 a le_rfl (by omega)
    have e2 := p2 (a + 1) le_rfl (by omega)
    have e3 := p2 (a - 1 + 3) (by omega) (by omega)
    rw [hw.per, hx.per] at e3
    obtain ⟨w', r', q1, _⟩ := sweep (N := 3) (by norm_num) (w := w) (a + 1) (a + 1 - 3) y (by omega) (by omega)
      (fun o ho ho' => by
        have h4 : o = a - 1 ∨ o = a ∨ o = a + 1 := by omega
        have := h0 o
        rcases h4 with rfl | rfl | rfl <;> omega)
      (fun o _ _ => hy.lt o) (by have := r.le (a + 1 + 1); omega)
    have hw' := (r.trans r').cfg (by norm_num) hx
    have := hw'.ext (by norm_num) hy (a - 1) (fun o ho ho' => q1 o (by omega) (by omega))
    subst this
    exact ⟨_, _, r.trans r', ⟨-1, by ring⟩, by omega⟩

/-- Case 3: no wall. -/
lemma case3 (hN : 3 ≤ N) (hL : N < L) {x y} (hx : Cfg N L x) (hy : Cfg N L y) (hxy : ∀ i, x i ≤ y i)
    (hJ : ∃ i, y i < x (i + 1))
    (h2 : ∀ i, y i < x (i + 1) → ∃ i', i - N < i' ∧ i' < i ∧ y i' < x (i' + 1))
    (hw : ∀ o, x (o + 1) - 1 ≤ y o) (a b : ℤ) : Good N L x a y b := by
  obtain ⟨H, rfl⟩ : ∃ H, L = N + H := ⟨L - N, by ring⟩
  have sJ : ∀ i, y i < x (i + 1) → ∀ k, y (i + k * N) < x (i + k * N + 1) := fun i hi k => by
    rw [show i + k * N + 1 = i + 1 + k * N by ring, hx.per_mul, hy.per_mul]; omega
  have up : ∀ i, y i < x (i + 1) → ∃ i', i < i' ∧ i' < i + N ∧ y i' < x (i' + 1) := fun i hi => by
    obtain ⟨i', i1, i2, i3⟩ := h2 i hi
    have := sJ i' i3 1
    exact ⟨i' + 1 * N, by omega, by omega, this⟩
  by_cases hnu : ∃ j1 j2 u v, y j1 < x (j1 + 1) ∧ y j2 < x (j2 + 1) ∧ j1 < u ∧ u ≤ j2 ∧ j2 < v ∧ v ≤ j1 + N ∧
      x u < y u ∧ x v < y v
  · obtain ⟨j1, j2, u, v, hj1, hj2, u1, u2, v1, v2, hu, hv⟩ := hnu
    have g1 : ∀ o, y o - x o ≤ H - 1 := fun o => by
      obtain ⟨k, k1, k2⟩ := rep (N := N) (by omega) o (j1 + 1)
      have e1 := hx.per_mul k o
      have e2 := hy.per_mul k o
      by_cases h : o + k * N ≤ j2
      · have := cut2 hx hy j1 j2 (o + k * N) v (by omega) h v1 v2; omega
      · have := cut2 hx hy j1 j2 u (o + k * N) u1 u2 (by omega) (by omega); omega
    have g2 := cut2 hx hy j1 j2 u v u1 u2 v1 v2
    have hD := dsum_two hx hy (H - 1) u v (by omega) (by omega) g1
    have hH : 2 ≤ H := by have := g1 u; omega
    obtain ⟨k, k1, k2⟩ := rep (N := N) (by omega) b (a - 1)
    refine Good.congr (b := b + k * N) ?_ ⟨k, by ring⟩
    generalize b + k * N = b at k1 k2 ⊢
    by_cases hl : ∃ k, a ≤ k ∧ k ≤ b ∧ y (k - 1) + 3 ≤ x (k + 1)
    · obtain ⟨k, l1, l2, l3⟩ := hl
      have r := turn_loose (by omega) hx hy hxy a k b l1 l2 (by omega) hw l3
      by_cases hs : N = 3 ∧ b = a + 1 ∧ 2 * H - 1 ≤ dsum N x y 0
      · obtain ⟨rfl, rfl, h5⟩ := hs
        have h0 : ∀ o, x o < y o := fun o => by
          by_contra hh
          obtain ⟨k, k1, k2⟩ := rep (N := 3) (by omega) o (u - 1)
          have e1 := hx.per_mul k o
          have e2 := hy.per_mul k o
          have h6 := dsum_three hx hy u
          have h7 := hxy o
          have h8 := hx.per (o + k * 3)
          have h9 := hy.per (o + k * 3)
          have hv : v = u + 1 ∨ v = u + 2 := by omega
          have ho : o + k * 3 = u - 1 ∨ o + k * 3 = u ∨ o + k * 3 = u + 1 := by omega
          rcases ho with ho | ho | ho <;> rcases hv with rfl | rfl <;> rw [ho] at e1 e2 h8 h9 <;>
            (try rw [show u - 1 + 3 = u + 2 by ring] at h8 h9) <;> omega
        obtain ⟨P, a', r, h1, h3⟩ := three hx hy a h0 h2 hJ
        exact Or.inl ⟨P, a', r, h1, by nlinarith⟩
      · refine Or.inr ⟨_, _, r, ⟨0, by ring⟩, ?_⟩
        by_cases h3 : N = 3
        · subst h3; omega
        · have : 4 ≤ N := by omega
          nlinarith
    · obtain ⟨w, r, p1, p2⟩ := push (by omega) hx a (b + 1) (by omega) (by omega)
      have hw' := r.cfg (by omega) hx
      have e1 : ∀ o, b < o → o < a + N → w o = x o := fun o h h' => p2 o (by omega) h'
      have e2 : ∀ o, a + N ≤ o → o ≤ b + N → w o = x (o + 1) - 1 := fun o h h' => by
        have e := p1 (o - N) (by omega) (by omega)
        rw [hw'.sub, show o - N + 1 = o + 1 - N by ring, hx.sub] at e; omega
      have c1 : ∀ i, b + 1 ≤ i → i < b + 1 + N - 1 → w (i + 1) - 1 ≤ y i := fun i h h' => by
        by_cases hi : i + 1 < a + N
        · rw [e1 (i + 1) (by omega) hi]; exact hw i
        · rw [e2 (i + 1) (by omega) (by omega)]
          have : ¬ y (i + 1 - N - 1) + 3 ≤ x (i + 1 - N + 1) := fun hh => hl ⟨i + 1 - N, by omega, by omega, hh⟩
          rw [show i + 1 - N - 1 = i - N by ring, show i + 1 - N + 1 = i + 1 + 1 - N by ring, hx.sub, hy.sub] at this
          omega
      have hT : ∃ i, b + 1 ≤ i ∧ i < b + 1 + N - 1 ∧ y i = w (i + 1) - 1 := by
        have : ∃ j, b + 1 ≤ j ∧ j < b + 1 + N - 1 ∧ y j < x (j + 1) := by
          obtain ⟨i, hi⟩ := hJ
          obtain ⟨k, k1, k2⟩ := rep (N := N) (by omega) i (b + 1)
          have h3 := sJ i hi k
          by_cases h : i + k * N < b + 1 + N - 1
          · exact ⟨_, k1, h, h3⟩
          · obtain ⟨i', i1, i2, i3⟩ := h2 _ h3
            exact ⟨i', by omega, by omega, i3⟩
        obtain ⟨j, j1, j2, j3⟩ := this
        have := c1 j j1 j2
        have := r.le (j + 1)
        exact ⟨j, j1, j2, by omega⟩
      have c0 : ∀ i, w i ≤ y i := fun i => by
        obtain ⟨k, k1, k2⟩ := rep (N := N) (by omega) i a
        have e3 := hw'.per_mul k i
        have e4 := hy.per_mul k i
        by_cases h : i + k * N < b + 1
        · have := p1 _ k1 h; have := hw (i + k * N); omega
        · have := p2 _ (not_lt.1 h) k2; have := hxy (i + k * N); omega
      obtain ⟨P, r2, _, hP⟩ := chain (by omega) hy hw' (b + 1) c0 c1 (Or.inr hT)
      have := hP hT
      exact Or.inl ⟨_, _, r.trans r2, ⟨1, by ring⟩, by nlinarith⟩
  · -- one nonstatic block
    have hns : ∃ u, x u < y u := by
      by_contra hh
      push Not at hh
      have e : ∀ n : ℕ, x (a + n) = x a + n := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          have := hw (a + n); have := hh (a + n); have := hx.lt (a + n)
          push_cast; rw [← add_assoc]; omega
      have := e N.toNat
      rw [Int.toNat_of_nonneg (by omega), hx.per] at this
      omega
    obtain ⟨u, hu⟩ := hns
    obtain ⟨i0, hi0⟩ := hJ
    obtain ⟨l, ⟨l1, l2⟩, lmin⟩ := Int.exists_least_of_bdd (P := fun z => u ≤ z ∧ y z < x (z + 1)) ⟨u, fun z hz => hz.1⟩
      (by obtain ⟨k, k1, _⟩ := rep (N := N) (by omega) i0 u; exact ⟨_, k1, sJ _ hi0 k⟩)
    obtain ⟨j, ⟨j1, j2⟩, jmax⟩ := Int.exists_greatest_of_bdd (P := fun z => z < u ∧ y z < x (z + 1)) ⟨u, fun z hz => hz.1.le⟩
      (by obtain ⟨k, _, k2⟩ := rep (N := N) (by omega) i0 (u - N); exact ⟨_, by omega, sJ _ hi0 k⟩)
    have hlj : l < j + N := by
      obtain ⟨i', i1, i2, i3⟩ := up j j2
      by_cases h : u ≤ i'
      · have := lmin i' ⟨h, i3⟩; omega
      · have := jmax i' ⟨by omega, i3⟩; omega
    have st : ∀ o, l < o → o ≤ j + N → y o = x o := fun o h h' => by
      by_contra hh
      have := hxy o
      exact hnu ⟨j, l, u, o, j2, l2, j1, l1, h, h', hu, by omega⟩
    have ins : ∀ o, j + 1 ≤ o → o < l → x (o + 1) ≤ y o := fun o h h' => by
      by_contra hh
      by_cases hou : u ≤ o
      · have := lmin o ⟨hou, by omega⟩; omega
      · have := jmax o ⟨by omega, by omega⟩; omega
    have hl : x l < y l := by
      by_cases h : l = u
      · rw [h]; exact hu
      · have e1 := ins (l - 1) (by omega) (by omega)
        have e2 := hy.lt (l - 1)
        rw [sub_add_cancel] at e1 e2; omega
    have hD : dsum N x y 0 ≤ (N - 1) * H := by
      have g1 : ∀ o, y o - x o ≤ H := fun o => by have := cut1 (by omega) hx hy l o; omega
      have g2 := cut2 hx hy j l l (l + 1) (by omega) le_rfl (by omega) (by omega)
      have := dsum_two hx hy H l (l + 1) (by omega) (by omega) g1
      nlinarith
    obtain ⟨k, k1, k2⟩ := rep (N := N) (by omega) a (l - N + 1)
    refine Good.start (k := k) ?_
    generalize a + k * N = a at k1 k2 ⊢
    obtain ⟨k, k3, k4⟩ := rep (N := N) (by omega) b j
    refine Good.congr (b := b + k * N) ?_ ⟨k, by ring⟩
    generalize b + k * N = b at k3 k4 ⊢
    have t1 : ∀ o, a ≤ o → o < j + 1 → x (o + 1) = x o + 1 := fun o h h' => by
      have e := st (o + N) (by omega) (by omega)
      rw [hx.per, hy.per] at e
      have := hw o; have := hx.lt o; omega
    by_cases hb : b = j
    · have r := directB (by omega) hx hy (j + 1) l a (by omega) (by omega) (by omega) ins hl l2
        (fun o h h' => st o h (by omega)) t1
      exact Or.inl ⟨_, _, r, ⟨0, by rw [hb]; ring⟩, by nlinarith⟩
    · have r := directA (by omega) hx hy (j + 1) l a b (by omega) (by omega) (by omega) (by omega) ins hl.le l2
        (fun o h h' => st o h (by omega)) t1
        (fun o h h' => by
          have := st (o + 1) (by omega) (by omega); have := hw o; have := hy.lt o; omega)
      exact Or.inl ⟨_, _, r, ⟨0, by ring⟩, by nlinarith⟩

/-! ## 5. Two special pairs of three particles -/

/-- Three particles: the positions of the labels `i - 2`, `i - 1`, `i`. -/
def At (L : ℤ) (w : ℤ → ℤ) (i p q r : ℤ) : Prop :=
  Cfg 3 L w ∧ w (i - 2) = p ∧ w (i - 1) = q ∧ w i = r

lemma At.top {w} {i p q r : ℤ} (h : At L w i p q r) (r' : ℤ) (h1 : r < r') (h2 : r' < p + L) :
    ∃ w', At L w' i p q r' ∧ Run 3 w i w' (i - 1) 0 := by
  obtain ⟨hw, rfl, rfl, rfl⟩ := h
  obtain ⟨w', s, e, c⟩ := move_pull (N := 3) (by norm_num) r' h1 (by
    rw [show i + 1 = i - 2 + 3 by ring, hw.per]; exact h2)
  exact ⟨w', ⟨s.cfg (by norm_num) hw, c _ (nd' (by omega) (by omega) (by omega)),
    c _ (nd' (by omega) (by omega) (by omega)), e⟩, s⟩

lemma At.mid {w} {i p q r : ℤ} (h : At L w i p q r) (q' : ℤ) (h1 : q < q') (h2 : q' < r) :
    ∃ w', At L w' i p q' r ∧ Run 3 w (i - 1) w' (i - 2) 0 := by
  obtain ⟨hw, rfl, rfl, rfl⟩ := h
  obtain ⟨w', s, e, c⟩ := move_pull (N := 3) (by norm_num) q' h1 (by rw [sub_add_cancel]; exact h2)
  exact ⟨w', ⟨s.cfg (by norm_num) hw, c _ (nd' (by omega) (by omega) (by omega)), e,
    c _ (nd' (by omega) (by omega) (by omega))⟩, s.cast (by ring) rfl⟩

lemma At.low {w} {i p q r : ℤ} (h : At L w i p q r) (p' : ℤ) (h1 : p < p') (h2 : p' < q) :
    ∃ w', At L w' i p' q r ∧ Run 3 w (i - 2) w' i 0 := by
  obtain ⟨hw, rfl, rfl, rfl⟩ := h
  obtain ⟨w', s, e, c⟩ := move_pull (N := 3) (by norm_num) p' h1 (by
    rw [show i - 2 + 1 = i - 1 by ring]; exact h2)
  exact ⟨w', ⟨s.cfg (by norm_num) hw, e, c _ (nd' (by omega) (by omega) (by omega)),
    c _ (nd' (by omega) (by omega) (by omega))⟩, (s.wrap 1).cast (by ring) rfl⟩

lemma At.eq {w y} {i p q r r' : ℤ} (h : At L w i p q r) (hy : At L y i r' p q) (hr : r = r' + L) :
    w = fun o => y (o + 1) := by
  obtain ⟨hw, h1, h2, h3⟩ := h
  obtain ⟨hy, h4, h5, h6⟩ := hy
  refine hw.ext (by norm_num) (hy.shift 1) (i - 2) (fun o ho ho' => ?_)
  have : o = i - 2 ∨ o = i - 1 ∨ o = i := by omega
  rcases this with h | h | h
  · rw [h, h1, show i - 2 + 1 = i - 1 by ring, h5]
  · rw [h, h2, sub_add_cancel, h6]
  · rw [h, h3, hr, ← h4, ← hy.per, show i - 2 + 3 = i + 1 by ring]

/-- `N = 3`, `L = 5`: the pair with a path of seven steps. -/
lemma five {x y} {i p : ℤ} (hx : At 5 x i p (p + 2) (p + 3)) (hy : At 5 y i (p + 1) (p + 2) (p + 3)) :
    Run 3 x (i - 1) (fun o => y (o + 1)) (i - 1) 1 := by
  have r1 := (Run.refl (N := 3) x (i - 1)).pass (by rw [sub_add_cancel, hx.2.2.1, hx.2.2.2]; ring)
  rw [sub_add_cancel] at r1
  obtain ⟨w1, c1, s1⟩ := hx.top (p + 4) (by omega) (by omega)
  obtain ⟨w2, c2, s2⟩ := c1.mid (p + 3) (by omega) (by omega)
  obtain ⟨w3, c3, s3⟩ := c2.low (p + 2) (by omega) (by omega)
  obtain ⟨w4, c4, s4⟩ := c3.top (p + 6) (by omega) (by omega)
  rw [← c4.eq hy (by ring)]
  exact ((((r1.trans s1).trans s2).trans s3).trans s4).cast rfl (by norm_num)

/-- `N = 3`: two sweeps. The label `i` is static, a wall, and has the pointer at both ends. -/
lemma two_sweeps {H : ℤ} {x y} (hH : 2 ≤ H) {i p : ℤ} (hx : At (3 + H) x i (p - 1 - H) (p - H) p)
    (hy : At (3 + H) y i (p - 2) (p - 1) p) : Run 3 x i (fun o => y (o + 1)) (i - 1) 0 := by
  obtain ⟨w1, c1, s1⟩ := hx.top (p + 1) (by omega) (by omega)
  obtain ⟨w2, c2, s2⟩ := c1.mid (p - 1) (by omega) (by omega)
  obtain ⟨w3, c3, s3⟩ := c2.low (p - 2) (by omega) (by omega)
  obtain ⟨w4, c4, s4⟩ := c3.top (p + H) (by omega) (by omega)
  obtain ⟨w5, c5, s5⟩ := c4.mid p (by omega) (by omega)
  obtain ⟨w6, c6, s6⟩ := c5.low (p - 1) (by omega) (by omega)
  obtain ⟨w7, c7, s7⟩ := c6.top (p + H + 1) (by omega) (by omega)
  rw [← c7.eq hy (by ring)]
  exact ((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).cast rfl (by norm_num)

/-! ## 6. The cases with a wall and with one block, and the upper bound -/

/-- With an element `i` of `J`: all labels static, or one nonstatic block, or two blocks. -/
lemma tri {x y} (hx : Cfg N L x) (hy : Cfg N L y) (hxy : ∀ i, x i ≤ y i) (i : ℤ) (hi : y i < x (i + 1))
    (hN : 0 < N) :
    (∀ o, y o = x o) ∨
    (∃ f l, i - N < f ∧ f ≤ l ∧ l ≤ i ∧ x f < y f ∧ x l < y l ∧ (∀ o, f ≤ o → o < l → x (o + 1) ≤ y o) ∧
      y l < x (l + 1) ∧ ∀ o, l < o → o < f + N → y o = x o) ∨
    ∃ u v j, i - N < u ∧ u ≤ j ∧ j < v ∧ v ≤ i ∧ y j < x (j + 1) ∧ x u < y u ∧ x v < y v := by
  by_cases h0 : ∀ o, y o = x o
  · exact Or.inl h0
  right
  by_cases h3 : ∃ u v j, i - N < u ∧ u ≤ j ∧ j < v ∧ v ≤ i ∧ y j < x (j + 1) ∧ x u < y u ∧ x v < y v
  · exact Or.inr h3
  left
  push Not at h0
  obtain ⟨u0, hu0⟩ := h0
  have hu : ∃ u, i - N < u ∧ u ≤ i ∧ x u < y u := by
    obtain ⟨k, k1, k2⟩ := rep hN u0 (i - N + 1)
    have e1 := hx.per_mul k u0
    have e2 := hy.per_mul k u0
    have := hxy u0
    exact ⟨u0 + k * N, by omega, by omega, by rw [e1, e2]; omega⟩
  obtain ⟨f, ⟨f1, f2, f3⟩, fmin⟩ := Int.exists_least_of_bdd
    (P := fun u => i - N < u ∧ u ≤ i ∧ x u < y u) ⟨i - N, fun z hz => hz.1.le⟩ hu
  obtain ⟨l, ⟨l1, l2, l3⟩, lmax⟩ := Int.exists_greatest_of_bdd
    (P := fun u => i - N < u ∧ u ≤ i ∧ x u < y u) ⟨i, fun z hz => hz.2.1⟩ hu
  have hfl := fmin l ⟨l1, l2, l3⟩
  have st : ∀ o, l < o → o < f + N → y o = x o := fun o h h' => by
    have := hxy o
    by_contra hh
    by_cases ho : o ≤ i
    · have := lmax o ⟨by omega, ho, by omega⟩; omega
    · have e1 := hx.sub o; have e2 := hy.sub o
      have := fmin (o - N) ⟨by omega, by omega, by omega⟩; omega
  refine ⟨f, l, f1, hfl, l2, f3, l3, fun o h h' => ?_, ?_, st⟩
  · by_contra hh
    exact h3 ⟨f, l, o, f1, h, h', l2, by omega, f3, l3⟩
  · by_cases h : l = i
    · rw [h]; exact hi
    · rw [← st (l + 1) (by omega) (by omega)]; exact hy.lt l

/-- Bound for the displacements with a wall `i` and a second element of `J`. -/
lemma wallbound {H : ℤ} {x y} (hx : Cfg N (N + H) x) (hy : Cfg N (N + H) y) (hN : 0 < N)
    (i i' e : ℤ) (h1 : i - N < i') (h2 : i' < i) (h3 : y i' < x (i' + 1)) (he : y i + 1 + e ≤ x (i + 1)) :
    dsum N x y 0 ≤ (N - 1) * (H - e) := by
  have g1 : ∀ o, y o - x o ≤ H - e := fun o => by have := cut1 hN hx hy i o; omega
  have e1 := hx.sub (i + 1)
  have e2 := hy.sub i
  have g2 := cut2 hx hy (i - N) i' i' (i' + 1) h1 le_rfl (by omega) (by omega)
  rw [show i - N + 1 = i + 1 - N by ring] at g2
  have := dsum_two hx hy (H - e) i' (i' + 1) (by omega) (by omega) g1
  nlinarith

/-- Case 2: there is a wall. -/
lemma case2 (hN : 3 ≤ N) {H : ℤ} {x y} (hx : Cfg N (N + H) x) (hy : Cfg N (N + H) y)
    (hxy : ∀ i, x i ≤ y i)
    (h2 : ∀ i, y i < x (i + 1) → ∃ i', i - N < i' ∧ i' < i ∧ y i' < x (i' + 1))
    (hw : ∃ o, y o + 2 ≤ x (o + 1)) (a b : ℤ) : Good N (N + H) x a y b := by
  obtain ⟨o0, ho0⟩ := hw
  obtain ⟨i, ⟨i1, i2⟩, imin⟩ := Int.exists_least_of_bdd (P := fun z => a ≤ z ∧ y z + 2 ≤ x (z + 1))
    ⟨a, fun z hz => hz.1⟩ (by
      obtain ⟨k, k1, _⟩ := rep (N := N) (by omega) o0 a
      exact ⟨_, k1, by rw [show o0 + k * N + 1 = o0 + 1 + k * N by ring, hx.per_mul, hy.per_mul]; omega⟩)
  have i3 : i < a + N := by
    by_contra hh
    have e1 := hx.sub (i + 1); have e2 := hy.sub i
    have := imin (i - N) ⟨by omega, by rw [show i - N + 1 = i + 1 - N by ring]; omega⟩
    omega
  have hJi : y i < x (i + 1) := by omega
  obtain ⟨i', j1, j2, j3⟩ := h2 i hJi
  have hD := wallbound hx hy (by omega) i i' 1 j1 j2 j3 (by omega)
  have hle : ∀ o, a ≤ o → o < i → x (o + 1) - 1 ≤ y o := fun o h h' => by
    by_contra hh; have := imin o ⟨h, by omega⟩; omega
  -- what follows if `D` is large
  have big : (N - 1) * (H - 2) < dsum N x y 0 →
      x (i + 1) = y i + 2 ∧ ∀ o, i - N < o → o < i → x (o + 1) - 1 ≤ y o := fun hb => by
    constructor
    · by_contra hh
      have := wallbound hx hy (by omega) i i' 2 j1 j2 j3 (by omega); omega
    · intro o h h'
      by_contra hh
      have e1 := hx.sub (i + 1)
      have e2 := hy.sub i
      have c2 : ∀ u v, i - N < u → u ≤ o → o < v → v ≤ i → (y u - x u) + (y v - x v) ≤ H - 2 :=
        fun u v p1 p2 p3 p4 => by
          have := cut2 hx hy (i - N) o u v p1 p2 p3 (by omega)
          rw [show i - N + 1 = i + 1 - N by ring] at this; omega
      have g1 : ∀ u, y u - x u ≤ H - 2 := fun u => by
        obtain ⟨k, k1, k2⟩ := rep (N := N) (by omega) u (i - N + 1)
        have f1 := hx.per_mul k u; have f2 := hy.per_mul k u
        by_cases hu : u + k * N ≤ o
        · have := c2 _ i (by omega) hu h' le_rfl; have := hxy i; omega
        · have := c2 o _ h le_rfl (not_le.1 hu) (by omega); have := hxy o; omega
      have := dsum_two hx hy (H - 2) o i h' (by omega) g1
      have := c2 o i h le_rfl h' le_rfl
      nlinarith
  -- two nonstatic blocks
  have two : ∀ u v j, i - N < u → u ≤ j → j < v → v ≤ i → y j < x (j + 1) → x u < y u → x v < y v →
      3 ≤ H ∧ dsum N x y 0 ≤ (N - 2) * (H - 2) + (H - 1) := fun u v j p1 p2 p3 p4 p5 p6 p7 => by
    have e1 := hx.sub (i + 1)
    have e2 := hy.sub i
    have c2 : ∀ u v, i - N < u → u ≤ j → j < v → v ≤ i → (y u - x u) + (y v - x v) ≤ H - 1 :=
      fun u v p1 p2 p3 p4 => by
        have := cut2 hx hy (i - N) j u v p1 p2 p3 (by omega)
        rw [show i - N + 1 = i + 1 - N by ring] at this; omega
    have g0 := c2 u v p1 p2 p3 p4
    have g1 : ∀ u, y u - x u ≤ H - 2 := fun u' => by
      obtain ⟨k, k1, k2⟩ := rep (N := N) (by omega) u' (i - N + 1)
      have f1 := hx.per_mul k u'; have f2 := hy.per_mul k u'
      by_cases hu : u' + k * N ≤ j
      · have := c2 _ v (by omega) hu p3 p4; omega
      · have := c2 u _ p1 p2 (not_le.1 hu) (by omega); omega
    have := dsum_two hx hy (H - 2) u v (by omega) (by omega) g1
    exact ⟨by omega, by nlinarith⟩
  have hH1 : ∀ o, y o - x o ≤ H - 1 := fun o => by have := cut1 (by omega) hx hy i o; omega
  have hH0 : 1 ≤ H := by have := hH1 a; have := hxy a; omega
  obtain ⟨k, k1, k2⟩ := rep (N := N) (by omega) (b - 1) a
  refine Good.congr (b := (b - 1 + k * N) + 1) ?_ ⟨k, by ring⟩
  generalize b - 1 + k * N = c at k1 k2 ⊢
  have ext0 : (∀ o, y o = x o) → y = x := fun h => funext h
  have ds0 : (∀ o, y o = x o) → dsum N x y 0 = 0 := fun h => by simp [dsum, h]
  by_cases hic : i ≤ c
  · have r := turn_wall (by omega) hx hy hxy a i c i1 i3 i2 hle hic (by omega)
    by_cases hs : N = 3 ∧ c = a + 2 ∧ 2 * H - 2 ≤ dsum N x y 0
    · -- (R2)
      obtain ⟨rfl, rfl, hs⟩ := hs
      obtain ⟨he, hU⟩ := big (by omega)
      rcases tri hx hy hxy i hJi (by omega) with h | ⟨f, l, f1, f2, f3, f4, f5, f6, f7, st⟩ |
          ⟨u, v, j, p1, p2, p3, p4, p5, p6, p7⟩
      · rw [ext0 h]
        have := ds0 h
        rw [ext0 h] at this
        exact Or.inl ⟨0, a, .refl _ _, ⟨-1, by ring⟩, by omega⟩
      · have hn := dsum_block hx hy (H - 1) f l f2 (by omega) hH1 st
        have hf := hH1 f
        have hn1 : f < l := by
          by_contra hh
          rw [show l - f + 1 = 1 by omega] at hn; omega
        have st' : ∀ o, i - 3 < o → o < f → y o = x o := fun o h h' => by
          have e := st (o + 3) (by omega) (by omega)
          rw [hx.per, hy.per] at e; omega
        by_cases hal : a ≤ l
        · by_cases hfa : f ≤ a
          · have r := directA (by omega) hx hy f l a a f2 (by omega) hal hfa f6 f5.le f7 st
              (fun o _ _ => by omega) (fun o _ _ => by omega)
            exact Or.inl ⟨_, _, r, ⟨-1, by ring⟩, by omega⟩
          · have r := directB (by omega) hx hy f l a f2 (by omega) hal f6 f5 f7 st
              (fun o h h' => by
                have := st' o (by omega) h'; have := hU o (by omega) (by omega); have := hx.lt o; omega)
            exact Or.inl ⟨_, _, r, ⟨-1, by omega⟩, by omega⟩
        · obtain rfl : a = i := by omega
          obtain rfl : l = a - 1 := by omega
          obtain rfl : f = a - 2 := by omega
          have e0 := st a (by omega) (by omega)
          have e1 := dsum_three hx hy (a - 2)
          rw [show a - 2 + 1 = a - 1 by ring, show a - 2 + 2 = a by ring] at e1
          have e2 := hH1 (a - 1)
          have e3 := hx.sub (a + 1); have e4 := hy.sub (a + 1)
          have e5 := hx.sub (a + 2); have e6 := hy.sub (a + 2)
          rw [show a + 1 - 3 = a - 2 by ring] at e3 e4
          rw [show a + 2 - 3 = a - 1 by ring] at e5 e6
          have e7 := hy.lt (a - 1)
          rw [sub_add_cancel] at e7
          have e8 := hx.lt (a + 1)
          rw [show a + 1 + 1 = a + 2 by ring] at e8
          have e9 := hy.lt (a - 2)
          rw [show a - 2 + 1 = a - 1 by ring] at e9
          have e10 := f6 (a - 2) (by omega) (by omega)
          rw [show a - 2 + 1 = a - 1 by ring] at e10
          have r := two_sweeps (i := a) (p := x a) (by omega) ⟨hx, by omega, by omega, rfl⟩
            ⟨hy, by omega, by omega, e0⟩
          exact Or.inr ⟨_, _, r, ⟨-1, by ring⟩, by omega⟩
      · have := two u v j p1 p2 p3 p4 p5 p6 p7; omega
    · refine Or.inr ⟨_, _, r, ⟨0, by ring⟩, ?_⟩
      by_cases h3 : N = 3
      · subst h3; omega
      · have : 4 ≤ N := by omega
        nlinarith
  · by_cases hs : (c + N - a) + (dsum N x y 0 + (N + H)) < N * (N + H - N) + 2 * N - 3
    · have r := turn_wall (by omega) hx hy hxy a i (c + N) i1 i3 i2 hle (by omega) (by omega)
      exact Or.inr ⟨_, _, r, ⟨1, by ring⟩, hs⟩
    -- (R1)
    have ht : N * H - H - 3 - (c - a) ≤ dsum N x y 0 := by nlinarith
    by_cases hc2 : c = a + N - 2
    · obtain rfl : i = a + N - 1 := by omega
      obtain ⟨P, r, hP, _⟩ := chain (by omega) hy hx a hxy (fun o h h' => hle o h h')
        (Or.inl (by rw [sub_add_cancel] at hJi; exact hJi))
      exact Or.inl ⟨_, _, r, ⟨0, by omega⟩, by nlinarith⟩
    have hc3 : c ≤ a + N - 3 := by omega
    obtain ⟨he, hU⟩ := big (by nlinarith)
    rcases tri hx hy hxy i hJi (by omega) with h | ⟨f, l, f1, f2, f3, f4, f5, f6, f7, st⟩ |
        ⟨u, v, j, p1, p2, p3, p4, p5, p6, p7⟩
    · have e := ds0 h
      have r := pass_up' (N := N) (w := x) a (c + 1) (by omega) (fun o h1 h2 => by
        have := hle o h1 (by omega); have := h o; have := hx.lt o; omega)
      refine Or.inl ⟨_, _, by rw [ext0 h]; exact r, ⟨0, by ring⟩, ?_⟩
      have := hH1 i; have := h i
      nlinarith
    · have hn := dsum_block hx hy (H - 1) f l f2 (by omega) hH1 st
      have hf := hH1 f
      have st' : ∀ o, i - N < o → o < f → y o = x o := fun o h h' => by
        have e := st (o + N) (by omega) (by omega)
        rw [hx.per, hy.per] at e; omega
      have t1 : ∀ o, a ≤ o → o < f → x (o + 1) = x o + 1 := fun o h h' => by
        have := st' o (by omega) h'; have := hU o (by omega) (by omega); have := hx.lt o; omega
      by_cases hal : a ≤ l
      · by_cases hfb : f ≤ c + 1
        · have r := directA (by omega) hx hy f l a (c + 1) f2 (by omega) hal hfb f6 f5.le f7 st t1
            (fun o h h' => by
              have := st (o + 1) (by omega) (by omega); have := hU o (by omega) (by omega)
              have := hy.lt o; omega)
          exact Or.inl ⟨_, _, r, ⟨0, by ring⟩, by nlinarith⟩
        · by_cases hfb' : f = c + 2
          · have r := directB (by omega) hx hy f l a f2 (by omega) hal f6 f5 f7 st t1
            exact Or.inl ⟨_, _, r, ⟨0, by omega⟩, by nlinarith⟩
          · exfalso
            have : c + 3 ≤ f := by omega
            have : 0 ≤ (N - 1 - (l - f + 1)) * (H - 2) := mul_nonneg (by omega) (by omega)
            nlinarith
      · have : 0 ≤ (N - 1 - (l - f + 1)) * (H - 2) := mul_nonneg (by omega) (by omega)
        have hN3 : N = 3 := by nlinarith
        subst hN3
        obtain rfl : f = l := by
          by_contra hh; have : l - f + 1 = 2 := by omega
          rw [this] at hn; omega
        rw [show f - f + 1 = 1 by ring] at hn
        obtain rfl : f = i - 2 := by omega
        obtain rfl : a = i - 1 := by omega
        obtain rfl : H = 2 := by omega
        have q1 := hU (i - 2) (by omega) (by omega)
        have q2 := hU (i - 1) (by omega) (by omega)
        have q3 := st (i - 1) (by omega) (by omega)
        have q4 := st i (by omega) (by omega)
        have q5 := hy.lt (i - 2)
        have q6 := hy.lt (i - 1)
        rw [show i - 2 + 1 = i - 1 by ring] at q1 q5
        rw [sub_add_cancel] at q2 q6
        have r := five (i := i) (p := x (i - 2)) ⟨hx, rfl, by omega, by omega⟩
          ⟨hy, by omega, by omega, by omega⟩
        exact Or.inr ⟨_, _, r, ⟨0, by omega⟩, by omega⟩
    · obtain ⟨q1, q2⟩ := two u v j p1 p2 p3 p4 p5 p6 p7
      have hN3 : N = 3 := by nlinarith
      subst hN3
      obtain rfl : c = a := by omega
      have h0 : ∀ o, x o < y o := fun o => by
        by_contra hh
        obtain ⟨k, k1, k2⟩ := rep (N := 3) (by omega) o (i - 2)
        have e1 := hx.per_mul k o
        have e2 := hy.per_mul k o
        have h6 := dsum_three hx hy (i - 2)
        rw [show i - 2 + 1 = i - 1 by ring, show i - 2 + 2 = i by ring] at h6
        have h7 := hxy o
        have c2 := cut2 hx hy (i - 3) j u v p1 p2 p3 (by omega)
        have e3 := hx.sub (i + 1); have e4 := hy.sub i
        rw [show i - 3 + 1 = i + 1 - 3 by ring] at c2
        have ho : o + k * 3 = i - 2 ∨ o + k * 3 = i - 1 ∨ o + k * 3 = i := by omega
        have hu : u = i - 2 ∨ u = i - 1 := by omega
        have hv : v = i - 1 ∨ v = i := by omega
        rcases ho with ho | ho | ho <;> rcases hu with hu | hu <;> rcases hv with hv | hv <;>
          rw [ho] at e1 e2 <;> rw [hu, hv] at c2 <;> rw [hu] at p6 <;> rw [hv] at p7 <;> omega
      obtain ⟨P, a', r, h1, h3⟩ := three hx hy c h0 h2 ⟨i, hJi⟩
      exact Or.inl ⟨P, a', r, h1, by omega⟩

/-- Case 1: one block. -/
lemma case1 (hN : 3 ≤ N) {H : ℤ} {x y} (hx : Cfg N (N + H) x) (hy : Cfg N (N + H) y)
    (j : ℤ) (hj : y j < x (j + 1)) (h1 : ∀ i, j - N < i → i < j → x (i + 1) ≤ y i) (a b : ℤ) :
    Good N (N + H) x a y b ∨
    ((∀ o, a ≤ o → o < a + N → x o = x a + (o - a)) ∧ (∀ o, y o = x o + H) ∧ N ∣ b - (a - 2) ∧
      ∃ P b', Run N x a y b' P ∧ N ∣ b' - b ∧ P + dsum N x y 0 = N * H + 2 * N - 3) := by
  obtain ⟨k, k1, k2⟩ := rep (N := N) (by omega) a (j - N + 1)
  have g1 : ∀ o, y o - x o ≤ H := fun o => by have := cut1 (by omega) hx hy j o; omega
  have hjj := h1 (j - 1) (by omega) (by omega)
  have hjj' := hy.lt (j - 1)
  rw [sub_add_cancel] at hjj hjj'
  obtain ⟨k', k3, k4⟩ := rep (N := N) (by omega) b (j - N)
  have g0 := dsum_one hx hy (by omega) H j g1
  have gj := g1 j
  by_cases hb : b + k' * N = j - N
  · have r := directB (by omega) hx hy (j - N + 1) j (a + k * N) (by omega) (by omega) (by omega)
      (fun i h h' => h1 i (by omega) h') (by omega) hj (fun o _ _ => by omega) (fun o _ _ => by omega)
    exact Or.inl (Or.inl ⟨_, _, r.start, ⟨k', by linarith⟩, by nlinarith⟩)
  · have r := (directA (by omega) hx hy (j - N + 1) j (a + k * N) (b + k' * N) (by omega) (by omega) (by omega)
      (by omega) (fun i h h' => h1 i (by omega) h') (by omega) hj (fun o _ _ => by omega) (fun o _ _ => by omega)
      (fun o _ _ => by omega)).start
    by_cases hs : a + k * N = j - N + 1 ∧ b + k' * N = j - 1 ∧ dsum N x y 0 = N * H
    · obtain ⟨s1, s2, s3⟩ := hs
      have g2 : ∀ o, y o = x o + H := fun o => by
        have := dsum_one hx hy (by omega) H o g1; have := g1 o; nlinarith
      refine Or.inr ⟨fun o h h' => ?_, g2, ⟨k - k' + 1, by linarith⟩, _, _, r, ⟨k', by ring⟩, by nlinarith⟩
      have e1 := hx.per_mul k o
      have e2 := hx.per_mul k a
      have e3 := hx.add_le' (i := a) (j := o) h
      have e4 := hx.add_le' (i := o + k * N) (j := j) (by omega)
      have e5 := hx.sub (j + 1)
      rw [show j + 1 - N = a + k * N by omega] at e5
      have := g2 j
      omega
    · refine Or.inl (Or.inl ⟨_, _, r, ⟨k', by ring⟩, ?_⟩)
      by_cases h3 : dsum N x y 0 = N * H
      · have : ¬ (a + k * N = j - N + 1 ∧ b + k' * N = j - 1) := fun h => hs ⟨h.1, h.2, h3⟩
        rw [h3, show N + H - N = H by ring]
        generalize N * H = q
        omega
      · have : dsum N x y 0 < N * H := lt_of_le_of_ne (by nlinarith) h3
        nlinarith

/-- The upper bound: every pair has a path shorter than the formula, except the packed pair. -/
theorem upper (hN : 3 ≤ N) {H : ℤ} (hH : 1 ≤ H) {x y} (hx : Cfg N (N + H) x) (hy : Cfg N (N + H) y)
    (hxy : ∀ i, x i ≤ y i) (hJ : ∃ i, y i < x (i + 1)) (a b : ℤ) :
    Good N (N + H) x a y b ∨
    ((∀ o, a ≤ o → o < a + N → x o = x a + (o - a)) ∧ (∀ o, y o = x o + H) ∧ N ∣ b - (a - 2) ∧
      ∃ P b', Run N x a y b' P ∧ N ∣ b' - b ∧ P + dsum N x y 0 = N * H + 2 * N - 3) := by
  by_cases h2 : ∀ i, y i < x (i + 1) → ∃ i', i - N < i' ∧ i' < i ∧ y i' < x (i' + 1)
  · left
    by_cases hw : ∃ o, y o + 2 ≤ x (o + 1)
    · exact case2 hN hx hy hxy h2 hw a b
    · push Not at hw
      exact case3 hN (by omega) hx hy hxy hJ h2 (fun o => by have := hw o; omega) a b
  · push Not at h2
    obtain ⟨j, hj, h⟩ := h2
    exact case1 hN hx hy j hj h a b

end labels

/-! ## 7. The ring and the labels -/

variable {N L : ℕ}

/-- The state of the ring that belongs to positions `w` and a label `a`. -/
def proj (L : ℕ) (w : ℤ → ℤ) (a : ℤ) : State L := ⟨Set.range fun i => ((w i : ℤ) : ZMod L), ((w a : ℤ) : ZMod L)⟩

lemma Cfg.sm {N L : ℤ} {w} (hw : Cfg N L w) : StrictMono w := strictMono_int_of_lt_succ hw.lt

lemma cast_eq {p q : ℤ} : ((p : ℤ) : ZMod L) = (q : ZMod L) ↔ ∃ k, q = p + k * L := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by linarith [mul_comm (L : ℤ) k]⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by rw [hk]; ring⟩

lemma mem_proj {w} (hw : Cfg N L w) (a p : ℤ) : ((p : ℤ) : ZMod L) ∈ (proj L w a).sites ↔ ∃ i, w i = p := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨k, hk⟩ := cast_eq.1 hi
    exact ⟨i + k * N, by rw [hw.per_mul, hk]⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩

lemma free {N L : ℤ} {w} (hw : Cfg N L w) {a : ℤ} (h : w a + 1 < w (a + 1)) : ¬ ∃ i, w i = w a + 1 := by
  rintro ⟨i, hi⟩
  have h1 := hw.sm.lt_iff_lt.1 (show w a < w i by omega)
  have h2 := hw.sm.lt_iff_lt.1 (show w i < w (a + 1) by omega)
  omega

lemma advance_free (hN : 2 ≤ N) {w} (hw : Cfg N L w) {a : ℤ} (h : w a + 1 < w (a + 1)) :
    (proj L w a).advance = proj L (bump N w a) a := by
  have hb := hw.bump (by omega) h
  have h1 : (proj L w a).ptr + 1 = ((w a + 1 : ℤ) : ZMod L) := by simp [proj]
  have h2 : ¬ (proj L w a).ptr + 1 ∈ (proj L w a).sites := by rw [h1, mem_proj hw]; exact free hw h
  ext z
  · obtain ⟨p, rfl⟩ := ZMod.intCast_surjective z
    rw [mem_proj hb]
    unfold State.advance
    simp only [if_neg h2, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    rw [mem_proj hw, h1]
    show ((p : ZMod L) = ((w a + 1 : ℤ) : ZMod L) ∨ _ ∧ ¬ (p : ZMod L) = ((w a : ℤ) : ZMod L)) ↔ _
    constructor
    · rintro (h3 | ⟨⟨i, rfl⟩, h3⟩)
      · obtain ⟨k, hk⟩ := cast_eq.1 h3.symm
        refine ⟨a + k * N, ?_⟩
        rw [bump, if_pos ⟨k, by ring⟩, hw.per_mul, hk]; ring
      · refine ⟨i, bump_of_nd fun ⟨k, hk⟩ => h3 ?_⟩
        rw [show i = a + k * N by linarith, hw.per_mul]; simp
    · rintro ⟨i, rfl⟩
      by_cases h3 : (N : ℤ) ∣ i - a
      · left
        obtain ⟨k, hk⟩ := h3
        rw [bump, if_pos ⟨k, hk⟩, show i = a + k * N by linarith, hw.per_mul]; simp
      · right
        rw [bump_of_nd h3]
        refine ⟨⟨i, rfl⟩, fun h4 => h3 ?_⟩
        obtain ⟨k, hk⟩ := cast_eq.1 h4.symm
        rw [← hw.per_mul] at hk
        have := hw.sm.injective hk
        exact ⟨k, by rw [this]; ring⟩
  · show (proj L w a).ptr + 1 = ((bump N w a a : ℤ) : ZMod L)
    rw [h1, bump_self]

lemma advance_touch {w} (hw : Cfg N L w) {a : ℤ} (h : w (a + 1) = w a + 1) :
    (proj L w a).advance = proj L w (a + 1) := by
  have h1 : (proj L w a).ptr + 1 = ((w a + 1 : ℤ) : ZMod L) := by simp [proj]
  have h2 : (proj L w a).ptr + 1 ∈ (proj L w a).sites := by rw [h1, mem_proj hw]; exact ⟨_, h⟩
  unfold State.advance
  rw [if_pos h2, h1, ← h]; rfl

lemma precedes {w} (hw : Cfg N L w) (a : ℤ) : Precedes (proj L w a).sites ((w (a - 1) : ℤ) : ZMod L) ((w a : ℤ) : ZMod L) := by
  have h0 := hw.lt (a - 1)
  rw [sub_add_cancel] at h0
  have h1 : (((w a - w (a - 1)).toNat : ℕ) : ℤ) = w a - w (a - 1) := Int.toNat_of_nonneg (by omega)
  refine ⟨⟨a - 1, rfl⟩, (w a - w (a - 1)).toNat, by omega, ?_, fun j hj hj' => ?_⟩
  · rw [← Int.cast_natCast (R := ZMod L), h1]; push_cast; ring
  · rw [show ((w (a - 1) : ℤ) : ZMod L) + (j : ZMod L) = ((w (a - 1) + j : ℤ) : ZMod L) by push_cast; ring, mem_proj hw]
    rintro ⟨i, hi⟩
    have h2 := hw.sm.lt_iff_lt.1 (show w (a - 1) < w i by omega)
    have h3 := hw.sm.lt_iff_lt.1 (show w i < w a by omega)
    omega

lemma Precedes.unique {S : Set (ZMod L)} {q q' p : ZMod L} (h : Precedes S q p) (h' : Precedes S q' p) : q = q' := by
  obtain ⟨h1, k, k1, k2, k3⟩ := h
  obtain ⟨h1', k', k1', k2', k3'⟩ := h'
  rcases lt_trichotomy k k' with hk | rfl | hk
  · refine absurd h1 ?_
    have := k3' (k' - k) (by omega) (by omega)
    rwa [Nat.cast_sub hk.le, ← add_sub_assoc, k2', ← k2, add_sub_cancel_right] at this
  · exact add_right_cancel (k2.trans k2'.symm)
  · refine absurd h1' ?_
    have := k3 (k - k') (by omega) (by omega)
    rwa [Nat.cast_sub hk.le, ← add_sub_assoc, k2, ← k2', add_sub_cancel_right] at this

lemma proj_sites (w : ℤ → ℤ) (a b : ℤ) : (proj L w a).sites = (proj L w b).sites := rfl

/-- Every step of the ring from a state with labels is one of four steps of the labels. -/
lemma step_iff (hN : 2 ≤ N) {w} (hw : Cfg N L w) (a : ℤ) (t : State L) : Step (proj L w a) t ↔
    (w a + 1 < w (a + 1) ∧ (t = proj L (bump N w a) a ∨ t = proj L (bump N w a) (a - 1))) ∨
    (w (a + 1) = w a + 1 ∧ (t = proj L w (a + 1) ∨ t = proj L w a)) := by
  have key : ∀ v, Cfg N L v → ∀ c, (t.sites = (proj L v c).sites ∧ Precedes t.sites t.ptr (proj L v c).ptr) ↔
      t = proj L v (c - 1) := fun v hv c => by
    constructor
    · rintro ⟨h1, h2⟩
      rw [h1] at h2
      ext1
      · rw [h1]; rfl
      · exact h2.unique (precedes hv c)
    · rintro rfl; exact ⟨rfl, precedes hv c⟩
  have h0 := hw.lt a
  by_cases h : w a + 1 < w (a + 1)
  · unfold Step
    rw [advance_free hN hw h, key _ (hw.bump (by omega) h)]
    constructor
    · intro h; exact Or.inl ⟨by assumption, h⟩
    · rintro (⟨_, h'⟩ | ⟨h', _⟩)
      · exact h'
      · omega
  · have h' : w (a + 1) = w a + 1 := by omega
    unfold Step
    rw [advance_touch hw h', key _ hw, add_sub_cancel_right]
    constructor
    · intro h; exact Or.inr ⟨h', h⟩
    · rintro (⟨h'', _⟩ | ⟨_, h''⟩)
      · omega
      · exact h''

lemma proj_congr {w} (hw : Cfg N L w) {a b : ℤ} (h : (N : ℤ) ∣ a - b) : proj L w a = proj L w b := by
  obtain ⟨k, hk⟩ := h
  ext1
  · rfl
  · show ((w a : ℤ) : ZMod L) = ((w b : ℤ) : ZMod L)
    rw [show a = b + k * N by linarith, hw.per_mul]; simp

lemma dsum_bump (hN : 0 < N) {x w} (hx : Cfg N L x) (hw : Cfg N L w) {a : ℤ} (hb : Cfg N L (bump N w a)) :
    dsum N x (bump N w a) 0 = dsum N x w 0 + 1 := by
  rw [← dsum_eq hx hb (by omega) a, ← dsum_eq hx hw (by omega) a]
  unfold dsum
  rw [Int.toNat_natCast]
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have : ∀ k ∈ Finset.range n, bump ((n + 1 : ℕ) : ℤ) w a (a + ((k + 1 : ℕ) : ℤ)) - x (a + ((k + 1 : ℕ) : ℤ)) =
      w (a + ((k + 1 : ℕ) : ℤ)) - x (a + ((k + 1 : ℕ) : ℤ)) := fun k hk => by
    rw [Finset.mem_range] at hk
    rw [bump_of_nd]; rw [add_sub_cancel_left]; exact nd (by omega) (by omega)
  rw [Finset.sum_congr rfl this]
  simp only [Nat.cast_zero, add_zero, bump_self]
  ring

/-- A run of the labels gives a path of the ring with (displacements) + (passes) steps. -/
lemma Run.path (hN : 2 ≤ N) {w a w' a' P} (hw : Cfg N L w) (h : Run N w a w' a' P) :
    ∃ n : ℕ, Path (proj L w a) n (proj L w' a') ∧ (n : ℤ) = P + dsum N w w' 0 := by
  induction h with
  | refl => exact ⟨0, .refl, by simp [dsum]⟩
  | @adv w' a' P r h ih =>
    obtain ⟨n, p, hn⟩ := ih
    have hw' := r.cfg (by omega) hw
    refine ⟨n + 1, p.step ((step_iff hN hw' _ _).2 (Or.inl ⟨h, Or.inl rfl⟩)), ?_⟩
    rw [dsum_bump (by omega) hw hw' (hw'.bump (by omega) h)]; push_cast; omega
  | @pull w' a' P r h ih =>
    obtain ⟨n, p, hn⟩ := ih
    have hw' := r.cfg (by omega) hw
    refine ⟨n + 1, p.step ((step_iff hN hw' _ _).2 (Or.inl ⟨h, Or.inr rfl⟩)), ?_⟩
    rw [dsum_bump (by omega) hw hw' (hw'.bump (by omega) h)]; push_cast; omega
  | @pass w' a' P r h ih =>
    obtain ⟨n, p, hn⟩ := ih
    have hw' := r.cfg (by omega) hw
    exact ⟨n + 1, p.step ((step_iff hN hw' _ _).2 (Or.inr ⟨h, Or.inl rfl⟩)), by push_cast; omega⟩
  | @wrap w' a' P k r ih =>
    obtain ⟨n, p, hn⟩ := ih
    refine ⟨n, ?_, hn⟩
    rwa [proj_congr (r.cfg (by omega) hw) (b := a') ⟨k, by ring⟩]

/-! ## 8. Every state has labels -/

lemma exists_labels (hN : 0 < N) (hL : 0 < L) (s : State L) (hs : Valid N s) : ∃ w a, Cfg N L w ∧ s = proj L w a := by
  classical
  have : NeZero L := ⟨hL.ne'⟩
  obtain ⟨h1, h2⟩ := hs
  have hfin : s.sites.Finite := Set.toFinite _
  set T : Finset ℕ := hfin.toFinset.image ZMod.val with hT
  have hcard : T.card = N := by
    rw [hT, Finset.card_image_of_injective _ (ZMod.val_injective L), ← Set.ncard_eq_toFinset_card s.sites hfin, h1]
  have hlt : ∀ n ∈ T, n < L := fun n hn => by
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.1 hn; exact ZMod.val_lt z
  let e := T.orderEmbOfFin hcard
  have hm : ∀ i : ℤ, (i % N).toNat < N := fun i => by
    have := Int.emod_nonneg i (show (N : ℤ) ≠ 0 by omega)
    have := Int.emod_lt_of_pos i (show (0 : ℤ) < N by omega)
    omega
  let w : ℤ → ℤ := fun i => (e ⟨(i % N).toNat, hm i⟩ : ℤ) + i / N * L
  have hw : Cfg N L w := by
    constructor
    · intro i
      have a1 := Int.emod_nonneg i (show (N : ℤ) ≠ 0 by omega)
      have a2 := Int.emod_lt_of_pos i (show (0 : ℤ) < N by omega)
      have a3 := Int.emod_add_mul_ediv i N
      have b1 := hlt _ (T.orderEmbOfFin_mem hcard ⟨(i % N).toNat, hm i⟩)
      by_cases hi : i % N + 1 < N
      · have c1 : (i + 1) / N = i / N := by
          rw [Int.ediv_eq_iff_of_pos (by omega)]; constructor <;> nlinarith
        have c2 : (i + 1) % N = i % N + 1 := by
          have := Int.emod_add_mul_ediv (i + 1) N; rw [c1] at this; omega
        have c3 : e ⟨(i % N).toNat, hm i⟩ < e ⟨((i + 1) % N).toNat, hm (i + 1)⟩ := by
          apply (T.orderEmbOfFin hcard).strictMono; rw [Fin.mk_lt_mk]; omega
        show (e _ : ℤ) + i / N * L < (e _ : ℤ) + (i + 1) / N * L
        rw [c1]; omega
      · have c1 : (i + 1) / N = i / N + 1 := by
          rw [Int.ediv_eq_iff_of_pos (by omega)]; constructor <;> nlinarith
        show (e _ : ℤ) + i / N * L < (e _ : ℤ) + (i + 1) / N * L
        rw [c1, add_mul]
        have : (e ⟨(i % N).toNat, hm i⟩ : ℤ) < L := by exact_mod_cast b1
        omega
    · intro i
      show (e _ : ℤ) + (i + N) / N * L = (e _ : ℤ) + i / N * L + L
      have c1 : (i + N) / N = i / N + 1 := Int.add_ediv_of_dvd_right (dvd_refl _) |>.trans (by rw [Int.ediv_self (by omega)])
      simp only [Int.add_emod_right, c1]; ring
  have hr : ∀ z : ZMod L, z ∈ s.sites ↔ ∃ i, ((w i : ℤ) : ZMod L) = z := fun z => by
    constructor
    · intro hz
      have : z.val ∈ Set.range (T.orderEmbOfFin hcard) := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨z, by simpa using hz, rfl⟩)
      obtain ⟨⟨m, hm'⟩, hm2⟩ := this
      refine ⟨m, ?_⟩
      have d1 : (m : ℤ) % N = m := Int.emod_eq_of_lt (by omega) (by omega)
      have d2 : (m : ℤ) / N = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
      show (((e ⟨((m : ℤ) % N).toNat, hm m⟩ : ℕ) : ℤ) + (m : ℤ) / N * L : ℤ) = z
      simp only [d1, d2, Int.toNat_natCast]
      rw [show e ⟨m, _⟩ = z.val from hm2]; simp
    · rintro ⟨i, rfl⟩
      obtain ⟨z, hz, hz'⟩ := Finset.mem_image.1 (T.orderEmbOfFin_mem hcard ⟨(i % N).toNat, hm i⟩)
      have : ((w i : ℤ) : ZMod L) = z := by
        show (((e ⟨(i % N).toNat, hm i⟩ : ℕ) : ℤ) + i / N * L : ℤ) = z
        rw [show e ⟨(i % N).toNat, hm i⟩ = z.val from hz'.symm]; simp
      rw [this]; simpa using hz
  obtain ⟨a, ha⟩ := (hr _).1 h2
  refine ⟨w, a, hw, ?_⟩
  ext z
  · exact hr z
  · exact ha.symm

/-- The least numbering of the target. -/
lemma exists_numbering {N L : ℤ} (hN : 0 < N) (hL : 0 < L) {x y} (hx : Cfg N L x) (hy : Cfg N L y) :
    ∃ s, (∀ i, x i ≤ y (i + s)) ∧ ∃ i, y (i + s) < x (i + 1) := by
  obtain ⟨s, h1, h2⟩ := Int.exists_least_of_bdd (P := fun s => ∀ i, x i ≤ y (i + s))
    ⟨min 0 (x 0 - y 0), fun s hs => by
      have := hs 0
      rw [zero_add] at this
      rcases le_total 0 s with h | h
      · omega
      · have := hy.add_le' h; omega⟩
    ⟨(|x 0 - y 0| + 1) * N, fun i => by
      obtain ⟨k, k1, k2⟩ := rep hN i 0
      have e1 := hx.per_mul k i
      have e2 := hy.per_mul k i
      have e3 := hy.add_le' k1
      have e4 := hx.sm.lt_iff_lt.2 k2
      rw [hx.per] at e4
      rw [hy.per_mul]
      have : |x 0 - y 0| ≤ |x 0 - y 0| * L := le_mul_of_one_le_right (abs_nonneg _) hL
      have := le_abs_self (x 0 - y 0)
      nlinarith⟩
  refine ⟨s, h1, ?_⟩
  by_contra hh
  push Not at hh
  have := h2 (s - 1) (fun i => by have := hh (i - 1); rwa [sub_add_cancel, show i - 1 + s = i + (s - 1) by ring] at this)
  omega

/-! ## 9. Packed configurations -/

/-- The labels `0, ..., N - 1` are at `c, ..., c + N - 1`. -/
def pack (N L : ℕ) (c : ℤ) : ℤ → ℤ := fun i => c + i % N + i / N * L

lemma pack_of {c j : ℤ} (h0 : 0 ≤ j) (h1 : j < N) : pack N L c j = c + j := by
  rw [pack, Int.emod_eq_of_lt h0 h1, Int.ediv_eq_zero_of_lt h0 h1]; ring

lemma pack_cfg (hN : 0 < N) (hL : N ≤ L) (c : ℤ) : Cfg N L (pack N L c) := by
  constructor
  · intro i
    have a1 := Int.emod_nonneg i (show (N : ℤ) ≠ 0 by omega)
    have a2 := Int.emod_lt_of_pos i (show (0 : ℤ) < N by omega)
    have a3 := Int.emod_add_mul_ediv i N
    have a4 := Int.emod_add_mul_ediv (i + 1) N
    unfold pack
    by_cases hi : i % N + 1 < N
    · have c1 : (i + 1) / N = i / N := by
        rw [Int.ediv_eq_iff_of_pos (by omega)]; constructor <;> nlinarith
      rw [c1] at a4 ⊢; omega
    · have c1 : (i + 1) / N = i / N + 1 := by
        rw [Int.ediv_eq_iff_of_pos (by omega)]; constructor <;> nlinarith
      rw [c1] at a4 ⊢; rw [mul_add] at a4; rw [add_mul]; omega
  · intro i
    have c1 : (i + N) / N = i / N + 1 :=
      (Int.add_ediv_of_dvd_right (dvd_refl _)).trans (by rw [Int.ediv_self (by omega)])
    simp only [pack, Int.add_emod_right, c1]; ring

lemma pack_add (c d i : ℤ) : pack N L (c + d) i = pack N L c i + d := by unfold pack; ring

lemma pack_sites (hN : 0 < N) (c : ℕ) (a : ℤ) :
    (fun i : ℕ => (i : ZMod L)) '' Set.Icc (c + 1) (c + N) = (proj L (pack N L (c + 1)) a).sites := by
  ext z
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
    refine ⟨i - (c + 1), ?_⟩
    show ((pack N L (c + 1) (i - (c + 1)) : ℤ) : ZMod L) = _
    rw [pack_of (by omega) (by omega)]; push_cast; ring
  · rintro ⟨i, rfl⟩
    have a1 := Int.emod_nonneg i (show (N : ℤ) ≠ 0 by omega)
    have a2 := Int.emod_lt_of_pos i (show (0 : ℤ) < N by omega)
    refine ⟨c + 1 + (i % N).toNat, ⟨by omega, by omega⟩, ?_⟩
    have : (((i % N).toNat : ℕ) : ℤ) = i % N := Int.toNat_of_nonneg a1
    show ((c + 1 + (i % N).toNat : ℕ) : ZMod L) = ((c + 1 + i % N + i / N * L : ℤ) : ZMod L)
    rw [← Int.cast_natCast (R := ZMod L)]
    push_cast [this]
    simp

lemma A_eq (hN : 2 ≤ N) : A N L = proj L (pack N L 1) 0 := by
  have h := pack_sites (N := N) (L := L) (by omega) 0 0
  simp only [Nat.cast_zero, zero_add] at h
  ext1
  · exact h
  · show (1 : ZMod L) = ((pack N L 1 0 : ℤ) : ZMod L)
    rw [pack_of le_rfl (by omega)]; simp

lemma B_eq (hN : 2 ≤ N) (hL : N < L) : B N L = proj L (pack N L (1 + (L - N))) (N - 2) := by
  have h := pack_sites (N := N) (L := L) (by omega) (L - N) (N - 2)
  rw [Nat.sub_add_cancel hL.le, Nat.cast_sub hL.le, add_comm ((L : ℤ) - N) 1] at h
  ext1
  · exact h
  · show ((L - 1 : ℕ) : ZMod L) = ((pack N L (1 + (L - N)) (N - 2) : ℤ) : ZMod L)
    rw [pack_of (by omega) (by omega), ← Int.cast_natCast (R := ZMod L), Nat.cast_sub (by omega)]
    congr 1; push_cast; ring

lemma ncard_Icc (hL : N ≤ L) (c : ℕ) : ((fun i : ℕ => (i : ZMod L)) '' Set.Icc (c + 1) (c + N)).ncard = N := by
  rw [Set.InjOn.ncard_image]
  · rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
  · have key : ∀ a b : ℕ, a ≤ b → b < a + L → ((a : ℕ) : ZMod L) = b → a = b := fun a b h h' e => by
      rw [ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' h] at e
      have := Nat.eq_zero_of_dvd_of_lt e (by omega); omega
    rintro a ⟨a1, a2⟩ b ⟨b1, b2⟩ e
    rcases le_total a b with h | h
    · exact key a b h (by omega) e
    · exact (key b a h (by omega) e.symm).symm

lemma valid_A (hN : 1 ≤ N) (hL : N < L) : Valid N (A N L) :=
  ⟨by have := ncard_Icc (N := N) (L := L) hL.le 0; rwa [zero_add, zero_add] at this,
    ⟨1, ⟨le_rfl, hN⟩, Nat.cast_one⟩⟩

lemma valid_B (hN : 2 ≤ N) (hL : N < L) : Valid N (B N L) :=
  ⟨by have := ncard_Icc (N := N) (L := L) hL.le (L - N); rwa [Nat.sub_add_cancel hL.le] at this,
    ⟨L - 1, ⟨by omega, by omega⟩, rfl⟩⟩

lemma shift_proj (w : ℤ → ℤ) (a d : ℤ) : (proj L w a).shift (d : ZMod L) = proj L (fun i => w i + d) a := by
  ext1
  · ext z
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, by push_cast; rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, by push_cast; rfl⟩
  · show ((w a : ℤ) : ZMod L) + d = ((w a + d : ℤ) : ZMod L)
    push_cast; rfl

lemma A_shift (hN : 2 ≤ N) (d : ℤ) : (A N L).shift (d : ZMod L) = proj L (pack N L (1 + d)) 0 := by
  rw [A_eq hN, shift_proj]; congr 1; funext i; rw [pack_add]

lemma B_shift (hN : 2 ≤ N) (hL : N < L) (d : ℤ) :
    (B N L).shift (d : ZMod L) = proj L (pack N L (1 + d + (L - N))) (N - 2) := by
  rw [B_eq hN hL, shift_proj]; congr 1; funext i; rw [← pack_add]; congr 1; ring

/-! ## 10. The lower bound -/

/-- Two labellings of the same state differ by a shift of the labels. -/
lemma proj_inj (hN : 0 < N) {w w'} (hw : Cfg N L w) (hw' : Cfg N L w') {a a' : ℤ} (h : proj L w a = proj L w' a') :
    ∃ r, (∀ i, w i = w' (i + r)) ∧ (N : ℤ) ∣ a + r - a' := by
  have hs : ∀ p, (∃ i, w i = p) ↔ ∃ i, w' i = p := fun p => by
    rw [← mem_proj hw a, ← mem_proj hw' a', h]
  have hp : ((w' a' : ℤ) : ZMod L) = ((w a : ℤ) : ZMod L) := (congrArg State.ptr h).symm
  obtain ⟨m, hm⟩ := cast_eq.1 hp
  rw [← hw'.per_mul] at hm
  have e0 : ∀ i r, w i = w' (i + r) → w (i + 1) = w' (i + 1 + r) := fun i r e => by
    have l1 := hw.lt i
    have l2 := hw'.lt (i + r)
    obtain ⟨j, hj⟩ := (hs (w (i + 1))).1 ⟨_, rfl⟩
    obtain ⟨j', hj'⟩ := (hs (w' (i + r + 1))).2 ⟨_, rfl⟩
    have h1 := hw'.sm.lt_iff_lt.1 (show w' (i + r) < w' j by omega)
    have h2 := hw.sm.lt_iff_lt.1 (show w i < w j' by omega)
    have h3 := hw'.sm.monotone (show i + r + 1 ≤ j by omega)
    have h4 := hw.sm.monotone (show i + 1 ≤ j' by omega)
    rw [show i + 1 + r = i + r + 1 by ring]; omega
  set r := a' + m * N - a with hr
  have e1 : w a = w' (a + r) := by rw [hm]; congr 1; rw [hr]; ring
  have e2 : ∀ n : ℕ, w (a + n) = w' (a + n + r) := fun n => by
    induction n with
    | zero => simpa using e1
    | succ n ih => have := e0 _ _ ih; push_cast; rwa [← add_assoc]
  refine ⟨r, fun i => ?_, ⟨m, by rw [hr]; ring⟩⟩
  obtain ⟨k, k1, _⟩ := rep (N := N) (by omega) i a
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 k1)
  have e3 := e2 n
  rw [show a + n = i + k * N by omega, show i + k * N + r = i + r + k * N by ring, hw.per_mul, hw'.per_mul] at e3
  omega

/-- What is known after `n` steps from the packed configuration `pack c`, pointer on the label `0`. -/
lemma invariant (hN : 2 ≤ N) (hL : N < L) (c : ℤ) {n : ℕ} {t : State L} (h : Path (proj L (pack N L c) 0) n t) :
    ∃ w a, Cfg N L w ∧ t = proj L w a ∧ (∀ i, pack N L c i ≤ w i) ∧
      ((w = pack N L c ∧ 0 ≤ a ∧ a ≤ N - 1 ∧ a ≤ n) ∨
       (N - 1 + dsum N (pack N L c) w 0 ≤ n ∧ ∀ e k : ℤ, 0 ≤ k → k ≤ N - 2 →
          (∀ j : ℤ, 0 ≤ j → j < N → w (e + j) = w e + j) → a = e + k →
          N - 1 + dsum N (pack N L c) w 0 + k ≤ n)) := by
  have hp := pack_cfg (N := N) (L := L) (by omega) hL.le c
  induction h with
  | refl => exact ⟨_, 0, hp, rfl, fun _ => le_rfl, Or.inl ⟨rfl, le_rfl, by omega, le_rfl⟩⟩
  | @step n t u _ hs ih =>
    obtain ⟨w, a, hw, rfl, hle, inv⟩ := ih
    rcases (step_iff hN hw a u).1 hs with ⟨hf, hu⟩ | ⟨hf, hu⟩
    · -- an advance
      have hb := hw.bump (by omega) hf
      have hd := dsum_bump (by omega) hp hw hb
      have hn : N - 1 + dsum N (pack N L c) w 0 ≤ n := by
        rcases inv with ⟨rfl, i1, i2, i3⟩ | ⟨i1, _⟩
        · have : a = N - 1 := by
            by_contra hh
            rw [pack_of i1 (by omega), pack_of (by omega) (by omega)] at hf; omega
          have : dsum N (pack N L c) (pack N L c) 0 = 0 := by simp [dsum]
          omega
        · exact i1
      have hle' : ∀ i, pack N L c i ≤ bump N w a i := fun i => (hle i).trans (le_bump _ _ _)
      have h1 := hw.lt (a - 1)
      rw [sub_add_cancel] at h1
      have h2 : bump N w a (a - 1) = w (a - 1) := bump_of_nd (nd' (by omega) (by omega) (by omega))
      have h3 := bump_self (N := N) w a
      rcases hu with rfl | rfl
      · refine ⟨_, a, hb, rfl, hle', Or.inr ⟨by push_cast; omega, fun e k k0 k2 hj hk => ?_⟩⟩
        by_cases hk0 : k = 0
        · push_cast; omega
        · have f1 := hj k k0 (by omega)
          have f2 := hj (k - 1) (by omega) (by omega)
          rw [← hk] at f1
          rw [show e + (k - 1) = a - 1 by omega] at f2
          omega
      · refine ⟨_, a - 1, hb, rfl, hle', Or.inr ⟨by push_cast; omega, fun e k k0 k2 hj hk => ?_⟩⟩
        have f1 := hj k k0 (by omega)
        have f2 := hj (k + 1) (by omega) (by omega)
        rw [← hk] at f1
        rw [show e + (k + 1) = a by omega] at f2
        omega
    · rcases hu with rfl | rfl
      · -- a pass
        refine ⟨w, a + 1, hw, rfl, hle, ?_⟩
        rcases inv with ⟨rfl, i1, i2, i3⟩ | ⟨i1, i2⟩
        · left
          have : a ≠ N - 1 := fun hh => by
            rw [show a + 1 = 0 + N by omega, hp.per, pack_of i1 (by omega), pack_of le_rfl (by omega)] at hf; omega
          exact ⟨rfl, by omega, by omega, by push_cast; omega⟩
        · refine Or.inr ⟨by push_cast; omega, fun e k k0 k2 hj hk => ?_⟩
          by_cases hk0 : k = 0
          · push_cast; omega
          · have := i2 e (k - 1) (by omega) (by omega) hj (by omega)
            push_cast; omega
      · refine ⟨w, a, hw, rfl, hle, ?_⟩
        rcases inv with ⟨rfl, i1, i2, i3⟩ | ⟨i1, i2⟩
        · exact Or.inl ⟨rfl, i1, i2, by push_cast; omega⟩
        · refine Or.inr ⟨by push_cast; omega, fun e k k0 k2 hj hk => ?_⟩
          have := i2 e k k0 k2 hj hk
          push_cast; omega

/-- The lower bound (Lemma 3 of Zhang and Krauth), for the translates of `(A, B)`. -/
theorem lower (hN : 2 ≤ N) (hL : N < L) (c : ℤ) {n : ℕ}
    (h : Path (proj L (pack N L c) 0) n (proj L (pack N L (c + (L - N))) (N - 2))) :
    (N : ℤ) * (L - N) + 2 * N - 3 ≤ n := by
  have hp := pack_cfg (N := N) (L := L) (by omega) hL.le c
  have hq := pack_cfg (N := N) (L := L) (by omega) hL.le (c + (L - N))
  obtain ⟨w, a, hw, ht, hle, inv⟩ := invariant hN hL c h
  obtain ⟨r, hr, m, hm⟩ := proj_inj (by omega) hw hq ht.symm
  have hr0 : 0 ≤ r := by
    by_contra hh
    have h1 := hle 0
    have h2 := hq.sm.monotone (show 0 + r ≤ -1 by omega)
    have h3 := hq.per (-1)
    rw [show (-1 : ℤ) + N = N - 1 by ring, pack_of (by omega) (by omega)] at h3
    rw [hr, pack_of le_rfl (by omega)] at h1
    omega
  have hge : ∀ i, pack N L c i + (L - N) ≤ w i := fun i => by
    rw [hr, pack_add]
    have := hp.sm.monotone (show i ≤ i + r by omega); omega
  have hd : (N : ℤ) * (L - N) ≤ dsum N (pack N L c) w 0 := by
    have := Finset.card_nsmul_le_sum (Finset.range (N : ℤ).toNat)
      (fun k : ℕ => w (0 + k) - pack N L c (0 + k)) ((L : ℤ) - N) (fun k _ => by have := hge (0 + k); omega)
    rwa [Finset.card_range, nsmul_eq_mul, Int.toNat_natCast] at this
  rcases inv with ⟨h1, _⟩ | ⟨_, h2⟩
  · have := hge 0; rw [h1] at this; omega
  · have := h2 (m * N - r) (N - 2) (by omega) le_rfl (fun j j0 j1 => by
      rw [hr, hr, show m * (N : ℤ) - r + j + r = j + m * N by ring, show m * (N : ℤ) - r + r = 0 + m * N by ring,
        hq.per_mul, hq.per_mul, pack_of j0 j1, pack_of le_rfl (by omega)]; ring) (by linarith)
    omega

/-! ## 11. The theorem -/

lemma dsum_turn {x y} : dsum N x (fun o => y (o + 1)) 0 = dsum N x y 0 + (y N - y 0) := by
  unfold dsum
  rw [Int.toNat_natCast, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  have := Finset.sum_range_sub (fun k : ℕ => y k) N
  simp only [Nat.cast_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  simp only [zero_add]; ring

/-- The upper bound on the ring. -/
theorem upper_ring (hN : 3 ≤ N) (hL : N < L) (X Y : State L) (hX : Valid N X) (hY : Valid N Y) :
    (∃ n : ℕ, Path X n Y ∧ (n : ℤ) < N * (L - N) + 2 * N - 3) ∨
    ((∃ n : ℕ, Path X n Y ∧ (n : ℤ) = N * (L - N) + 2 * N - 3) ∧
      ∃ c, X = (A N L).shift c ∧ Y = (B N L).shift c) := by
  obtain ⟨x, a, hx, rfl⟩ := exists_labels (by omega) (by omega) X hX
  obtain ⟨y0, b0, hy0, rfl⟩ := exists_labels (by omega) (by omega) Y hY
  obtain ⟨s, hxy, hJ⟩ := exists_numbering (by omega) (by omega) hx hy0
  have hy := hy0.shift s
  have hY' : proj L y0 b0 = proj L (fun o => y0 (o + s)) (b0 - s) := by
    ext1
    · ext z
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨i - s, by simp⟩
      · rintro ⟨i, rfl⟩; exact ⟨i + s, rfl⟩
    · simp [proj]
  rw [hY']
  generalize b0 - s = b
  generalize hyd : (fun o => y0 (o + s)) = y at hy
  have hxy' : ∀ i, x i ≤ y i := by rw [← hyd]; exact hxy
  have hJ' : ∃ i, y i < x (i + 1) := by rw [← hyd]; exact hJ
  obtain ⟨H, hH⟩ : ∃ H : ℤ, (L : ℤ) = N + H := ⟨L - N, by ring⟩
  have hx' := hx
  have hy' := hy
  rw [hH] at hx' hy'
  rcases upper (by omega) (by omega) hx' hy' hxy' hJ' a b with h | ⟨h1, h2, ⟨k, h3⟩, P, b', r, h4, h5⟩
  · left
    rcases h with ⟨P, a', r, d, h⟩ | ⟨P, a', r, d, h⟩
    · obtain ⟨n, p, hn⟩ := r.path (by omega) hx
      rw [proj_congr hy d] at p
      exact ⟨n, p, by rw [hn, hH]; exact h⟩
    · obtain ⟨n, p, hn⟩ := r.path (by omega) hx
      have e : proj L (fun o => y (o + 1)) a' = proj L y b := by
        rw [← proj_congr hy d]
        ext1
        · ext z
          constructor
          · rintro ⟨i, rfl⟩; exact ⟨i + 1, rfl⟩
          · rintro ⟨i, rfl⟩; exact ⟨i - 1, by simp⟩
        · rfl
      rw [e] at p
      have hp := hy.per 0
      rw [zero_add] at hp
      rw [dsum_turn, hp] at hn
      exact ⟨n, p, by rw [hn, hH]; rw [hH] at hn; linarith⟩
  · right
    constructor
    · obtain ⟨n, p, hn⟩ := r.path (by omega) hx
      rw [proj_congr hy h4] at p
      exact ⟨n, p, by rw [hn, h5, hH]; ring⟩
    · have hp := pack_cfg (N := N) (L := L) (by omega) hL.le (x a)
      have e1 : (fun i => x (i + a)) = pack N L (x a) :=
        (hx.shift a).ext (by omega) hp 0 (fun j j0 j1 => by
          rw [h1 _ (by omega) (by omega), pack_of j0 (by omega)]; ring)
      have e2 : ∀ (v : ℤ → ℤ) (t : ℤ), proj L v (t + a) = proj L (fun i => v (i + a)) t := fun v t => by
        ext1
        · ext z
          constructor
          · rintro ⟨i, rfl⟩; exact ⟨i - a, by simp⟩
          · rintro ⟨i, rfl⟩; exact ⟨i + a, rfl⟩
        · rfl
      refine ⟨((x a - 1 : ℤ) : ZMod L), ?_, ?_⟩
      · rw [A_shift (by omega), show 1 + (x a - 1) = x a by ring, ← e1, ← e2, zero_add]
      · rw [B_shift (by omega) hL, show 1 + (x a - 1) = x a by ring]
        rw [show pack N L (x a + (L - N)) = fun i => y (i + a) from by
          funext i; rw [pack_add, ← e1, h2, hH]; ring]
        rw [← e2]
        exact proj_congr hy ⟨k - 1, by linarith⟩

lemma exists_dist {X Y : State L} {n : ℕ} (h : Path X n Y) : ∃ d, IsDist X Y d ∧ d ≤ n := by
  classical
  have h' : ∃ n, Path X n Y := ⟨n, h⟩
  exact ⟨Nat.find h', ⟨Nat.find_spec h', fun m hm => Nat.find_min' h' hm⟩, Nat.find_min' h' h⟩

lemma formula_cast (hN : 2 ≤ N) (hL : N < L) :
    ((N * (L - N) + 2 * N - 3 : ℕ) : ℤ) = (N : ℤ) * (L - N) + 2 * N - 3 := by
  have : 1 * 2 ≤ (L - N) * N := Nat.mul_le_mul (by omega) hN
  rw [mul_comm] at this
  rw [Nat.cast_sub (by omega)]; push_cast [Nat.cast_sub hL.le]; ring

/-- `d(A, B) ≥ N (L - N) + 2 N - 3`, for `N ≥ 2`. This is the lower bound of Zhang and Krauth. -/
theorem lower_AB (hN : 2 ≤ N) (hL : N < L) (c : ZMod L) {n : ℕ} (h : Path ((A N L).shift c) n ((B N L).shift c)) :
    N * (L - N) + 2 * N - 3 ≤ n := by
  obtain ⟨d, rfl⟩ := ZMod.intCast_surjective c
  rw [A_shift hN, B_shift hN hL] at h
  have := lower hN hL _ h
  rw [← formula_cast hN hL] at this
  exact_mod_cast this

/-- Conjecture 1 of Zhang and Krauth is true for `N ≥ 3`. -/
theorem conjecture1 (hN : 3 ≤ N) (hL : N < L) : Conjecture1 N L := by
  have hF := formula_cast (N := N) (L := L) (by omega) hL
  have key : ∀ X Y : State L, Valid N X → Valid N Y →
      ∃ d, IsDist X Y d ∧ d ≤ N * (L - N) + 2 * N - 3 := fun X Y hX hY => by
    rcases upper_ring hN hL X Y hX hY with ⟨n, p, h⟩ | ⟨⟨n, p, h⟩, _⟩
    all_goals
      obtain ⟨d, h1, h2⟩ := exists_dist p
      exact ⟨d, h1, by omega⟩
  have uniq : ∀ X Y : State L, Valid N X → Valid N Y →
      (IsDist X Y (N * (L - N) + 2 * N - 3) ↔ ∃ c, X = (A N L).shift c ∧ Y = (B N L).shift c) := fun X Y hX hY => by
    constructor
    · intro h
      rcases upper_ring hN hL X Y hX hY with ⟨n, p, h'⟩ | ⟨_, h'⟩
      · have := h.2 p; omega
      · exact h'
    · rintro ⟨c, rfl, rfl⟩
      obtain ⟨d, h1, h2⟩ := key _ _ hX hY
      have := lower_AB (by omega) hL c h1.1
      rwa [le_antisymm h2 this] at h1
  have shift0 : ∀ s : State L, s.shift 0 = s := fun s => by ext1 <;> simp [State.shift]
  refine ⟨fun X Y hX hY => (key X Y hX hY).imp fun d h => h.1, ⟨⟨A N L, B N L, valid_A (by omega) hL,
    valid_B (by omega) hL, ?_⟩, ?_⟩, uniq⟩
  · exact (uniq _ _ (valid_A (by omega) hL) (valid_B (by omega) hL)).2 ⟨0, (shift0 _).symm, (shift0 _).symm⟩
  · rintro d ⟨X, Y, hX, hY, h⟩
    obtain ⟨d', h1, h2⟩ := key X Y hX hY
    rwa [h.unique h1]

end LiftedTasep

#print axioms LiftedTasep.blockA
#print axioms LiftedTasep.upper
#print axioms LiftedTasep.lower_AB
#print axioms LiftedTasep.conjecture1
