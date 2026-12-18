/-
The level game (milestone M3, first part): populations, states of a subtree, cross moves between the two
halves of a subtree (proof.md, Sections 2-4).
-/
import Cup.Small

namespace Cup

/-- A population: a finite multiset of object types `(size, height)`. -/
abbrev Pop := (ℕ × ℕ) →₀ ℕ

/-- The population contributed by one vertex of height `j` carrying `a` cups (nothing if it is empty). -/
noncomputable def obj (a j : ℕ) : Pop := if a = 0 then 0 else Finsupp.single (a, j) 1

theorem obj_apply (a j : ℕ) (t : ℕ × ℕ) : obj a j t = if a ≠ 0 ∧ (a, j) = t then 1 else 0 := by
  unfold obj
  by_cases h : a = 0
  · simp [h]
  · simp [h, Finsupp.single_apply]

/-- The population of the bottom vertices (height `≤ K`) of `T_L` in the configuration `c`
(`c` is read relative to the root of `T_L`; the root has height `L`). -/
noncomputable def pop (K : ℕ) : ℕ → Config → Pop
  | 0, c => obj (c []) 0
  | L + 1, c => (if L + 1 ≤ K then obj (c []) (L + 1) else 0) + pop K L (fun q => c (false :: q))
      + pop K L (fun q => c (true :: q))

theorem pop_glue (K L r : ℕ) (cA cB : Config) :
    pop K (L + 1) (glue r cA cB) = (if L + 1 ≤ K then obj r (L + 1) else 0) + pop K L cA + pop K L cB := rfl

/-- An object type present in the population is carried by some bottom vertex. -/
theorem pop_exists (K : ℕ) : ∀ (L : ℕ) (c : Config) (a j : ℕ), pop K L c (a, j) ≠ 0 →
    ∃ p : V, p.length + j = L ∧ j ≤ K ∧ c p = a ∧ a ≠ 0
  | 0, c, a, j, h => by
    rw [pop, obj_apply] at h
    have h' : c [] ≠ 0 ∧ (c [], 0) = (a, j) := by
      by_contra hh; rw [if_neg hh] at h; exact h rfl
    obtain ⟨h1, h2⟩ := h'
    simp only [Prod.mk.injEq] at h2
    obtain ⟨h2, h3⟩ := h2
    subst h2 h3
    exact ⟨[], rfl, Nat.zero_le _, rfl, h1⟩
  | L + 1, c, a, j, h => by
    rw [pop, Finsupp.add_apply, Finsupp.add_apply] at h
    by_cases h1 : (if L + 1 ≤ K then obj (c []) (L + 1) else 0) (a, j) ≠ 0
    · by_cases hK : L + 1 ≤ K
      · rw [if_pos hK, obj_apply] at h1
        have h' : c [] ≠ 0 ∧ (c [], L + 1) = (a, j) := by
          by_contra hh; rw [if_neg hh] at h1; exact h1 rfl
        obtain ⟨h1', h2⟩ := h'
        simp only [Prod.mk.injEq] at h2
        obtain ⟨h2, h3⟩ := h2
        subst h2 h3
        exact ⟨[], by simp, hK, rfl, h1'⟩
      · rw [if_neg hK] at h1; simp at h1
    · by_cases h2 : pop K L (fun q => c (false :: q)) (a, j) ≠ 0
      · obtain ⟨p, hp1, hp2, hp3, hp4⟩ := pop_exists K L _ a j h2
        exact ⟨false :: p, by simp; omega, hp2, hp3, hp4⟩
      · have h3 : pop K L (fun q => c (true :: q)) (a, j) ≠ 0 := by
          push Not at h1 h2; omega
        obtain ⟨p, hp1, hp2, hp3, hp4⟩ := pop_exists K L _ a j h3
        exact ⟨true :: p, by simp; omega, hp2, hp3, hp4⟩

/-- A non-empty bottom vertex contributes its type to the population. -/
theorem pop_of_vertex (K : ℕ) : ∀ (L : ℕ) (c : Config) (p : V), p.length ≤ L → L ≤ p.length + K → c p ≠ 0 →
    pop K L c (c p, L - p.length) ≠ 0
  | 0, c, p, h1, _, h3 => by
    have : p = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    rw [pop, obj_apply]; simp [h3]
  | L + 1, c, p, h1, h2, h3 => by
    rw [pop, Finsupp.add_apply, Finsupp.add_apply]
    match p with
    | [] =>
      have hK : L + 1 ≤ K := by simpa using h2
      rw [if_pos hK, obj_apply]; simp [h3]
    | false :: q =>
      have := pop_of_vertex K L (fun q => c (false :: q)) q (by simpa using h1) (by simp at h2; omega) h3
      simp only [List.length_cons, Nat.reduceSubDiff] at *
      omega
    | true :: q =>
      have := pop_of_vertex K L (fun q => c (true :: q)) q (by simpa using h1) (by simp at h2; omega) h3
      simp only [List.length_cons, Nat.reduceSubDiff] at *
      omega

theorem upd_nil_cons (c : Config) (n : ℕ) (b : Bool) : (fun q => upd c [] n (b :: q)) = fun q => c (b :: q) := by
  funext q; simp [upd]

theorem upd_cons_same (c : Config) (n : ℕ) (b : Bool) (p : V) :
    (fun q => upd c (b :: p) n (b :: q)) = upd (fun q => c (b :: q)) p n := by
  funext q; simp [upd]

theorem upd_cons_diff (c : Config) (n : ℕ) (b b' : Bool) (hb : b' ≠ b) (p : V) :
    (fun q => upd c (b :: p) n (b' :: q)) = fun q => c (b' :: q) := by
  funext q; simp [upd, hb]

/-- Changing the stack on one bottom vertex changes the population accordingly. -/
theorem pop_upd (K : ℕ) : ∀ (L : ℕ) (c : Config) (p : V) (n : ℕ), p.length ≤ L → L ≤ p.length + K →
    pop K L (upd c p n) + obj (c p) (L - p.length) = pop K L c + obj n (L - p.length)
  | 0, c, p, n, h1, _ => by
    have : p = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    simp only [pop, upd, if_true, List.length_nil, Nat.sub_zero]
    exact add_comm _ _
  | L + 1, c, p, n, h1, h2 => by
    match p with
    | [] =>
      have hK : L + 1 ≤ K := by simpa using h2
      simp only [pop, upd_nil_cons, if_pos hK, List.length_nil, Nat.sub_zero]
      simp only [upd, if_true]
      abel
    | false :: q =>
      have ih := pop_upd K L (fun q => c (false :: q)) q n (by simpa using h1) (by simp at h2; omega)
      simp only [pop, upd_cons_same, upd_cons_diff c n false true (by decide), List.length_cons,
        Nat.reduceSubDiff] at *
      have e : upd c (false :: q) n [] = c [] := by simp [upd]
      rw [e]
      calc _ = (if L + 1 ≤ K then obj (c []) (L + 1) else 0) + (pop K L (upd (fun q => c (false :: q)) q n)
              + obj (c (false :: q)) (L - q.length)) + pop K L (fun q => c (true :: q)) := by abel
        _ = _ := by rw [ih]; abel
    | true :: q =>
      have ih := pop_upd K L (fun q => c (true :: q)) q n (by simpa using h1) (by simp at h2; omega)
      simp only [pop, upd_cons_same, upd_cons_diff c n true false (by decide), List.length_cons,
        Nat.reduceSubDiff] at *
      have e : upd c (true :: q) n [] = c [] := by simp [upd]
      rw [e]
      calc _ = (if L + 1 ≤ K then obj (c []) (L + 1) else 0) + pop K L (fun q => c (false :: q))
              + (pop K L (upd (fun q => c (true :: q)) q n) + obj (c (true :: q)) (L - q.length)) := by abel
        _ = _ := by rw [ih]; abel

/-- `St K L X`: in `T_L`, starting from one cup per vertex, one can reach a position in which the vertices of
height `> K` still carry exactly their own cup and the population of the bottom vertices (height `≤ K`) is `X`.
(Since a vertex that was a source is empty for ever and a vertex that was a target has more than one cup or
is empty for ever, this is the same as "a legal sequence using only bottom vertices".) -/
def St (K L : ℕ) (X : Pop) : Prop :=
  ∃ c : Config, Reach L (init L) c ∧ (∀ p : V, p.length + K < L → c p = 1) ∧ pop K L c = X

/-- Cross moves between the two halves of a subtree whose root has height `L`: `Cross L A B A' B'` says that
the populations `(A, B)` of the two halves can be turned into `(A', B')` by moves of stacks of type `(a, i)`
in one half onto stacks of type `(b, j)` in the other half with `a = 2L - i - j` (Lemma 2.1). -/
inductive Cross (L : ℕ) : Pop → Pop → Pop → Pop → Prop
  | refl (A B : Pop) : Cross L A B A B
  | lr (A B A' B' : Pop) (m rc : ℕ × ℕ) : A m ≠ 0 → B rc ≠ 0 → m.1 + m.2 + rc.2 = 2 * L →
      Cross L (A - Finsupp.single m 1) (B - Finsupp.single rc 1 + Finsupp.single (rc.1 + m.1, rc.2) 1) A' B' →
      Cross L A B A' B'
  | rl (A B A' B' : Pop) (m rc : ℕ × ℕ) : B m ≠ 0 → A rc ≠ 0 → m.1 + m.2 + rc.2 = 2 * L →
      Cross L (A - Finsupp.single rc 1 + Finsupp.single (rc.1 + m.1, rc.2) 1) (B - Finsupp.single m 1) A' B' →
      Cross L A B A' B'

theorem Cross.trans {L : ℕ} {A B A' B' A'' B'' : Pop} (h1 : Cross L A B A' B') (h2 : Cross L A' B' A'' B'') :
    Cross L A B A'' B'' := by
  induction h1 with
  | refl => exact h2
  | lr A B A' B' m rc hm hrc hd _ ih => exact Cross.lr A B _ _ m rc hm hrc hd (ih h2)
  | rl A B A' B' m rc hm hrc hd _ ih => exact Cross.rl A B _ _ m rc hm hrc hd (ih h2)

theorem Cross.swap {L : ℕ} {A B A' B' : Pop} (h : Cross L A B A' B') : Cross L B A B' A' := by
  induction h with
  | refl => exact Cross.refl _ _
  | lr A B A' B' m rc hm hrc hd _ ih => exact Cross.rl B A _ _ m rc hm hrc hd ih
  | rl A B A' B' m rc hm hrc hd _ ih => exact Cross.lr B A _ _ m rc hm hrc hd ih

theorem pop_sub_of_add {X A : Pop} {a j : ℕ} (ha : a ≠ 0) (h : X + obj a j = A + obj 0 j) :
    X = A - Finsupp.single (a, j) 1 := by
  simp only [obj, if_neg ha, if_true, add_zero] at h
  rw [← h]; simp

theorem pop_sub_add_of_add {X B : Pop} {b b' j : ℕ} (hb : b ≠ 0) (hb' : b' ≠ 0) (hB : B (b, j) ≠ 0)
    (h : X + obj b j = B + obj b' j) : X = B - Finsupp.single (b, j) 1 + Finsupp.single (b', j) 1 := by
  simp only [obj, if_neg hb, if_neg hb'] at h
  ext t
  have ht := DFunLike.congr_fun h t
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at ht ⊢
  split_ifs at ht ⊢ <;> subst_vars <;> omega

/-- Cross moves are realised by legal moves in the glued tree. -/
theorem Cross.real {K L : ℕ} {A B A' B' : Pop} (h : Cross (L + 1) A B A' B') :
    ∀ cA cB : Config, pop K L cA = A → pop K L cB = B →
      ∃ cA' cB' : Config, Reach (L + 1) (glue 1 cA cB) (glue 1 cA' cB') ∧ pop K L cA' = A' ∧ pop K L cB' = B' ∧
        (∀ p : V, p.length + K < L → cA' p = cA p) ∧ (∀ p : V, p.length + K < L → cB' p = cB p) := by
  induction h with
  | refl A B => intro cA cB hA hB; exact ⟨cA, cB, Relation.ReflTransGen.refl, hA, hB, fun _ _ => rfl, fun _ _ => rfl⟩
  | lr A B A' B' m rc hm hrc hd _ ih =>
    intro cA cB hA hB
    obtain ⟨a, i⟩ := m
    obtain ⟨b, j⟩ := rc
    simp only at hd
    obtain ⟨x, hx1, hx2, hx3, hx4⟩ := pop_exists K L cA a i (hA ▸ hm)
    obtain ⟨y, hy1, hy2, hy3, hy4⟩ := pop_exists K L cB b j (hB ▸ hrc)
    have hmove : Reach (L + 1) (glue 1 cA cB) (glue 1 (upd cA x 0) (upd cB y (a + b))) := by
      have := Reach.single (h := L + 1) (glue 1 cA cB) (false :: x) (true :: y) (by simp; omega) (by simp; omega)
        (by simpa [glue, hx3] using hx4) (by simpa [glue, hy3] using hy4) (by simp [glue, hx3]; omega)
      rwa [move_glue_lr, hx3, hy3] at this
    have pA : pop K L (upd cA x 0) = A - Finsupp.single (a, i) 1 := by
      have := pop_upd K L cA x 0 (by omega) (by omega)
      rw [hx3, hA, show L - x.length = i by omega] at this
      exact pop_sub_of_add hx4 this
    have pB : pop K L (upd cB y (a + b)) = B - Finsupp.single (b, j) 1 + Finsupp.single (b + a, j) 1 := by
      have := pop_upd K L cB y (a + b) (by omega) (by omega)
      rw [hy3, hB, show L - y.length = j by omega] at this
      rw [pop_sub_add_of_add hy4 (by omega) hrc this, add_comm a b]
    obtain ⟨cA', cB', hr, h1, h2, h3, h4⟩ := ih _ _ pA pB
    refine ⟨cA', cB', hmove.trans' hr, h1, h2, ?_, ?_⟩
    · intro p hp; rw [h3 p hp]; simp only [upd]; rw [if_neg]; rintro rfl; omega
    · intro p hp; rw [h4 p hp]; simp only [upd]; rw [if_neg]; rintro rfl; omega
  | rl A B A' B' m rc hm hrc hd _ ih =>
    intro cA cB hA hB
    obtain ⟨a, i⟩ := m
    obtain ⟨b, j⟩ := rc
    simp only at hd
    obtain ⟨y, hy1, hy2, hy3, hy4⟩ := pop_exists K L cB a i (hB ▸ hm)
    obtain ⟨x, hx1, hx2, hx3, hx4⟩ := pop_exists K L cA b j (hA ▸ hrc)
    have hmove : Reach (L + 1) (glue 1 cA cB) (glue 1 (upd cA x (a + b)) (upd cB y 0)) := by
      have := Reach.single (h := L + 1) (glue 1 cA cB) (true :: y) (false :: x) (by simp; omega) (by simp; omega)
        (by simpa [glue, hy3] using hy4) (by simpa [glue, hx3] using hx4) (by simp [glue, hy3]; omega)
      rwa [move_glue_rl, hx3, hy3] at this
    have pB : pop K L (upd cB y 0) = B - Finsupp.single (a, i) 1 := by
      have := pop_upd K L cB y 0 (by omega) (by omega)
      rw [hy3, hB, show L - y.length = i by omega] at this
      exact pop_sub_of_add hy4 this
    have pA : pop K L (upd cA x (a + b)) = A - Finsupp.single (b, j) 1 + Finsupp.single (b + a, j) 1 := by
      have := pop_upd K L cA x (a + b) (by omega) (by omega)
      rw [hx3, hA, show L - x.length = j by omega] at this
      rw [pop_sub_add_of_add hx4 (by omega) hrc this, add_comm a b]
    obtain ⟨cA', cB', hr, h1, h2, h3, h4⟩ := ih _ _ pA pB
    refine ⟨cA', cB', hmove.trans' hr, h1, h2, ?_, ?_⟩
    · intro p hp; rw [h3 p hp]; simp only [upd]; rw [if_neg]; rintro rfl; omega
    · intro p hp; rw [h4 p hp]; simp only [upd]; rw [if_neg]; rintro rfl; omega

/-- One level up: play two states in the two halves, then cross moves. -/
theorem St.level {K L : ℕ} {A B A' B' : Pop} (hK : K ≤ L) (hA : St K L A) (hB : St K L B)
    (hc : Cross (L + 1) A B A' B') : St K (L + 1) (A' + B') := by
  obtain ⟨cA, rA, oA, pA⟩ := hA
  obtain ⟨cB, rB, oB, pB⟩ := hB
  obtain ⟨cA', cB', hr, h1, h2, h3, h4⟩ := hc.real (K := K) cA cB pA pB
  refine ⟨glue 1 cA' cB', ?_, ?_, ?_⟩
  · rw [init_succ]
    exact (Reach.glue rA rB 1).trans' hr
  · intro p hp
    match p with
    | [] => rfl
    | false :: q => simp only [glue]; rw [h3 q (by simp at hp; omega)]; exact oA q (by simp at hp; omega)
    | true :: q => simp only [glue]; rw [h4 q (by simp at hp; omega)]; exact oB q (by simp at hp; omega)
  · rw [pop_glue, if_neg (by omega), h1, h2, zero_add]

end Cup
