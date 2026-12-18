/-
The level game (milestone M3, second part): level steps given by counts (Lemma 3.2(a)), mixtures of states,
the shaving reduction (Lemma 3.2(b), Theorem 3.3), conservation of cups.
-/
import Cup.Level

namespace Cup

open Finsupp

/-- Pointwise arithmetic of populations: unfold and call `omega`. -/
macro "pop_pt" : tactic => `(tactic| (
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Finsupp.smul_apply, smul_eq_mul,
    Nat.mul_succ, Nat.succ_mul, zero_mul, mul_zero, add_zero, zero_add] at *
  split_ifs at * <;> subst_vars <;> omega))

/-- One receiver of type `(b, j)` in the second half receives `k` movers of type `m` from the first half. -/
theorem Cross.feed {L : ℕ} (m : ℕ × ℕ) (j : ℕ) (hd : m.1 + m.2 + j = 2 * L) :
    ∀ (k b : ℕ) (A B : Pop), k ≤ A m → B (b, j) ≠ 0 →
      Cross L A B (A - single m k) (B - single (b, j) 1 + single (b + k * m.1, j) 1)
  | 0, b, A, B, _, hB => by
    have e1 : A - single m 0 = A := by simp
    have e2 : B - single (b, j) 1 + single (b + 0 * m.1, j) 1 = B := by
      ext t; pop_pt
    rw [e1, e2]; exact Cross.refl _ _
  | k + 1, b, A, B, hA, hB => by
    refine Cross.lr A B _ _ m (b, j) (by omega) hB hd ?_
    have ih := Cross.feed m j hd k (b + m.1) (A - single m 1) (B - single (b, j) 1 + single (b + m.1, j) 1)
      (by simp only [Finsupp.tsub_apply, Finsupp.single_apply, if_true]; omega)
      (by simp only [Finsupp.add_apply, Finsupp.single_apply, if_true]; omega)
    have eA : A - single m (k + 1) = A - single m 1 - single m k := by
      ext t; pop_pt
    have eB : B - single (b, j) 1 + single (b + (k + 1) * m.1, j) 1
        = B - single (b, j) 1 + single (b + m.1, j) 1 - single (b + m.1, j) 1
          + single (b + m.1 + k * m.1, j) 1 := by
      have e : b + (k + 1) * m.1 = b + m.1 + k * m.1 := by ring
      rw [e]
      generalize (b, j) = t0
      generalize (b + m.1, j) = t1
      generalize (b + m.1 + k * m.1, j) = t2
      ext t; pop_pt
    rw [eA, eB]; exact ih

/-- `n` receivers of type `(b, j)` in the second half each receive `k` movers of type `m` from the first. -/
theorem Cross.multi {L : ℕ} (m : ℕ × ℕ) (b j k : ℕ) (hd : m.1 + m.2 + j = 2 * L) :
    ∀ (n : ℕ) (A B : Pop), k * n ≤ A m → n ≤ B (b, j) →
      Cross L A B (A - single m (k * n)) (B - single (b, j) n + single (b + k * m.1, j) n)
  | 0, A, B, _, _ => by
    have e1 : A - single m (k * 0) = A := by simp
    have e2 : B - single (b, j) 0 + single (b + k * m.1, j) 0 = B := by simp
    rw [e1, e2]; exact Cross.refl _ _
  | n + 1, A, B, hA, hB => by
    have h1 := Cross.feed m j hd k b A B (by rw [Nat.mul_succ] at hA; omega) (by omega)
    have h2 := Cross.multi m b j k hd n (A - single m k) (B - single (b, j) 1 + single (b + k * m.1, j) 1)
      (by rw [Nat.mul_succ] at hA; simp only [Finsupp.tsub_apply, Finsupp.single_apply, if_true]; omega)
      (by simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, if_true]; omega)
    have eA : A - single m (k * (n + 1)) = A - single m k - single m (k * n) := by
      ext t; pop_pt
    have eB : B - single (b, j) (n + 1) + single (b + k * m.1, j) (n + 1)
        = B - single (b, j) 1 + single (b + k * m.1, j) 1 - single (b, j) n + single (b + k * m.1, j) n := by
      generalize (b + k * m.1, j) = t1
      generalize hb : (b, j) = t0 at hB
      ext t; pop_pt
    rw [eA, eB]; exact h1.trans h2

/-- The data of a step of a level certificate: movers of type `m`, receivers of type `(b, j)`, every
receiver gets `k` movers, `n` receivers in each half. -/
structure SD where
  m : ℕ × ℕ
  b : ℕ
  j : ℕ
  k : ℕ
  n : ℕ

/-- Objects used by a step in each half. -/
noncomputable def SD.used (s : SD) : Pop := single (s.b, s.j) s.n + single s.m (s.k * s.n)

/-- Objects produced by a step in each half. -/
noncomputable def SD.made (s : SD) : Pop := single (s.b + s.k * s.m.1, s.j) s.n

noncomputable def usedL (ss : List SD) : Pop := (ss.map SD.used).sum

noncomputable def madeL (ss : List SD) : Pop := (ss.map SD.made).sum

/-- A step played symmetrically in both directions. -/
theorem Cross.sym {L : ℕ} (s : SD) (hd : s.m.1 + s.m.2 + s.j = 2 * L) (A B : Pop) (hA : s.used ≤ A)
    (hB : s.used ≤ B) : Cross L A B (A - s.used + s.made) (B - s.used + s.made) := by
  obtain ⟨m, b, j, k, n⟩ := s
  simp only [SD.used, SD.made] at *
  have hAm := hA m
  have hAr := hA (b, j)
  have hBm := hB m
  have hBr := hB (b, j)
  have h1 := Cross.multi m b j k hd n A B (by pop_pt) (by pop_pt)
  have h2 := (Cross.multi m b j k hd n (B - single (b, j) n + single (b + k * m.1, j) n)
    (A - single m (k * n)) (by pop_pt) (by pop_pt)).swap
  have eA : A - (single (b, j) n + single m (k * n)) + single (b + k * m.1, j) n
      = A - single m (k * n) - single (b, j) n + single (b + k * m.1, j) n := by
    ext t; pop_pt
  have eB : B - (single (b, j) n + single m (k * n)) + single (b + k * m.1, j) n
      = B - single (b, j) n + single (b + k * m.1, j) n - single m (k * n) := by
    clear hAm hAr hBr h1 h2 eA hA
    have hBt := hB
    generalize (b + k * m.1, j) = t1 at *
    generalize (b, j) = t0 at *
    ext t
    have := hB t
    pop_pt
  rw [eA, eB]; exact h1.trans h2

/-- A list of steps played at one level, given that enough objects are available. -/
theorem Cross.steps {L : ℕ} : ∀ (ss : List SD) (A : Pop), (∀ s ∈ ss, s.m.1 + s.m.2 + s.j = 2 * L) →
    usedL ss ≤ A → Cross L A A (A - usedL ss + madeL ss) (A - usedL ss + madeL ss)
  | [], A, _, _ => by
    have e : A - usedL [] + madeL [] = A := by simp [usedL, madeL]
    rw [e]; exact Cross.refl _ _
  | s :: ss, A, hl, hU => by
    have hU' : s.used + usedL ss ≤ A := by simpa [usedL] using hU
    have h1 := Cross.sym s (hl s (by simp)) A A (le_trans (by simp) hU') (le_trans (by simp) hU')
    have h2 := Cross.steps ss (A - s.used + s.made) (fun s' hs' => hl s' (by simp [hs'])) (by
      intro t
      have := hU' t
      simp only [Finsupp.add_apply, Finsupp.tsub_apply] at *
      omega)
    have e : A - usedL (s :: ss) + madeL (s :: ss) = A - s.used + s.made - usedL ss + madeL ss := by
      ext t
      have := hU' t
      simp only [usedL, madeL, List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.tsub_apply] at *
      omega
    rw [e]; exact h1.trans h2

/-- Lemma 3.2(a), one level: a state, played in both halves, followed by a list of steps. -/
theorem St.steps {K L : ℕ} {X : Pop} (hK : K ≤ L) (hX : St K L X) (ss : List SD)
    (hl : ∀ s ∈ ss, s.m.1 + s.m.2 + s.j = 2 * (L + 1)) (hU : usedL ss ≤ X) :
    St K (L + 1) (2 • (X - usedL ss + madeL ss)) := by
  have := St.level hK hX hX (Cross.steps ss X hl hU)
  rwa [← two_smul ℕ] at this

/-- Fact (iii): a state played in both halves. -/
theorem St.double {K L : ℕ} {X : Pop} (hK : K ≤ L) (hX : St K L X) : St K (L + 1) (2 • X) := by
  have := St.level hK hX hX (Cross.refl _ _)
  rwa [← two_smul ℕ] at this

theorem St.lift {K L : ℕ} {X : Pop} (hK : K ≤ L) (hX : St K L X) : ∀ n : ℕ, St K (L + n) (2 ^ n • X)
  | 0 => by simpa using hX
  | n + 1 => by
    have := St.double (by omega : K ≤ L + n) (St.lift hK hX n)
    rwa [smul_smul, ← pow_succ'] at this

/-! ### Mixtures -/

/-- The weighted sum of a list of populations. -/
noncomputable def wsum (ws : List (ℕ × Pop)) : Pop := (ws.map fun w => w.1 • w.2).sum

theorem wsum_split (Q : Pop → Prop) : ∀ (ws : List (ℕ × Pop)) (a b : ℕ), (ws.map Prod.fst).sum = a + b →
    (∀ w ∈ ws, Q w.2) →
    ∃ w1 w2 : List (ℕ × Pop), (w1.map Prod.fst).sum = a ∧ (w2.map Prod.fst).sum = b ∧
      wsum ws = wsum w1 + wsum w2 ∧ (∀ w ∈ w1, Q w.2) ∧ (∀ w ∈ w2, Q w.2)
  | [], a, b, h, _ => by
    simp only [List.map_nil, List.sum_nil] at h
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    exact ⟨[], [], by simp [ha], by simp [hb], by simp [wsum], by simp, by simp⟩
  | (t, P) :: ws, a, b, h, hQ => by
    simp only [List.map_cons, List.sum_cons] at h
    obtain ⟨w1, w2, h1, h2, h3, h4, h5⟩ := wsum_split Q ws (a - min t a) (b - (t - min t a)) (by omega)
      (fun w hw => hQ w (by simp [hw]))
    refine ⟨(min t a, P) :: w1, (t - min t a, P) :: w2, by simp [h1], by simp [h2]; omega, ?_, ?_, ?_⟩
    · simp only [wsum, List.map_cons, List.sum_cons] at *
      rw [h3]
      have : t • P = min t a • P + (t - min t a) • P := by
        rw [← add_smul]; congr 1; omega
      rw [this]; abel
    · intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact hQ (t, P) (by simp)
      · exact h4 w hw
    · intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact hQ (t, P) (by simp)
      · exact h5 w hw

theorem wsum_eq_zero : ∀ (ws : List (ℕ × Pop)), (ws.map Prod.fst).sum = 0 → wsum ws = 0
  | [], _ => by simp [wsum]
  | (t, P) :: ws, h => by
    simp only [List.map_cons, List.sum_cons] at h
    have := wsum_eq_zero ws (by omega)
    simp only [wsum, List.map_cons, List.sum_cons] at *
    rw [this, show t = 0 by omega]; simp

theorem wsum_one : ∀ (ws : List (ℕ × Pop)), (ws.map Prod.fst).sum = 1 → ∃ w ∈ ws, wsum ws = w.2
  | [], h => by simp at h
  | (t, P) :: ws, h => by
    simp only [List.map_cons, List.sum_cons] at h
    by_cases ht : t = 0
    · obtain ⟨w, hw, e⟩ := wsum_one ws (by omega)
      refine ⟨w, by simp [hw], ?_⟩
      simp only [wsum, List.map_cons, List.sum_cons] at *
      rw [e, ht]; simp
    · refine ⟨(t, P), by simp, ?_⟩
      have := wsum_eq_zero ws (by omega)
      simp only [wsum, List.map_cons, List.sum_cons] at *
      rw [this, show t = 1 by omega]; simp

/-- States placed in the `2^N` subtrees of height `l` below a vertex of height `l + N`, in prescribed
proportions. -/
theorem St.mix {K l : ℕ} (hK : K ≤ l) : ∀ (N : ℕ) (ws : List (ℕ × Pop)), (∀ w ∈ ws, St K l w.2) →
    (ws.map Prod.fst).sum = 2 ^ N → St K (l + N) (wsum ws)
  | 0, ws, hw, hs => by
    obtain ⟨w, hw', e⟩ := wsum_one ws (by simpa using hs)
    rw [e]; exact hw w hw'
  | N + 1, ws, hw, hs => by
    obtain ⟨w1, w2, h1, h2, h3, h4, h5⟩ := wsum_split (St K l) ws (2 ^ N) (2 ^ N) (by rw [hs]; ring) hw
    rw [h3]
    exact St.level (by omega : K ≤ l + N) (St.mix hK N w1 h4 h1) (St.mix hK N w2 h5 h2) (Cross.refl _ _)

/-! ### Conservation of cups -/

/-- The number of cups on the vertices of `T_L`. -/
def total : ℕ → Config → ℕ
  | 0, c => c []
  | L + 1, c => c [] + total L (fun q => c (false :: q)) + total L (fun q => c (true :: q))

theorem total_init : ∀ h : ℕ, total h (init h) = 2 ^ (h + 1) - 1
  | 0 => by simp [total, init]
  | h + 1 => by
    have e : ∀ b : Bool, (fun q => init (h + 1) (b :: q)) = init h := by
      intro b; funext q; simp [init]
    have := total_init h
    have hp : 1 ≤ 2 ^ (h + 1) := Nat.one_le_two_pow
    simp only [total, e, this]
    simp only [init, List.length_nil, Nat.zero_le, if_true]
    rw [pow_succ 2 (h + 1)]; omega

theorem total_upd : ∀ (L : ℕ) (c : Config) (p : V) (n : ℕ), p.length ≤ L →
    total L (upd c p n) + c p = total L c + n
  | 0, c, p, n, h1 => by
    have : p = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    simp only [total, upd, if_true]; omega
  | L + 1, c, p, n, h1 => by
    match p with
    | [] =>
      simp only [total, upd_nil_cons]
      simp only [upd, if_true]
      linarith
    | false :: q =>
      have ih := total_upd L (fun q => c (false :: q)) q n (by simpa using h1)
      simp only [total, upd_cons_same, upd_cons_diff c n false true (by decide)] at *
      have e : upd c (false :: q) n [] = c [] := by simp [upd]
      rw [e]; linarith
    | true :: q =>
      have ih := total_upd L (fun q => c (true :: q)) q n (by simpa using h1)
      simp only [total, upd_cons_same, upd_cons_diff c n true false (by decide)] at *
      have e : upd c (true :: q) n [] = c [] := by simp [upd]
      rw [e]; linarith

theorem move_eq_upd (c : Config) (u v : V) (huv : u ≠ v) :
    move c u v = upd (upd c u 0) v (c u + c v) := by
  funext q
  unfold move upd
  by_cases e1 : q = u
  · subst e1; simp [huv]
  · by_cases e2 : q = v
    · subst e2; simp [e1]
    · simp [e1, e2]

theorem Step.total {h : ℕ} {c c' : Config} (s : Step h c c') : total h c' = total h c := by
  cases s with
  | mk u v hu hv h1 h2 h3 =>
    have huv : u ≠ v := by
      rintro rfl
      rw [dist_self] at h3
      exact h1 h3.symm
    rw [move_eq_upd c u v huv]
    have a1 := total_upd h (upd c u 0) v (c u + c v) hv
    have a2 := total_upd h c u 0 hu
    have e : upd c u 0 v = c v := by simp [upd, Ne.symm huv]
    rw [e] at a1; omega

theorem Reach.total {h : ℕ} {c c' : Config} (s : Reach h c c') : Cup.total h c' = Cup.total h c := by
  induction s with
  | refl => rfl
  | tail _ st ih => rw [st.total, ih]

theorem total_zero : ∀ (L : ℕ) (c : Config), (∀ p, c p = 0) → total L c = 0
  | 0, c, h => by simp [total, h]
  | L + 1, c, h => by
    have e : ∀ b : Bool, (fun q => c (b :: q)) = fun _ => 0 := fun b => funext fun q => h _
    simp only [total, h, e, total_zero L (fun _ => 0) (fun _ => rfl)]

theorem total_rootOnly (L : ℕ) (c : Config) (h : ∀ p, p ≠ [] → c p = 0) : total L c = c [] := by
  cases L with
  | zero => rfl
  | succ L =>
    have e : ∀ b : Bool, (fun q => c (b :: q)) = fun _ => 0 := fun b => funext fun q => h _ (by simp)
    simp only [total, e, total_zero L (fun _ => 0) (fun _ => rfl), add_zero]

/-- If all cups outside the root are gone, the root holds all `2^(h+1) - 1` cups. -/
theorem solvable_of_rootOnly {h : ℕ} {c : Config} (hr : Reach h (init h) c) (hz : ∀ p, p ≠ [] → c p = 0) :
    Solvable h [] := by
  refine ⟨Nat.zero_le _, ?_⟩
  have e : c = solved h [] := by
    funext p
    by_cases hp : p = []
    · subst hp
      have := hr.total
      rw [total_init, total_rootOnly h c hz] at this
      simp [solved, this]
    · simp [solved, hp, hz p hp]
  rwa [e] at hr

/-! ### Shaving (Lemma 3.2(b) and Theorem 3.3) -/

/-- All vertices of `T_n`. -/
def allV : ℕ → List V
  | 0 => [[]]
  | n + 1 => [] :: ((allV n).map (false :: ·) ++ (allV n).map (true :: ·))

theorem mem_allV : ∀ (n : ℕ) (p : V), p.length ≤ n → p ∈ allV n
  | 0, p, h => by
    have : p = [] := List.length_eq_zero_iff.mp (by omega)
    simp [allV, this]
  | n + 1, p, h => by
    match p with
    | [] => simp [allV]
    | false :: q => simp [allV, mem_allV n q (by simpa using h)]
    | true :: q => simp [allV, mem_allV n q (by simpa using h)]

/-- The invariant while the complete bottom stacks jump to the root. -/
def CollectInv (h K : ℕ) (c : Config) : Prop :=
  (∀ p : V, p ≠ [] → p.length + K < h → c p = 1) ∧ c [] ≠ 0 ∧
    (∀ p : V, h ≤ p.length + K → c p = 0 ∨ (c p = p.length ∧ p.length ≤ h))

theorem collect {h K : ℕ} (hK : K < h) : ∀ (vs : List V) (c : Config), CollectInv h K c →
    ∃ c' : Config, Reach h c c' ∧ CollectInv h K c' ∧ (∀ p ∈ vs, h ≤ p.length + K → c' p = 0) ∧
      (∀ p : V, h ≤ p.length + K → c p = 0 → c' p = 0)
  | [], c, hc => ⟨c, Relation.ReflTransGen.refl, hc, by simp, fun _ _ h => h⟩
  | p :: vs, c, hc => by
    obtain ⟨c1, r1, ⟨i1, i2, i3⟩, cl1, z1⟩ := collect hK vs c hc
    by_cases hp : h ≤ p.length + K ∧ c1 p ≠ 0
    · obtain ⟨hp1, hp2⟩ := hp
      have hp3 : c1 p = p.length ∧ p.length ≤ h := by
        rcases i3 p hp1 with h0 | h0
        · exact absurd h0 hp2
        · exact h0
      have hpne : p ≠ [] := by
        rintro rfl; simp at hp1; omega
      have hbot : ∀ q : V, h ≤ q.length + K → q ≠ [] := by
        rintro q hq rfl; simp at hq; omega
      refine ⟨move c1 p [], r1.trans' (Reach.single c1 p [] hp3.2 (Nat.zero_le _) hp2 i2 (by simp [hp3.1])),
        ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · intro q hq1 hq2
        have : q ≠ p := by rintro rfl; omega
        simp [move, this, hq1, i1 q hq1 hq2]
      · simp [move, Ne.symm hpne]; exact fun _ => i2
      · intro q hq
        by_cases e : q = p
        · left; simp [move, e]
        · simp only [move, if_neg e, if_neg (hbot q hq)]; exact i3 q hq
      · intro q hq hq2
        by_cases e : q = p
        · simp [move, e]
        · simp only [move, if_neg e, if_neg (hbot q hq2)]
          rcases List.mem_cons.mp hq with h0 | h0
          · exact absurd h0 e
          · exact cl1 q h0 hq2
      · intro q hq hq0
        by_cases e : q = p
        · simp [move, e]
        · simp only [move, if_neg e, if_neg (hbot q hq)]; exact z1 q hq hq0
    · refine ⟨c1, r1, ⟨i1, i2, i3⟩, ?_, z1⟩
      intro q hq hq2
      rcases List.mem_cons.mp hq with h0 | h0
      · subst h0
        by_contra hne
        exact hp ⟨hq2, hne⟩
      · exact cl1 q h0 hq2

/-- Lemma 3.2(b) with Theorem 3.3: if the bottom `K + 1` layers of `T_h` can be turned into stacks of weight
`h` (size + height `= h`), then root-solvability of `T_(h-K-1)` implies root-solvability of `T_h`. -/
theorem St.shave {K h : ℕ} {X : Pop} (hX : St K h X) (hK : K < h) (hw : ∀ t : ℕ × ℕ, X t ≠ 0 → t.1 + t.2 = h)
    (hs : Solvable (h - K - 1) []) : Solvable h [] := by
  obtain ⟨c, rc, oc, pc⟩ := hX
  have hinv : CollectInv h K c := by
    refine ⟨fun p _ hp => oc p hp, by rw [oc [] (by simpa using hK)]; exact one_ne_zero, ?_⟩
    intro p hp
    by_cases hph : p.length ≤ h
    · by_cases h0 : c p = 0
      · exact Or.inl h0
      · right
        have := hw _ (pc ▸ pop_of_vertex K h c p hph hp h0)
        simp only at this
        exact ⟨by omega, hph⟩
    · left
      exact rc.zero_stays p (by simp [init, hph])
  obtain ⟨c', r', ⟨i1, i2, i3⟩, cl, _⟩ := collect hK (allV h) c hinv
  have hbot0 : ∀ p : V, h ≤ p.length + K → c' p = 0 := by
    intro p hp
    by_cases hph : p.length ≤ h
    · exact cl p (mem_allV h p hph) hp
    · rcases i3 p hp with h0 | h0
      · exact h0
      · exact absurd h0.2 hph
  have e : c' = addAt (init (h - K - 1)) [] (c' [] - 1) := by
    funext p
    by_cases hp : p = []
    · subst hp; simp [addAt, init]; omega
    · by_cases hb : p.length + K < h
      · simp [addAt, hp, init, i1 p hp hb]; omega
      · simp [addAt, hp, init, hbot0 p (by omega)]; omega
  have r2 : Reach h c' (addAt (solved (h - K - 1) []) [] (c' [] - 1)) := by
    have := (hs.2.mono (by omega : h - K - 1 ≤ h)).addAt [] (c' [] - 1) (by
      simp only [solved, if_true]
      have : 1 ≤ 2 ^ (h - K - 1) := Nat.one_le_two_pow
      rw [pow_succ]; omega)
    rwa [← e] at this
  refine solvable_of_rootOnly ((rc.trans' r').trans' r2) ?_
  intro p hp
  simp [addAt, solved, hp]

/-! ### Fact (i): counting cups in a state -/

/-- The number of cups on the bottom vertices. -/
def btotal (K : ℕ) : ℕ → Config → ℕ
  | 0, c => c []
  | L + 1, c => (if L + 1 ≤ K then c [] else 0) + btotal K L (fun q => c (false :: q))
      + btotal K L (fun q => c (true :: q))

theorem obj_sum (a j : ℕ) : (obj a j).sum (fun t n => n * t.1) = a := by
  unfold obj
  by_cases h : a = 0
  · simp [h]
  · simp [h, Finsupp.sum_single_index]

theorem pop_sum_add (X Y : Pop) :
    (X + Y).sum (fun t n => n * t.1) = X.sum (fun t n => n * t.1) + Y.sum (fun t n => n * t.1) :=
  Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

theorem pop_sum (K : ℕ) : ∀ (L : ℕ) (c : Config), (pop K L c).sum (fun t n => n * t.1) = btotal K L c
  | 0, c => by simp [pop, btotal, obj_sum]
  | L + 1, c => by
    simp only [pop, btotal, pop_sum_add, pop_sum K L]
    by_cases h : L + 1 ≤ K
    · simp [h, obj_sum]
    · simp [h]

theorem total_btotal (K : ℕ) : ∀ (L : ℕ) (c : Config), (∀ p : V, p.length + K < L → c p = 1) →
    total L c + 1 = btotal K L c + 2 ^ (L - K)
  | 0, c, _ => by simp [total, btotal]
  | L + 1, c, h => by
    have h1 := total_btotal K L (fun q => c (false :: q)) (fun p hp => h _ (by simp; omega))
    have h2 := total_btotal K L (fun q => c (true :: q)) (fun p hp => h _ (by simp; omega))
    simp only [total, btotal]
    by_cases hK : L + 1 ≤ K
    · have e1 : L + 1 - K = 0 := by omega
      have e2 : L - K = 0 := by omega
      simp only [e1, e2, if_pos hK, pow_zero] at *
      omega
    · have e1 : L + 1 - K = (L - K) + 1 := by omega
      have hr : c [] = 1 := h [] (by simp; omega)
      simp only [e1, if_neg hK, pow_succ, hr] at *
      omega

/-- Fact (i): the bottom vertices of `T_L` carry `2^(L+1) - 2^(L-K)` cups in any state. -/
theorem St.mass {K L : ℕ} {X : Pop} (hX : St K L X) :
    X.sum (fun t n => n * t.1) + 2 ^ (L - K) = 2 ^ (L + 1) := by
  obtain ⟨c, rc, oc, pc⟩ := hX
  have h1 := total_btotal K L c oc
  have h2 := rc.total
  rw [total_init] at h2
  have hp : 1 ≤ 2 ^ (L + 1) := Nat.one_le_two_pow
  rw [← pc, pop_sum]
  omega

end Cup
