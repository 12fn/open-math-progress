/-
Computable certificates (milestone M3, third part): populations as association lists, the verified checker
for shave certificates (Definition 3.1), states (Definition 4.1) and Lemma 4.2.
-/
import Cup.Shave

namespace Cup


/-- A population written as a list of `(type, multiplicity)` (types may repeat). -/
abbrev AL := List ((ℕ × ℕ) × ℕ)

/-- The population denoted by a list. -/
noncomputable def toPop (l : AL) : Pop := (l.map fun e => Finsupp.single e.1 e.2).sum

/-- Multiplicity of a type in a list. -/
def cnt : AL → ℕ × ℕ → ℕ
  | [], _ => 0
  | e :: l, t => (if e.1 == t then e.2 else 0) + cnt l t

theorem toPop_nil : toPop [] = 0 := rfl

theorem toPop_cons (e : (ℕ × ℕ) × ℕ) (l : AL) : toPop (e :: l) = Finsupp.single e.1 e.2 + toPop l := by
  simp [toPop]

theorem toPop_append (l1 l2 : AL) : toPop (l1 ++ l2) = toPop l1 + toPop l2 := by
  simp [toPop]

theorem toPop_apply (l : AL) (t : ℕ × ℕ) : toPop l t = cnt l t := by
  induction l with
  | nil => simp [toPop, cnt]
  | cons e l ih =>
    rw [toPop_cons, Finsupp.add_apply, ih, cnt, Finsupp.single_apply]
    by_cases h : e.1 = t <;> simp [h]

theorem cnt_eq_zero (l : AL) (t : ℕ × ℕ) (h : ∀ e ∈ l, e.1 ≠ t) : cnt l t = 0 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have h1 : e.1 ≠ t := h e (by simp)
    simp [cnt, h1, ih (fun e' he' => h e' (by simp [he']))]

theorem cnt_ne_zero (l : AL) (t : ℕ × ℕ) (h : cnt l t ≠ 0) : ∃ e ∈ l, e.1 = t ∧ e.2 ≠ 0 := by
  induction l with
  | nil => simp [cnt] at h
  | cons e l ih =>
    by_cases h1 : e.1 = t ∧ e.2 ≠ 0
    · exact ⟨e, by simp, h1⟩
    · have : cnt l t ≠ 0 := by
        intro h0
        apply h
        simp only [cnt, h0, add_zero]
        by_cases h2 : e.1 = t
        · have : e.2 = 0 := by by_contra h3; exact h1 ⟨h2, h3⟩
          simp [this]
        · simp [h2]
      obtain ⟨e', he', h'⟩ := ih this
      exact ⟨e', by simp [he'], h'⟩

/-- Equality of the populations denoted by two lists, decided on the types that occur. -/
def eqPop (l1 l2 : AL) : Bool := (l1 ++ l2).all fun e => cnt l1 e.1 == cnt l2 e.1

theorem eqPop_sound {l1 l2 : AL} (h : eqPop l1 l2 = true) : toPop l1 = toPop l2 := by
  ext t
  rw [toPop_apply, toPop_apply]
  by_cases ht : ∃ e ∈ l1 ++ l2, e.1 = t
  · obtain ⟨e, he, rfl⟩ := ht
    have := List.all_eq_true.mp h e he
    simpa using this
  · push Not at ht
    rw [cnt_eq_zero l1 t (fun e he => ht e (by simp [he])), cnt_eq_zero l2 t (fun e he => ht e (by simp [he]))]

/-- Multiply all multiplicities by `c`. -/
def scaleAL (c : ℕ) (l : AL) : AL := l.map fun e => (e.1, c * e.2)

theorem toPop_scale (c : ℕ) (l : AL) : toPop (scaleAL c l) = c • toPop l := by
  induction l with
  | nil => simp [scaleAL, toPop]
  | cons e l ih =>
    have : scaleAL c (e :: l) = (e.1, c * e.2) :: scaleAL c l := rfl
    rw [this, toPop_cons, toPop_cons, ih, smul_add]
    congr 1
    ext t; simp [Finsupp.single_apply]

/-! ### Populations of explicit configurations -/

/-- The population of a concrete tree whose root has height `j`. -/
def CT.popL : CT → ℕ → AL
  | CT.nil, _ => []
  | CT.node n l r, j => (if n = 0 then [] else [((n, j), 1)]) ++ (l.popL (j - 1) ++ r.popL (j - 1))

theorem toPop_objL (n j : ℕ) : toPop (if n = 0 then [] else [((n, j), 1)]) = obj n j := by
  by_cases h : n = 0 <;> simp [h, toPop, obj]

theorem CT.popL_sound (K : ℕ) : ∀ (L : ℕ) (t : CT), CT.Full L t → L ≤ K → toPop (t.popL L) = pop K L t.get := by
  intro L
  induction L with
  | zero =>
    intro t ht _
    match t, ht with
    | CT.node n CT.nil CT.nil, _ =>
      simp only [CT.popL, toPop_append, toPop_objL, toPop_nil, add_zero, pop, CT.get]
  | succ L ih =>
    intro t ht hK
    match t, ht with
    | CT.node n l r, ⟨hl, hr⟩ =>
      have e1 : (fun q => (CT.node n l r).get (false :: q)) = l.get := rfl
      have e2 : (fun q => (CT.node n l r).get (true :: q)) = r.get := rfl
      simp only [CT.popL, toPop_append, toPop_objL, pop, e1, e2, Nat.add_sub_cancel, if_pos hK,
        ih l hl (by omega), ih r hr (by omega), CT.get]
      abel

/-! ### Shave certificates (Definition 3.1) -/

/-- A step `(L, (b, j), i, k, u)` of a shave certificate. -/
structure ShStep where
  L : ℕ
  b : ℕ
  j : ℕ
  i : ℕ
  k : ℕ
  u : ℕ

/-- A shave certificate for `(h, K)`: base options `(c_t, M_t)` (the population `P_t` is recomputed by
replaying `M_t` in `T_K`) and steps. -/
structure ShCert where
  h : ℕ
  K : ℕ
  L0 : ℕ
  L1 : ℕ
  Lmax : ℕ
  base : List (ℕ × List (V × V))
  steps : List ShStep
  /-- witnesses: for each level `L0 < L ≤ Lmax` the population `X_(L-1) - used_L` (they are checked, not
  trusted; they only keep the kernel computation flat) -/
  rests : List AL

/-- `X_(L0)` as a list: replay every base option in `T_K` and weight its population by `c_t`. -/
def basePop (K : ℕ) : List (ℕ × List (V × V)) → Option AL
  | [] => some []
  | o :: rest =>
    match CT.run (CT.full K) o.2, basePop K rest with
    | some t, some al => some (scaleAL o.1 (t.popL K) ++ al)
    | _, _ => none

theorem basePop_sound (K : ℕ) : ∀ (base : List (ℕ × List (V × V))) (al : AL), basePop K base = some al →
    ∃ ws : List (ℕ × Pop), (∀ w ∈ ws, St K K w.2) ∧ (ws.map Prod.fst).sum = (base.map Prod.fst).sum ∧
      wsum ws = toPop al
  | [], al, h => by
    simp only [basePop, Option.some.injEq] at h
    subst h
    exact ⟨[], by simp, by simp, by simp [wsum, toPop]⟩
  | o :: rest, al, h => by
    unfold basePop at h
    split at h
    · rename_i t al' ht hal
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨ws, h1, h2, h3⟩ := basePop_sound K rest al' hal
      obtain ⟨hf, hr⟩ := CT.run_sound (CT.full_Full K) ht
      rw [CT.full_get] at hr
      have hst : St K K (toPop (t.popL K)) :=
        ⟨t.get, hr, fun p hp => absurd hp (by omega), (CT.popL_sound K K t hf le_rfl).symm⟩
      refine ⟨(o.1, toPop (t.popL K)) :: ws, ?_, by simp [h2], ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hst
        · exact h1 w hw
      · simp only [wsum, List.map_cons, List.sum_cons] at *
        rw [toPop_append, toPop_scale, h3]
    · exact absurd h (by simp)

/-- The step data at level `L` with `n = u * unit`. -/
def ShStep.toSD (L unit : ℕ) (s : ShStep) : SD := ⟨(2 * L - s.i - s.j, s.i), s.b, s.j, s.k, s.u * unit⟩

def SD.usedAL (s : SD) : AL := [((s.b, s.j), s.n), (s.m, s.k * s.n)]

def SD.madeAL (s : SD) : AL := [((s.b + s.k * s.m.1, s.j), s.n)]

theorem toPop_usedAL : ∀ ss : List SD, toPop (ss.flatMap SD.usedAL) = usedL ss
  | [] => by simp [toPop, usedL]
  | s :: ss => by
    have := toPop_usedAL ss
    simp only [List.flatMap_cons, toPop_append, this, usedL, List.map_cons, List.sum_cons]
    simp [SD.usedAL, SD.used, toPop]

theorem toPop_madeAL : ∀ ss : List SD, toPop (ss.flatMap SD.madeAL) = madeL ss
  | [] => by simp [toPop, madeL]
  | s :: ss => by
    have := toPop_madeAL ss
    simp only [List.flatMap_cons, toPop_append, this, madeL, List.map_cons, List.sum_cons]
    simp [SD.madeAL, SD.made, toPop]

/-- One level: `X_L = 2 (X_(L-1) - used + made)`, with the check `used ≤ X_(L-1)`; `rest` is the claimed
value of `X_(L-1) - used`. -/
def levelStep (cur : AL) (sds : List SD) (rest : AL) : Option AL :=
  if eqPop cur (sds.flatMap SD.usedAL ++ rest) then some (scaleAL 2 (rest ++ sds.flatMap SD.madeAL)) else none

theorem levelStep_sound {cur cur' rest : AL} {sds : List SD} (h : levelStep cur sds rest = some cur') :
    usedL sds ≤ toPop cur ∧ toPop cur' = 2 • (toPop cur - usedL sds + madeL sds) := by
  unfold levelStep at h
  split at h
  · rename_i he
    have e := eqPop_sound he
    rw [toPop_append, toPop_usedAL] at e
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨by rw [e]; exact le_self_add, ?_⟩
    rw [toPop_scale, toPop_append, toPop_madeAL, e, add_tsub_cancel_left]
  · exact absurd h (by simp)

/-- Levels `L+1, ..., L+n`, where `n` is the number of witnesses. -/
def runLevels (steps : List ShStep) (L1 : ℕ) : List AL → ℕ → AL → Option AL
  | [], _, cur => some cur
  | rest :: rs, L, cur =>
    let sds := (steps.filter fun s => s.L == L + 1).map (ShStep.toSD (L + 1) (2 ^ (L - L1)))
    if sds.all fun s => s.m.1 + s.m.2 + s.j == 2 * (L + 1) then
      match levelStep cur sds rest with
      | some cur' => runLevels steps L1 rs (L + 1) cur'
      | none => none
    else none

theorem runLevels_sound (K : ℕ) (steps : List ShStep) (L1 : ℕ) : ∀ (rs : List AL) (L : ℕ) (cur cur' : AL), K ≤ L →
    St K L (toPop cur) → runLevels steps L1 rs L cur = some cur' → St K (L + rs.length) (toPop cur')
  | [], L, cur, cur', _, hst, h => by
    simp only [runLevels, Option.some.injEq] at h
    subst h; exact hst
  | rest :: rs, L, cur, cur', hK, hst, h => by
    unfold runLevels at h
    simp only at h
    split at h
    · rename_i hall
      split at h
      · rename_i cur1 h1
        obtain ⟨hU, hE⟩ := levelStep_sound h1
        have hst1 : St K (L + 1) (toPop cur1) := by
          rw [hE]
          refine St.steps hK hst _ ?_ hU
          intro s hs
          have := List.all_eq_true.mp hall s hs
          simpa using this
        have := runLevels_sound K steps L1 rs (L + 1) cur1 cur' (by omega) hst1 h
        rwa [show L + 1 + rs.length = L + (rest :: rs).length by simp; omega] at this
      · exact absurd h (by simp)
    · exact absurd h (by simp)

/-- Run a shave certificate: the population `X_(Lmax)`, if all checks of Definition 3.1 (1)-(3) pass. -/
def shaveRun (c : ShCert) : Option AL :=
  match basePop c.K c.base with
  | some al =>
    if (c.base.map Prod.fst).sum == 2 ^ (c.L0 - c.K) && decide (c.K ≤ c.L0) && c.L0 + c.rests.length == c.Lmax then
      runLevels c.steps c.L1 c.rests c.L0 al
    else none
  | none => none

/-- Lemma 3.2(a). -/
theorem shaveRun_sound {c : ShCert} {al : AL} (h : shaveRun c = some al) : St c.K c.Lmax (toPop al) := by
  unfold shaveRun at h
  split at h
  · rename_i al0 hb
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      obtain ⟨ws, w1, w2, w3⟩ := basePop_sound c.K c.base al0 hb
      have hst := St.mix (le_refl c.K) (c.L0 - c.K) ws w1 (by rw [w2, h1])
      rw [w3, show c.K + (c.L0 - c.K) = c.L0 by omega] at hst
      have := runLevels_sound c.K c.steps c.L1 c.rests c.L0 al0 al h2 hst h
      rwa [h3] at this
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- The checker for a shave certificate for `(h, K)` (Definition 3.1, conditions (1)-(4)). -/
def checkShave (c : ShCert) : Bool :=
  match shaveRun c with
  | some al => (al.all fun e => e.2 == 0 || e.1.1 + e.1.2 == c.h) && decide (c.K < c.h) && decide (c.Lmax ≤ c.h)
  | none => false

/-- Lemma 3.2(b) with Theorem 3.3 for a checked certificate. -/
theorem checkShave_sound {c : ShCert} (hc : checkShave c = true) (hs : Solvable (c.h - c.K - 1) []) :
    Solvable c.h [] := by
  unfold checkShave at hc
  split at hc
  · rename_i al hal
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    have hst := shaveRun_sound hal
    have hK : c.K ≤ c.Lmax := by
      unfold shaveRun at hal
      split at hal
      · split at hal
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          omega
        · exact absurd hal (by simp)
      · exact absurd hal (by simp)
    have hst2 := St.lift hK hst (c.h - c.Lmax)
    rw [show c.Lmax + (c.h - c.Lmax) = c.h by omega] at hst2
    refine St.shave hst2 h2 ?_ hs
    intro t ht
    have ht' : cnt al t ≠ 0 := by
      rw [← toPop_apply]
      intro h0
      apply ht
      simp [h0]
    obtain ⟨e, he, rfl, he2⟩ := cnt_ne_zero al t ht'
    have := List.all_eq_true.mp h1 e he
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    rcases this with h0 | h0
    · exact absurd h0 he2
    · exact h0
  · exact absurd hc (by simp)

/-! ### States (Definition 4.1) and Lemma 4.2 -/

/-- A vector `(n_0, n_1, n_2, n_3)` of object counts by kind. -/
structure V4 where
  n0 : ℕ
  n1 : ℕ
  n2 : ℕ
  n3 : ℕ
  deriving DecidableEq, Repr

def V4.get (n : V4) : ℕ → ℕ
  | 0 => n.n0
  | 1 => n.n1
  | 2 => n.n2
  | 3 => n.n3
  | _ => 0

/-- `n_j` objects of type `(v - j, j)` for `j = 0..3`, as a list. -/
def stateAL (v : ℕ) (n : V4) : AL := [((v, 0), n.n0), ((v - 1, 1), n.n1), ((v - 2, 2), n.n2), ((v - 3, 3), n.n3)]

/-- The population of a state of weight `v`. -/
noncomputable def statePop (v : ℕ) (n : V4) : Pop := toPop (stateAL v n)

/-- Definition 4.1: `(v, l, n)` is a state (`K = 3`): in `T_l` the vertices of height `≤ 3` can be turned into
exactly `n_j` stacks of size `v - j` at height `j` (`j = 0..3`), without using the other vertices. -/
def IsState (v l : ℕ) (n : V4) : Prop := 4 ≤ v ∧ 3 ≤ l ∧ St 3 l (statePop v n)

/-- Lemma 4.2: a state shaves four layers. -/
theorem IsState.shave {h l : ℕ} {n : V4} (hs : IsState h l n) (hl : l ≤ h) (hr : Solvable (h - 4) []) :
    Solvable h [] := by
  obtain ⟨h4, h3, hst⟩ := hs
  have hst2 := St.lift h3 hst (h - l)
  rw [show l + (h - l) = h by omega] at hst2
  refine St.shave hst2 (by omega) ?_ hr
  intro t ht
  have ht' : cnt (stateAL h n) t ≠ 0 := by
    rw [← toPop_apply]
    intro h0
    apply ht
    simp [statePop, h0]
  obtain ⟨e, he, rfl, _⟩ := cnt_ne_zero _ t ht'
  simp only [stateAL, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp <;> omega

/-- Fact (i): counting cups. -/
theorem IsState.mass {v l : ℕ} {n : V4} (hs : IsState v l n) :
    n.n0 * v + n.n1 * (v - 1) + n.n2 * (v - 2) + n.n3 * (v - 3) = 15 * 2 ^ (l - 3) := by
  obtain ⟨h4, h3, hst⟩ := hs
  have := hst.mass
  have e : (statePop v n).sum (fun t n => n * t.1)
      = n.n0 * v + n.n1 * (v - 1) + n.n2 * (v - 2) + n.n3 * (v - 3) := by
    simp only [statePop, toPop, stateAL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      pop_sum_add]
    simp [Finsupp.sum_single_index]
    ring
  rw [e] at this
  have e2 : l + 1 = (l - 3) + 4 := by omega
  rw [e2, pow_add] at this
  omega

/-- The checker for a state given by a shave certificate with `K = 3` (Fact (iv)). -/
def checkState (c : ShCert) (n : V4) : Bool :=
  c.K == 3 && decide (4 ≤ c.h) &&
    match shaveRun c with
    | some al => eqPop al (stateAL c.h n)
    | none => false

theorem checkState_sound {c : ShCert} {n : V4} (hc : checkState c n = true) : IsState c.h c.Lmax n := by
  unfold checkState at hc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨hK, h4⟩, hm⟩ := hc
  split at hm
  · rename_i al hal
    have hst := shaveRun_sound hal
    have hL : c.K ≤ c.Lmax := by
      unfold shaveRun at hal
      split at hal
      · split at hal
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          omega
        · exact absurd hal (by simp)
      · exact absurd hal (by simp)
    rw [hK] at hst hL
    exact ⟨h4, hL, by rw [statePop, ← eqPop_sound hm]; exact hst⟩
  · exact absurd hm (by simp)

end Cup
