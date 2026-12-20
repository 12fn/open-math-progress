import Cup.Cert

/-! Off-path subtrees and their tails. We postpone *all* sink jumps. -/
namespace Cup

/-- An occupied path of length l above the root of c. -/
def stem : ℕ → Config → Config
  | 0, a => a
  | l+1, a => glue 1 (stem l a) 0

def Ready (d : ℕ) (a : Config) : Prop :=
  ∀ p, a p ≠ 0 → a p = d + p.length

/-- Z(m,l,c). The sink is c-l steps above the top of the stem. -/
def Z (m l c : ℕ) : Prop :=
  l < c ∧ ∃ a, Reach (m+l) (stem l (init m)) a ∧ Ready (c-l) a

/-- A band of width K+1 converted to weight w at level L. -/
def Band (w K L : ℕ) : Prop :=
  K ≤ L ∧ ∃ X, St K L X ∧ ∀ t, X t ≠ 0 → t.1 + t.2 = w

theorem IsState.band {w L n} (h : IsState w L n) : Band w 3 L := by
  obtain ⟨hw, hl, hs⟩ := h
  refine ⟨hl, _, hs, ?_⟩
  intro t ht
  rw [statePop, toPop_apply] at ht
  obtain ⟨e, he, rfl, _⟩ := cnt_ne_zero _ t ht
  simp only [stateAL, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp <;> omega

def bandCheck (c : ShCert) : Bool :=
  decide (c.K ≤ c.Lmax) && match shaveRun c with
  | some al => al.all fun e => e.2 == 0 || e.1.1 + e.1.2 == c.h
  | none => false

theorem bandCheck_sound (c : ShCert) (h : bandCheck c = true) : Band c.h c.K c.Lmax := by
  simp only [bandCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hk, h⟩ := h
  split at h
  · rename_i al e
    refine ⟨hk, _, shaveRun_sound e, ?_⟩
    intro t ht
    rw [toPop_apply] at ht
    obtain ⟨b, hb, rfl, hn⟩ := cnt_ne_zero _ t ht
    simpa [hn] using List.all_eq_true.mp h b hb
  · contradiction

theorem Band.lift {w K L M} (h : Band w K L) (e : L ≤ M) : Band w K M := by
  obtain ⟨hk, X, hs, hw⟩ := h
  have r := hs.lift hk (M-L)
  rw [Nat.add_sub_of_le e] at r
  refine ⟨hk.trans e, _, r, fun t ht => hw t ?_⟩
  intro hz
  simp [hz] at ht

theorem Reach.stem {m a b} (r : Reach m a b) (l : ℕ) :
    Reach (m+l) (Cup.stem l a) (Cup.stem l b) := by
  induction l with
  | zero => exact r
  | succ l ih => exact ih.glue_left 1 0

def Apart (a b : Config) : Prop := ∀ p, a p ≠ 0 → b p = 0

theorem Reach.frame {m a b d} (r : Reach m a b) (h : Apart a d) :
    Reach m (a+d) (b+d) := by
  induction r with
  | refl => exact Reach.refl' _
  | @tail c e rc s ih =>
    cases s with
    | mk u v hu hv h1 h2 hd =>
      have du := h u (mt (Reach.zero_stays rc u) h1)
      have dv := h v (mt (Reach.zero_stays rc v) h2)
      have he : move c u v + d = move (c+d) u v := by
        funext p
        simp only [move, Pi.add_apply, du, dv, add_zero]
        by_cases eq : p = u
        · simp [eq, du]
        · by_cases ev : p = v <;> simp [eq, ev, dv]
      rw [he]
      exact ih.trans' (Reach.single _ u v hu hv (by simpa [du] using h1)
        (by simpa [dv] using h2) (by simpa [du] using hd))

theorem Ready.add {d a b} (ha : Ready d a) (hb : Ready d b) (hs : Apart a b) :
    Ready d (a+b) := by
  intro p hp
  by_cases h : a p = 0
  · simp [h] at hp ⊢
    exact hb p hp
  · simp [hs p h, ha p h]

/-- A configuration supported below the path of l left edges. -/
def below : ℕ → Config → Config
  | 0, a => a
  | l+1, a => glue 0 (below l a) 0

theorem below_ready {a d l} (h : Ready (d+l) a) : Ready d (below l a) := by
  induction l generalizing d with
  | zero => exact h
  | succ l ih =>
    intro p hp
    match p with
    | [] | true :: _ => simp [below, glue] at hp
    | false :: p =>
      have e := ih (d := d+1) (by rwa [show d+1+l = d+(l+1) by omega]) p hp
      simp only [below, glue, List.length_cons, e]
      omega

theorem stem_add (l : ℕ) (a b : Config) : stem l (a+b) = stem l a + below l b := by
  induction l with
  | zero => rfl
  | succ l ih =>
    funext p
    match p with
    | [] | false :: _ | true :: _ => simp [stem, below, glue, ih]

theorem Apart.stem {a b} (h : Apart a b) (l : ℕ) : Apart (Cup.stem l a) (below l b) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    intro p hp
    match p with
    | [] | true :: _ => rfl
    | false :: p => exact ih p hp

theorem stem_last (l : ℕ) (a : Config) : stem l (glue 1 a 0) = stem (l+1) a := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [stem] at *; rw [ih]

theorem Z.split {m l c} (hc : l < c) (ha : Z m (l+1) (c+1)) (hb : Z m 0 (c+1)) :
    Z (m+1) l c := by
  obtain ⟨_, a, ra, wa⟩ := ha
  obtain ⟨_, b, rb, wb⟩ := hb
  let z := glue 0 0 b
  have r : Reach (m+1+l) (stem l (init (m+1)))
      (stem (l+1) (init m) + below l z) := by
    rw [init_succ, ← stem_last, ← stem_add]
    have e : glue 1 (init m) 0 + z = glue 1 (init m) b := by
      funext p
      match p with
      | [] | false :: _ | true :: _ => simp [z, glue]
    rw [e]
    exact (Reach.glue_right rb 1 (init m)).stem l
  have hd : Apart (stem (l+1) (init m)) (below l z) := by
    rw [← stem_last]
    apply Apart.stem
    intro p hp
    match p with
    | [] | false :: _ => rfl
    | true :: _ => exact hp rfl |>.elim
  rw [show m+(l+1) = m+1+l by omega] at ra
  rw [Nat.succ_sub_succ_eq_sub] at wa
  refine ⟨hc, _, r.trans' (ra.frame hd), wa.add (below_ready ?_) ?_⟩
  · intro p hp
    match p with
    | [] | false :: _ => exact (hp rfl).elim
    | true :: p =>
      have e := wb p hp
      change b p = _ at e ⊢
      simp only [List.length_cons]
      omega
  · exact fun p hp => hd p (mt (ra.zero_stays p) hp)

theorem Z.shave {m l c K L} (hz : Z (m-K-1) l c) (hk : K < m)
    (hl : L ≤ m) (h : Band (m+c) K L) : Z m l c := by
  obtain ⟨hc, a, ra, wa⟩ := hz
  obtain ⟨_, X, ⟨b, rb, top, popb⟩, hw⟩ := h.lift hl
  let bot : Config := fun p => if p.length + K < m then 0 else b p
  have e : b = init (m-K-1) + bot := by
    funext p
    by_cases hp : p.length + K < m
    · simp [init, bot, hp, top p hp, show p.length ≤ m-K-1 by omega]
    · simp [init, bot, hp, show ¬ p.length ≤ m-K-1 by omega]
  have hd : Apart (init (m-K-1)) bot := by
    intro p hp
    simp [init] at hp
    simp [bot, show p.length + K < m by omega]
  have wb : Ready (c-l+l) bot := by
    intro p hp
    simp [bot] at hp
    have hlen : p.length ≤ m := by
      by_contra hn
      exact hp.2 (rb.zero_stays p (by simp [init, hn]))
    have ht := pop_of_vertex K m b p hlen (by omega) hp.2
    rw [popb] at ht
    have := hw _ ht
    simp only at this
    simp [bot, show ¬p.length + K < m by omega]
    omega
  have r := rb.stem l
  rw [e, stem_add] at r
  have hd' := hd.stem l
  exact ⟨hc, _, r.trans' ((ra.frame hd').mono (by omega)),
    wa.add (below_ready wb) (fun p hp => hd' p (mt (ra.zero_stays p) hp))⟩

end Cup
