import Replay

namespace Cup

/-- The entire stem is empty before the final jumps. -/
def ZP (m l c : ℕ) : Prop :=
  l < c ∧ ∃ a, Reach (m+l) (stem l (init m)) (below l a) ∧ Ready c a

theorem ZP.weaken {m l c} (h : ZP m l c) : Z m l c := by
  obtain ⟨hc,a,r,w⟩ := h
  exact ⟨hc,_,r,below_ready (by rwa [Nat.sub_add_cancel hc.le])⟩

theorem below_add (l : ℕ) (a b : Config) : below l (a+b) = below l a + below l b := by
  induction l with
  | zero => rfl
  | succ l ih =>
    funext p
    match p with
    | [] | false :: _ | true :: _ => simp [below, glue, ih]

theorem below_last (l : ℕ) (a : Config) : below l (glue 0 a 0) = below (l+1) a := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [below] at *; rw [ih]

theorem below_get (l : ℕ) (a : Config) (p : V) : below l a (line l ++ p) = a p := by
  induction l <;> simp [below,glue, *]
theorem stem_get (l : ℕ) (a : Config) (p : V) : stem l a (line l ++ p) = a p := by
  induction l <;> simp [stem,glue, *]

theorem Reach.below {m a b} (h : Reach m a b) (l : ℕ) :
    Reach (m+l) (Cup.below l a) (Cup.below l b) := by
  induction l with
  | zero => exact h
  | succ l ih => exact ih.glue_left 0 0

theorem joinHalves {m l a b}
    (ra : Reach (m+(l+1)) (stem (l+1) (init m)) (below (l+1) a))
    (rb : Reach m (init m) b) :
    Reach (m+1+l) (stem l (init (m+1))) (below l (glue 0 a b)) := by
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
  have e : glue 0 a b = glue 0 a 0 + z := by
    funext p
    match p with
    | [] | false :: _ | true :: _ => simp [glue,z]
  rw [e,below_add,below_last]
  exact r.trans' (ra.frame hd)

theorem ZP.split {m l c} (hc : l<c) (ha : ZP m (l+1) (c+1)) (hb : ZP m 0 (c+1)) :
    ZP (m+1) l c := by
  obtain ⟨_,a,ra,wa⟩ := ha
  obtain ⟨_,b,rb,wb⟩ := hb
  refine ⟨hc,_,joinHalves ra rb,?_⟩
  intro p hp
  match p with
  | [] => exact (hp rfl).elim
  | false::p => simpa [glue,below,add_assoc,add_comm,add_left_comm] using wa p hp
  | true::p => simpa [glue,below,add_assoc,add_comm,add_left_comm] using wb p hp

theorem ZP.shave {m l c K L} (hz : ZP (m-K-1) l c) (hk : K < m)
    (hl : L ≤ m) (h : Band (m+c) K L) : ZP m l c := by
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
  have wb : Ready c bot := by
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
  refine ⟨hc,a+bot,?_,wa.add wb ?_⟩
  · rw [below_add]
    exact r.trans' ((ra.frame hd').mono (by omega))
  · intro p hp
    apply hd
    intro e0
    apply hp
    simpa only [below_get] using ra.zero_stays (line l++p) (by rw [stem_get,e0])

/-- Characterization of all endpoints available in a stemmed tree. -/
lemma stem_desc (m l : ℕ) (p : V) (hp : stem l (init m) p ≠ 0) :
    (∃ i < l, p = line i) ∨ ∃ q : V, q.length ≤ m ∧ p = line l ++ q := by
  induction l generalizing p with
  | zero => exact .inr ⟨p,by simpa [stem,init] using hp,rfl⟩
  | succ l ih =>
    match p with
    | [] => exact .inl ⟨0,by omega,rfl⟩
    | true::_ => exact (hp rfl).elim
    | false::p =>
      rcases ih p hp with ⟨i,hi,rfl⟩|⟨q,hq,rfl⟩
      · exact .inl ⟨i+1,by omega,rfl⟩
      · exact .inr ⟨q,hq,rfl⟩

lemma stem_line (l i : ℕ) (h : i < l) (a : Config) : stem l a (line i) = 1 := by
  induction l generalizing i with
  | zero => omega
  | succ l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by omega)

lemma below_out (l : ℕ) (a : Config) (p : V) (h : ¬∃ q, p = line l ++ q) :
    below l a p = 0 := by
  induction l generalizing p with
  | zero => exact (h ⟨p,rfl⟩).elim
  | succ l ih =>
    match p with
    | [] | true::_ => rfl
    | false::p => exact ih p (fun ⟨q,e⟩ => h ⟨q,congrArg _ e⟩)

lemma asPlus {m l c : ℕ} {b : Config} (hc : l < c) (r : Reach (m+l) (stem l (init m)) b)
    (ht : ∀ i < l, b (line i) = 0)
    (hw : ∀ p : V, p.length ≤ m → b (line l++p) ≠ 0 → b (line l++p) = c+p.length) :
    ZP m l c := by
  let a : Config := fun p => b (line l++p)
  have hb : b = below l a := by
    funext p
    by_cases h : ∃ q, p = line l ++ q
    · obtain ⟨q,rfl⟩ := h; rw [below_get]
    have e := below_out l a p h
    rw [e]
    by_cases hp : stem l (init m) p = 0
    · exact r.zero_stays p hp
    rcases stem_desc m l p hp with ⟨i,hi,rfl⟩|⟨q,_,hq⟩
    · exact ht i hi
    · exact (h ⟨q,hq⟩).elim
  refine ⟨hc,a,by rwa [← hb],?_⟩
  intro p hp
  apply hw p _ hp
  by_contra hn
  exact hp (r.zero_stays _ (by rw [stem_get]; simp [init,hn]))

end Cup
