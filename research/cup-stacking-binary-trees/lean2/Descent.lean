import Transport
namespace Cup

/-- Solve once all surviving non-target stacks have exactly the required sizes. -/
theorem solve_ready {h a} {s : V} (hs : s.length ≤ h) (r : Reach h (init h) a)
    (ha : a s ≠ 0) (hw : ∀ p, p ≠ s → a p ≠ 0 → dist p s = a p) : Solvable h s := by
  have aux (vs : List V) : ∃ b, Reach h a b ∧ b s ≠ 0 ∧ (∀ p, p ≠ s → b p ≠ 0 → b p = a p) ∧
      ∀ p ∈ vs, p ≠ s → b p = 0 := by
    induction vs with
    | nil => exact ⟨a,Reach.refl' _,ha,fun _ _ _ => rfl,by simp⟩
    | cons p vs ih =>
      obtain ⟨b,rb,hb,he,hz⟩ := ih
      by_cases hp : p ≠ s ∧ b p ≠ 0
      · have e := he p hp.1 hp.2
        have hlen : p.length ≤ h := by
          by_contra hh
          exact hp.2 ((r.trans' rb).zero_stays p (by simp [init,hh]))
        refine ⟨_,rb.trans' (Reach.single _ p s hlen hs hp.2 hb
          (e.symm ▸ hw p hp.1 (by rw [← e]; exact hp.2))), ?_, ?_, ?_⟩
        · simp [move,hp.1.symm,hb]
        · intro q hq h
          by_cases eq : q = p
          · simp [eq,move] at h
          · simp [move,hq,eq] at h ⊢; exact he q hq h
        · intro q hq ne
          rcases List.mem_cons.mp hq with eq | hm
          · simp [eq,move]
          · simp [move,ne,hz q hm ne]
      · refine ⟨b,rb,hb,he,?_⟩
        intro q hq ne
        rcases List.mem_cons.mp hq with rfl | hm
        · by_contra hh; exact hp ⟨ne,hh⟩
        · exact hz q hm ne
  obtain ⟨b,rb,_,_,hz⟩ := aux (allV h)
  have rr := r.trans' rb
  have zero (p : V) (ne : p ≠ s) : b p = 0 := by
    by_cases hp : p.length ≤ h
    · exact hz p (mem_allV h p hp) ne
    · exact rr.zero_stays p (by simp [init,hp])
  have eq : upd b s 0 = 0 := by
    funext p
    by_cases e : p = s
    · simp [upd,e]
    · simp [upd,e,zero p e]
  have mass := total_upd h b s 0 hs
  rw [eq,total_zero h 0 (fun _ => rfl),rr.total,total_init] at mass
  have be : b = solved h s := by
    funext p
    by_cases e : p = s
    · subst p; simp [solved]; omega
    · simp [solved,e,zero p e]
  exact ⟨hs,be ▸ rr⟩

/-- Partial descent leaves k unit cups on the spine for the next export. -/
def Pending (h t k : ℕ) : Prop :=
  k ≤ t ∧ t ≤ h ∧ ∃ a, Reach h (init h) a ∧ a (line t) ≠ 0 ∧
    (∀ i < k, a (line i) = 1) ∧
    ∀ p, p ≠ line t → (∀ i < k, p ≠ line i) → a p ≠ 0 → dist p (line t) = a p

theorem A.start {h t} (ha : A h t) : Pending h t 0 := by
  refine ⟨Nat.zero_le _, by simpa using ha.1, _, ha.2, ?_, by simp, ?_⟩
  · have hp : 1 < 2^(h+1) := by exact one_lt_pow₀ (by decide) (by omega)
    simp [solved]; omega
  · intro p hp _ hn
    simp [solved,hp] at hn

theorem Pending.step {m t k} (h : Pending m t k) (y : Z m 0 (t+2)) :
    Pending (m+1) (t+1) (k+1) := by
  obtain ⟨hk,ht,a,ra,ha,hu,hw⟩ := h
  obtain ⟨_,b,rb,wb⟩ := y
  refine ⟨by omega,by omega,glue 1 a b,?_,ha,?_,?_⟩
  · rw [init_succ]; exact ra.glue rb 1
  · intro i hi
    cases i with
    | zero => rfl
    | succ i => exact hu i (by omega)
  · intro p hp hf hn
    match p with
    | [] => exact (hf 0 (by omega) rfl).elim
    | false :: p =>
      rw [line_succ,dist_cons_same]
      exact hw p (fun e => hp (congrArg _ e)) (fun i hi e => hf (i+1) (by omega) (congrArg _ e)) hn
    | true :: p =>
      have e := wb p hn
      change b p = _ at e
      simp [glue,e]; omega

theorem stem_pre_tree (m l : ℕ) (q : V) (hq : q.length ≤ m) :
    ∃ p, stem l (init m) p ≠ 0 ∧ bend l p = true :: q := by
  induction l with
  | zero => exact ⟨q,by simp [stem,init,hq],rfl⟩
  | succ l ih =>
    obtain ⟨p,hp,e⟩ := ih
    exact ⟨false::p,hp,e⟩

theorem stem_pre_line (m l i : ℕ) (hi : i < l) :
    ∃ p, stem l (init m) p ≠ 0 ∧ bend l p = line i := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases e : i = l
    · exact ⟨[],one_ne_zero,by rw [e]; rfl⟩
    obtain ⟨p,hp,ep⟩ := ih (by omega)
    exact ⟨false::p,hp,ep⟩

theorem Pending.finish {m t k} (h : Pending m t k) (z : Z m (k+1) (t+2)) :
    A (m+1) (t+1) := by
  obtain ⟨hk,ht,a,ra,ha,hu,hw⟩ := h
  obtain ⟨_,b,rb,wb⟩ := z
  let d := glue 1 a (init m)
  let f := bend (k+1)
  have rd : Reach (m+1) (init (m+1)) d := by rw [init_succ]; exact ra.glue_left _ _
  have len (p) (hp : stem (k+1) (init m) p ≠ 0) : (f p).length ≤ m+1 := by
    rcases bend_range (k+1) p with ⟨i,hi,e⟩ | ⟨q,e,eq⟩
    · simp [f,e]; omega
    · have bound : ∀ l p, stem l (init m) p ≠ 0 → p.length ≤ l+m := by
        intro l
        induction l with
        | zero => simp [stem,init]
        | succ l ih =>
          intro x hx
          match x with
          | [] => simp
          | true::_ => exact (hx rfl).elim
          | false::x => have := ih x hx; simp; omega
      have := bound _ _ hp
      simp [f,e]; omega
  have iso := bend_iso m (k+1)
  have fg (p) (hp : stem (k+1) (init m) p ≠ 0) : d (f p) = stem (k+1) (init m) p := by
    have one : ∀ l p, stem l (init m) p ≠ 0 → stem l (init m) p = 1 := by
      intro l
      induction l with
      | zero => simp [stem,init]
      | succ l ih =>
        intro x hx
        match x with
        | [] => rfl
        | true::_ => exact (hx rfl).elim
        | false::x => exact ih x hx
    rw [one _ _ hp]
    have hl := len p hp
    rcases bend_range (k+1) p with ⟨i,hi,e⟩ | ⟨q,e,_⟩
    · change f p = _ at e
      rw [e]
      cases i with
      | zero => rfl
      | succ i => exact hu i (by omega)
    · change f p = _ at e
      rw [e] at hl ⊢
      simp at hl
      simp [d,glue,init,hl]
  obtain ⟨e,re,he,ho⟩ := rb.copy f d len
    (fun p q hp hq eq => dist_zero_eq _ _ (by rw [← iso p q hp hq,show bend _ p = bend _ q from eq,dist_self])) iso fg
  have ne (p) (_hp : stem (k+1) (init m) p ≠ 0) : f p ≠ line (t+1) := by
    intro eq
    have r := bend_target (k+1) (t+1) (by omega) p
    change dist (f p) _ = _ at r
    rw [eq,dist_self] at r; omega
  apply solve_ready (by simp; omega) (rd.trans' re)
  · rw [ho _ ne]; exact ha
  intro q hq hn
  by_cases inF : ∃ p, stem (k+1) (init m) p ≠ 0 ∧ f p = q
  · obtain ⟨p,hp,rfl⟩ := inF
    rw [he p hp] at hn ⊢
    exact (bend_target (k+1) (t+1) (by omega) p).trans (wb p hn).symm
  push Not at inF
  rw [ho q inF] at hn ⊢
  have off (i) (hi : i < k+1) : q ≠ line i := by
    obtain ⟨p,hp,ep⟩ := stem_pre_line m _ i hi
    exact fun eq => inF p hp (ep.trans eq.symm)
  match q with
  | [] => exact (off 0 (by omega) rfl).elim
  | false::p =>
    rw [line_succ,dist_cons_same]
    exact hw p (fun ep => hq (congrArg _ ep)) (fun i hi ep => off (i+1) (by omega) (congrArg _ ep)) hn
  | true::p =>
    simp [d,glue,init] at hn
    obtain ⟨q,hp,ep⟩ := stem_pre_tree m (k+1) p hn
    exact (inF q hp ep).elim

theorem A.next {m t} (h : A m t) (z : Z m 1 (t+2)) : A (m+1) (t+1) :=
  h.start.finish z

end Cup
