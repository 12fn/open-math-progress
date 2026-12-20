import Replay
namespace Cup

/-- Transport a play by an isometry of its initially occupied vertices. -/
theorem Reach.copy {h H a b} (r : Reach h a b) (f : V → V) (d : Config)
    (hlen : ∀ p, a p ≠ 0 → (f p).length ≤ H)
    (hinj : ∀ p q, a p ≠ 0 → a q ≠ 0 → f p = f q → p = q)
    (hiso : ∀ p q, a p ≠ 0 → a q ≠ 0 → dist (f p) (f q) = dist p q)
    (ha : ∀ p, a p ≠ 0 → d (f p) = a p) :
    ∃ e, Reach H d e ∧ (∀ p, a p ≠ 0 → e (f p) = b p) ∧
      (∀ q, (∀ p, a p ≠ 0 → f p ≠ q) → e q = d q) := by
  induction r with
  | refl => exact ⟨_, Reach.refl' _, ha, fun _ _ => rfl⟩
  | @tail c b rc st ih =>
    obtain ⟨e,re,he,ho⟩ := ih
    cases st with
    | mk u v _ _ hu hv hd =>
      have u0 := mt (Reach.zero_stays rc u) hu
      have v0 := mt (Reach.zero_stays rc v) hv
      refine ⟨_, re.trans' (Reach.single _ (f u) (f v) (hlen u u0) (hlen v v0)
        (by rwa [he u u0]) (by rwa [he v v0]) (by rwa [he u u0, hiso u v u0 v0])), ?_, ?_⟩
      · intro p hp
        have ue : f p = f u ↔ p = u := ⟨hinj _ _ hp u0, congrArg _⟩
        have ve : f p = f v ↔ p = v := ⟨hinj _ _ hp v0, congrArg _⟩
        simp only [move, ue, ve, he p hp, he u u0, he v v0]
      · intro q hq
        simp [move, (hq u u0).symm, (hq v v0).symm, ho q hq]

/-- Flip coordinates by the bits of the requested target. -/
def flipPath : V → V → V
  | [], p => p
  | _::_, [] => []
  | a::s, b::p => (a ^^ b) :: flipPath s p

@[simp] theorem flip_len (s p : V) : (flipPath s p).length = p.length := by
  induction s generalizing p with
  | nil => rfl
  | cons a s ih => cases p <;> simp [flipPath,ih]

@[simp] theorem flip_twice (s p : V) : flipPath s (flipPath s p) = p := by
  induction s generalizing p with
  | nil => rfl
  | cons a s ih => cases p <;> simp [flipPath,ih]

@[simp] theorem flip_self (s : V) : flipPath s s = line s.length := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [flipPath,ih]

theorem flip_dist (s p q : V) : dist (flipPath s p) (flipPath s q) = dist p q := by
  induction s generalizing p q with
  | nil => rfl
  | cons a s ih =>
    match p,q with
    | [], _ | _, [] => simp [flipPath]
    | b::p, c::q =>
      cases a <;> cases b <;> cases c <;> simp [flipPath,ih]

theorem A.any {h t} (ha : A h t) (s : V) (hs : s.length = t) : Solvable h s := by
  subst t
  have hlen : s.length ≤ h := by simpa using ha.1
  have hn : ∀ p, init h p ≠ 0 → p.length ≤ h := by simp [init]
  obtain ⟨e,r,he,_⟩ := ha.2.copy (flipPath s) (init h)
    (H := h) (fun p hp => by simpa using hn p hp)
    (fun _ _ _ _ eq => by simpa using congrArg (flipPath s) eq)
    (fun p q _ _ => flip_dist s p q) (by simp [init])
  have eq : e = solved h s := by
    funext q
    by_cases hq : q.length ≤ h
    · have a := he (flipPath s q) (by simp [init,hq])
      rw [flip_twice] at a
      have b : flipPath s q = line s.length ↔ q = s := by
        rw [← flip_self]
        exact (Function.LeftInverse.injective (flip_twice s)).eq_iff
      simpa [solved,b] using a
    · have b : q ≠ s := by rintro rfl; contradiction
      simp [solved,b,r.zero_stays q (by simp [init,hq])]
  exact ⟨hlen,eq ▸ r⟩

/-- Fold the stem over the root into the left spine. Its tree goes to the right. -/
def bend : ℕ → V → V
  | 0, p => true :: p
  | l+1, [] => line l
  | l+1, _ :: p => bend l p

theorem bend_range (l : ℕ) (p : V) : (∃ i < l, bend l p = line i) ∨
    ∃ q, bend l p = true :: q ∧ p.length = l + q.length := by
  induction l generalizing p with
  | zero => exact .inr ⟨p, rfl, by simp⟩
  | succ l ih =>
    cases p with
    | nil => exact .inl ⟨l, by omega, rfl⟩
    | cons a p =>
      rcases ih p with ⟨i,hi,e⟩ | ⟨q,hq,e⟩
      · exact .inl ⟨i, by omega, e⟩
      · exact .inr ⟨q, hq, by simp; omega⟩

theorem bend_target (l t : ℕ) (ht : l ≤ t+1) (p : V) :
    dist (bend l p) (line t) = t+1-l+p.length := by
  induction l generalizing p with
  | zero =>
    cases t <;> simp [bend] <;> omega
  | succ l ih =>
    cases p with
    | nil =>
      simp only [bend,List.length_nil]
      clear ih
      induction l generalizing t with
      | zero => simp
      | succ l ih =>
        cases t with
        | zero => omega
        | succ t => simp; rw [ih t (by omega)]; omega
    | cons a p =>
      simp only [bend,List.length_cons,ih (by omega)]
      omega

theorem bend_iso (m l : ℕ) (p q : V) (hp : stem l (init m) p ≠ 0) (hq : stem l (init m) q ≠ 0) :
    dist (bend l p) (bend l q) = dist p q := by
  induction l generalizing p q with
  | zero => simp [bend]
  | succ l ih =>
    match p,q with
    | [], [] => simp [dist_self]
    | [], _::q => rw [dist_comm]; simp [bend,bend_target l l (by omega)]; omega
    | _::p, [] => simp [bend,bend_target l l (by omega)]; omega
    | false::p, false::q => simpa [bend] using ih p q hp hq
    | true::_, _::_ => exact (hp rfl).elim
    | false::_, true::_ => exact (hq rfl).elim

theorem dist_zero_eq (p q : V) (h : dist p q = 0) : p = q := by
  induction p generalizing q with
  | nil => simpa using h
  | cons a p ih =>
    cases q with
    | nil => simp at h
    | cons b q =>
      by_cases e : a = b
      · subst b; exact congrArg _ (ih q (by simpa using h))
      · simp [dist,e] at h

end Cup
