import Init
namespace Stakes.Comparison

/- Resolve the remaining games other than the current one.
A game contributes a swing of 1 (one of i,j involved) or 2 (both).
A list excludes zero swings. At its minimum the difference is
sᵢ - (sⱼ + rⱼ), and a subset of these swings may be added. -/
inductive Total : List Nat → Nat → Prop where
  | nil : Total [] 0
  | skip {l x} (a : Nat) : Total l x → Total (a::l) x
  | use {l x} (a : Nat) : Total l x → Total (a::l) (x+a)

theorem Total.bound {l x} (h : Total l x) : x ≤ l.sum := by
  induction h <;> simp [List.sum_cons] <;> omega

theorem reach {l : List Nat} (h : ∀ a ∈ l, a ≤ 2)
    (t : Nat) (ht : t ≤ l.sum + 1) :
    ∃ x, Total l x ∧ x ≤ t ∧ t ≤ x + 1 := by
  induction l generalizing t with
  | nil =>
    simp only [List.sum_nil] at ht
    exact ⟨0,.nil,by omega,by omega⟩
  | cons a l ih =>
    have u := h a (by simp)
    have r : ∀ b ∈ l, b ≤ 2 := fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [List.sum_cons] at ht
    by_cases small : t ≤ l.sum+1
    · obtain ⟨x,p,q,s⟩ := ih r t small
      exact ⟨x,.skip a p,q,s⟩
    obtain ⟨x,p,q,s⟩ := ih r (t-a) (by omega)
    exact ⟨x+a,.use a p,by omega,by omega⟩

theorem comparison {si sj ri rj h : Nat} {l : List Nat}
    (cur : 0 < h) (steps : ∀ a ∈ l, a ≤ 2)
    (account : h + l.sum = ri+rj) :
    (si ≤ sj+rj ∧ sj ≤ si+ri) ↔
    ∃ x, Total l x ∧ si+x ≤ sj+rj ∧ sj+rj ≤ si+x+h := by
  constructor
  · rintro ⟨a,b⟩
    by_cases q : sj+rj ≤ si+l.sum+1
    · obtain ⟨x,hx,r,s⟩ := reach steps (sj+rj-si) (by omega)
      exact ⟨x,hx,by omega,by omega⟩
    obtain ⟨x,hx,r,s⟩ := reach steps (l.sum+1) (by omega)
    have := hx.bound
    exact ⟨x,hx,by omega,by omega⟩
  · rintro ⟨x,hx,r,s⟩
    have := hx.bound
    omega

-- Finite coupling with arbitrary positive weights. Only properties of the
-- order and addition used below are parameters. In the application A is ℝ.
structure Mass (A : Type) where
  zero : A
  add : A → A → A
  weak : A → A → Prop
  strict : A → A → Prop
  refl : ∀ x, weak x x
  weaken : ∀ x y, strict x y → weak x y
  addWeak : ∀ a b c d, weak a b → weak c d → weak (add a c) (add b d)
  addLeft : ∀ a b c d, strict a b → weak c d → strict (add a c) (add b d)
  addRight : ∀ a b c d, weak a b → strict c d → strict (add a c) (add b d)

structure Pair (A : Type) where
  loss : Nat
  win : Nat
  weight : A

variable {A : Type} (m : Mass A)

def term (cut rank : Nat) (p : A) := if rank ≤ cut then p else m.zero

def cdf (cut : Nat) (f : Pair A → Nat) : List (Pair A) → A
  | [] => m.zero
  | a::l => m.add (term m cut (f a) a.weight) (cdf cut f l)

def Coupled (l : List (Pair A)) :=
  ∀ a ∈ l, a.loss ≤ a.win ∧ m.strict m.zero a.weight

theorem weakAt {l : List (Pair A)} (h : Coupled m l) (c : Nat) :
    m.weak (cdf m c Pair.win l) (cdf m c Pair.loss l) := by
  induction l with
  | nil => exact m.refl _
  | cons a l ih =>
    obtain ⟨u,v⟩ := h a (by simp)
    apply m.addWeak
    · unfold term
      split <;> split
      · exact m.refl _
      · omega
      · exact m.weaken _ _ v
      · exact m.refl _
    · exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem strictAt {l : List (Pair A)} (h : Coupled m l) (a : Pair A)
    (ha : a ∈ l) (u : a.loss < a.win) :
    m.strict (cdf m a.loss Pair.win l) (cdf m a.loss Pair.loss l) := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    have v := h b (by simp)
    have r : Coupled m l := fun d hd => h d (List.mem_cons_of_mem _ hd)
    rcases List.mem_cons.mp ha with e | rest
    · subst b
      apply m.addLeft
      · simp only [term,if_neg (show ¬ a.win ≤ a.loss by omega),if_pos (Nat.le_refl _)]
        exact v.2
      exact weakAt m r _
    · apply m.addRight
      · unfold term
        have := v.1
        split <;> split
        · exact m.refl _
        · omega
        · exact m.weaken _ _ v.2
        · exact m.refl _
      exact ih r rest

theorem dominance {l : List (Pair A)} (h : Coupled m l)
    (gain : ∃ a ∈ l, a.loss < a.win) :
    (∀ c, m.weak (cdf m c Pair.win l) (cdf m c Pair.loss l)) ∧
      ∃ c, m.strict (cdf m c Pair.win l) (cdf m c Pair.loss l) := by
  obtain ⟨a,r,s⟩ := gain
  exact ⟨weakAt m h, a.loss, strictAt m h a r s⟩

#print axioms comparison
#print axioms dominance
end Stakes.Comparison
