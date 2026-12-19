import Closed

/- Independent interface check. Use colours only on [1,n], an explicit RHS
   y in the interval, and count ALL different values, including that RHS. -/
namespace Referee
open Schur

abbrev Interval (n : ℕ) := {x : ℕ // 1 ≤ x ∧ x ≤ n}

def Paper (atLeast : Bool) (k t n : ℕ) : Prop :=
  ∀ c : Interval n → Bool, ∃ (xs : List ℕ) (y : Interval n),
    xs.length = k ∧ xs.sum = y.val ∧
    (if atLeast then t ≤ (y.val :: xs).toFinset.card
                else (y.val :: xs).toFinset.card = t) ∧
    ∀ x ∈ xs, ∃ hx : 1 ≤ x ∧ x ≤ n, c ⟨x,hx⟩ = c y

def Minimum (b : Bool) (k t n : ℕ) : Prop :=
  0 < n ∧ Paper b k t n ∧ ∀ u, 0 < u → u < n → ¬ Paper b k t u

variable {k l n : ℕ} {b : Bool} {xs : List ℕ}

theorem length_le (h : ∀ x ∈ xs, 0 < x) : xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := ih (fun u hu => h u (by simp [hu]))
    have := h x (by simp)
    rw [List.sum_cons,List.length_cons]
    omega

theorem smaller (hk : 2 ≤ xs.length) (h : ∀ x ∈ xs, 0 < x) (a : ℕ) (ha : a ∈ xs) :
    a < xs.sum := by
  have := length_le (xs:=xs.erase a) (fun u hu => h u (List.mem_of_mem_erase hu))
  have := List.sum_erase ha
  have := List.length_erase_of_mem ha
  omega

theorem count (hk : 2 ≤ xs.length) (h : ∀ x ∈ xs, 0 < x) :
    (xs.sum :: xs).toFinset.card = xs.toFinset.card + 1 := by
  have miss : xs.sum ∉ xs.toFinset := by
    intro ha
    exact (Nat.lt_irrefl _) (smaller hk h _ (List.mem_toFinset.mp ha))
  rw [List.toFinset_cons,Finset.card_insert_of_notMem miss]

theorem equivalent (hk : 2 ≤ k) : Paper b k (l+1) n ↔ Forces b k l n := by
  constructor
  · intro hp c
    obtain ⟨xs,y,len,eq,card,colors⟩ := hp (fun i => c i.val)
    have pos : ∀ x ∈ xs, 0 < x := by
      intro x hx
      exact (colors x hx).choose.1
    have size := count (by omega : 2 ≤ xs.length) pos
    rw [← eq,size] at card
    refine ⟨xs,len,?_,eq ▸ y.property.2,?_⟩
    · cases b <;> simpa using card
    · intro x hx
      obtain ⟨hx',he⟩ := colors x hx
      rw [eq]
      exact ⟨hx'.1,he⟩
  · intro hf c
    let f : ℕ → Bool := fun i => if h : 1 ≤ i ∧ i ≤ n then c ⟨i,h⟩ else false
    obtain ⟨xs,len,card,bound,colors⟩ := hf f
    have pos : ∀ x ∈ xs, 0 < x := fun x hx => (colors x hx).1
    have len' : 2 ≤ xs.length := by omega
    have := length_le pos
    have hy : 1 ≤ xs.sum ∧ xs.sum ≤ n := by omega
    refine ⟨xs,⟨xs.sum,hy⟩,len,rfl,?_,?_⟩
    · change if b then l+1 ≤ (xs.sum :: xs).toFinset.card
             else (xs.sum :: xs).toFinset.card = l+1
      rw [count len' pos]
      cases b <;> simpa using card
    · intro x hx
      have hx' : 1 ≤ x ∧ x ≤ n := ⟨pos x hx,(smaller len' pos x hx).le.trans bound⟩
      refine ⟨hx',?_⟩
      simpa only [f,dif_pos hx',dif_pos hy] using (colors x hx).2

theorem minimum_iff (hk : 2 ≤ k) : Minimum b k (l+1) n ↔ At b k l n := by
  have zero : ¬ Forces b k l 0 := by
    intro h
    obtain ⟨xs,hlen,_,hs,hc⟩ := h (fun _ => false)
    have := length_le (xs:=xs) (fun x hx => (hc x hx).1)
    omega
  constructor
  · rintro ⟨_,p,q⟩
    refine ⟨(equivalent hk).mp p,fun u hu h => ?_⟩
    by_cases he : u=0
    · subst u; exact zero h
    exact q u (by omega) hu ((equivalent hk).mpr h)
  · rintro ⟨p,q⟩
    refine ⟨?_,(equivalent hk).mpr p,fun u _ hu h => q u hu ((equivalent hk).mp h)⟩
    by_contra! he
    have : n = 0 := by omega
    subst n
    exact zero p

def target (k l : ℕ) := k^2 + ((l+1)*(l-2)/2+2)*k + l*(l-2)

theorem first (hl : 3 ≤ l) (relax : Bool) :
    IsLeast {u : ℕ | l ≤ u ∧ ∀ k ≥ u, Minimum relax k (l+1) (target k l)} (closed l) := by
  convert gaiser hl relax using 1
  ext u
  simp only [Set.mem_ofPred_eq]
  constructor
  · exact fun h => ⟨h.1,fun k hk => (minimum_iff (by omega)).mp (h.2 k hk)⟩
  · exact fun h => ⟨h.1,fun k hk => (minimum_iff (by omega)).mpr (h.2 k hk)⟩

theorem printed (hl : 3 ≤ l) : ¬ ∃ u, ∀ k ≥ u, Minimum true k l (target k l) := by
  rintro ⟨u,h⟩
  apply literal hl
  refine ⟨max u l,fun k hk => ?_⟩
  rw [formula hl (by omega)]
  apply (minimum_iff (by omega)).mp
  rw [Nat.sub_add_cancel (by omega : 1 ≤ l)]
  exact h k (by omega)

#check @first
#check @printed
#print axioms first
#print axioms printed
end Referee
