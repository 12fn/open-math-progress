import Std
/-! A kernel-checkable certificate for the diameter of an undirected graph.
    A vertex is a natural number strictly below order. -/
namespace Fullerene

structure Graph where
  order : Nat
  out : Nat → List Nat

def Edge (g : Graph) (x y : Nat) : Prop :=
  x < g.order ∧ y < g.order ∧ (y ∈ g.out x ∨ x ∈ g.out y)

inductive Walk (g : Graph) : Nat → Nat → Nat → Prop where
  | nil {x} (hx : x < g.order) : Walk g x x 0
  | step {x y z k} (e : Edge g x y) (rest : Walk g y z k) : Walk g x z (k+1)

def From (g : Graph) (D s : Nat) : Prop :=
  ∀ x, x < g.order → ∃ k, k ≤ D ∧ Walk g s x k

def Diameter (g : Graph) (D : Nat) : Prop :=
  (∀ s, s < g.order → From g D s) ∧
  (∃ x y, x < g.order ∧ y < g.order ∧ ∀ k, Walk g x y k → D ≤ k)

def allBelow (test : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => test n && allBelow test n

theorem below {test : Nat → Bool} {n : Nat} (h : allBelow test n = true) :
    ∀ x, x < n → test x = true := by
  induction n with
  | zero => intro x hx; omega
  | succ n ih =>
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    intro x hx
    by_cases e : x = n
    · exact e.symm ▸ h1
    · exact ih h2 x (by omega)

-- Packed little-endian base 4096 digits for permutations and neighbour maps.
def get (code x : Nat) : Nat := (code >>> (12*x)) % 4096

def compact (n a b c : Nat) : Graph :=
  ⟨n,fun x => [get a x, get b x, get c x]⟩

def same (g h : Graph) :=
  g.order == h.order && allBelow (fun v => g.out v == h.out v) g.order

theorem transfer {g h : Graph} {D : Nat} (ok : same g h = true)
    (hd : Diameter h D) : Diameter g D := by
  unfold same at ok
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  have eq := ok.1
  have out : ∀ x, x < g.order → g.out x = h.out x :=
    fun x hx => beq_iff_eq.mp (below ok.2 x hx)
  have edges (x y : Nat) : Edge g x y ↔ Edge h x y := by
    unfold Edge
    rw [← eq]
    by_cases hx : x < g.order
    · by_cases hy : y < g.order
      · rw [out x hx, out y hy]
      · simp [hy]
    · simp [hx]
  have lift {p q : Graph} (e : p.order = q.order)
      (a : ∀ x y, Edge p x y → Edge q x y) {x y k} (w : Walk p x y k) :
      Walk q x y k := by
    induction w with
    | nil h => exact .nil (e ▸ h)
    | step f _ ih => exact .step (a _ _ f) ih
  constructor
  · intro x hx y hy
    obtain ⟨k,hk,w⟩ := hd.1 x (eq ▸ hx) y (eq ▸ hy)
    exact ⟨k,hk,lift eq.symm (fun s t => (edges s t).mpr) w⟩
  · obtain ⟨x,y,hx,hy,l⟩ := hd.2
    exact ⟨x,y,eq.symm ▸ hx,eq.symm ▸ hy,fun k w =>
      l k (lift eq (fun s t => (edges s t).mp) w)⟩

-- Eight bits per distance.
def dist (row v : Nat) : Nat := (row >>> (8*v)) % 256

def tree (g : Graph) (D s row : Nat) :=
  allBelow (fun x => decide (dist row x ≤ D) &&
    (x == s || (g.out x).any (fun y => decide (y < g.order ∧ dist row y < dist row x)))) g.order

theorem tree_ok {g D s row} (h : tree g D s row = true) : From g D s := by
  have path (x : Nat) (hx : x < g.order) :
      ∃ k, k ≤ dist row x ∧ Walk g x s k := by
    induction x using (measure (dist row)).wf.induction with
    | h x ih =>
      have a := below h x hx
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
        decide_eq_true_eq] at a
      rcases a.2 with rfl|⟨y,m,hy,lt⟩
      · exact ⟨0,Nat.zero_le _,.nil hx⟩
      · obtain ⟨k,hk,w⟩ := ih y lt hy
        exact ⟨k+1,by omega,.step ⟨hx,hy,.inl m⟩ w⟩
  have flip {x y k} (w : Walk g x y k) :
      ∀ z l, Walk g x z l → Walk g y z (k+l) := by
    induction w with
    | nil => intro z l v; simpa using v
    | step e _ ih =>
      intro z l v
      rw [show _ + 1 + l = _ + (l+1) from Nat.add_right_comm _ _ _]
      exact ih z (l+1) (.step ⟨e.2.1,e.1,e.2.2.symm⟩ v)
  intro x hx
  obtain ⟨k,hk,w⟩ := path x hx
  have le : dist row x ≤ D := of_decide_eq_true (Bool.and_eq_true_iff.mp (below h x hx)).1
  exact ⟨k,Nat.le_trans hk le,flip w x 0 (.nil hx)⟩

def barrier (g : Graph) (D s t row : Nat) :=
  decide (s < g.order ∧ t < g.order ∧ dist row s + D ≤ dist row t) &&
  allBelow (fun x => (g.out x).all (fun y =>
    decide (dist row y ≤ dist row x + 1 ∧ dist row x ≤ dist row y + 1))) g.order

theorem barrier_ok {g D s t row} (h : barrier g D s t row = true) :
    ∃ x y, x < g.order ∧ y < g.order ∧ ∀ k, Walk g x y k → D ≤ k := by
  unfold barrier at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have one (x y) (hx : x < g.order) (m : y ∈ g.out x) :
      dist row y ≤ dist row x + 1 ∧ dist row x ≤ dist row y + 1 :=
    of_decide_eq_true ((List.all_eq_true.mp (below h.2 x hx)) y m)
  have bound {x y k} (w : Walk g x y k) : dist row y ≤ dist row x + k := by
    induction w with
    | nil => exact Nat.le_refl _
    | step e _ ih =>
      rcases e.2.2 with m|m
      · have := one _ _ e.1 m; omega
      · have := one _ _ e.2.1 m; omega
  refine ⟨s,t,h.1.1,h.1.2.1,?_⟩
  intro k w
  have := bound w
  omega

-- Each generator is a certified onto endomorphism with a supplied right inverse.
def rotation (g : Graph) (p q : Nat) :=
  allBelow (fun x => decide (get p x < g.order ∧ get q x < g.order) &&
    get p (get q x) == x &&
    (g.out x).all (fun y => (g.out (get p x)).contains (get p y))) g.order

theorem rotate {g p q} (ok : rotation g p q = true) {x D} (hx : x < g.order)
    (f : From g D (get q x)) : From g D x := by
  have info (v) (hv : v < g.order) :
      (get p v < g.order ∧ get q v < g.order) ∧ get p (get q v) = v ∧
      ∀ u ∈ g.out v, get p u ∈ g.out (get p v) := by
    have i := below ok v hv
    simpa only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,
      List.contains_iff_mem, and_assoc] using i
  have lift {a b k} (w : Walk g a b k) : Walk g (get p a) (get p b) k := by
    induction w with
    | nil h => exact .nil (info _ h).1.1
    | step e _ ih =>
      have u := info _ e.1
      have v := info _ e.2.1
      exact .step ⟨u.1.1,v.1.1, Or.imp (u.2.2 _) (v.2.2 _) e.2.2⟩ ih
  intro y hy
  obtain ⟨k,hk,w⟩ := f (get q y) (info _ hy).1.2
  exact ⟨k,hk,by simpa only [(info x hx).2.1,(info y hy).2.1] using lift w⟩

def cover (g : Graph) (rank : Nat) (moves : List (Nat × Nat)) (roots : List Nat) :=
  moves.all (fun pq => rotation g pq.1 pq.2) &&
  allBelow (fun x => roots.contains x || moves.any (fun pq =>
    decide (get rank (get pq.2 x) < get rank x))) g.order

theorem certify {g D rank moves roots s t row}
    (hc : cover g rank moves roots = true)
    (ht : ∀ x ∈ roots, From g D x)
    (hb : barrier g D s t row = true) : Diameter g D := by
  refine ⟨?_,barrier_ok hb⟩
  intro x hx
  induction x using (measure (get rank)).wf.induction with
  | h x ih =>
    have a := Bool.and_eq_true_iff.mp hc
    have b := below a.2 x hx
    simp only [Bool.or_eq_true,List.contains_iff_mem,List.any_eq_true,decide_eq_true_eq] at b
    rcases b with m|⟨pq,m,lt⟩
    · exact ht _ m
    · have hrot := List.all_eq_true.mp a.1 pq m
      have i := below hrot x hx
      simp only [Bool.and_eq_true,decide_eq_true_eq] at i
      exact rotate hrot hx (ih _ lt i.1.1.2)
end Fullerene
