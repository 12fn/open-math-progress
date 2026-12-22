import Init

/- The local span obstruction, with wins and losses represented by interval updates. -/
namespace Stakes
variable {n : Nat}
structure Board (n : Nat) where
  lo : Fin n → Nat
  hi : Fin n → Nat

def after (s : Board n) (w l : Fin n) : Board n :=
  ⟨fun i => if i = w then s.lo i + 1 else s.lo i,
   fun i => if i = l then s.hi i - 1 else s.hi i⟩

def Hit (s : Board n) (a b : Nat) (i : Fin n) := s.lo i ≤ b ∧ a ≤ s.hi i
def Holds (s : Board n) (i : Fin n) (t : Nat) := Hit s t t i
def Across (s : Board n) (i : Fin n) (t : Nat) := s.lo i ≤ t ∧ t < s.hi i
def Gap (s : Board n) (t : Nat) := ∃ i, Across s i t
def Cover (s : Board n) (a b : Nat) := ∀ t, a ≤ t → t < b → Gap s t
def Live (s : Board n) (i : Fin n) := ∃ j, i ≠ j ∧ Hit s (s.lo i) (s.hi i) j

-- Relaxation: identities of unplayed edges are unnecessary for this obstruction.
inductive Win : Board n → Prop where
  | done {s} (h : ∀ i, s.lo i = s.hi i) : Win s
  | play {s} (i j : Fin n) (ne : i ≠ j)
      (di : s.lo i < s.hi i) (dj : s.lo j < s.hi j)
      (li : Live s i) (lj : Live s j)
      (left : Win (after s i j)) (right : Win (after s j i)) : Win s

theorem shrinks {s : Board n} {i w l : Fin n} {a b}
    (h : Hit (after s w l) a b i) : Hit s a b i := by
  unfold Hit at *
  simp only [after] at h
  split at h <;> split at h <;> omega

def Witness (s : Board n) := ∀ i t, Across s i t → ∃ j, i ≠ j ∧ Hit s t (t+1) j

theorem witness (s : Board n) (h : Win s) : Witness s := by
  induction h with
  | @done s h =>
    intro i t ht
    unfold Across at ht
    have := h i
    omega
  | @play s x y ne dx dy lx ly _ _ ih jh =>
    intro i t ht
    unfold Across at ht
    have take : ∀ w l, Witness (after s w l) → Across (after s w l) i t →
        ∃ j, i ≠ j ∧ Hit s t (t+1) j := by
      intro w l p q
      obtain ⟨j, a, b⟩ := p i t q
      exact ⟨j, a, shrinks b⟩
    by_cases h : Across (after s x y) i t
    · exact take x y ih h
    by_cases g : Across (after s y x) i t
    · exact take y x jh g
    simp only [Across, after] at h g
    by_cases a : i = x
    · subst i
      simp only [if_true, if_neg ne] at h g
      obtain ⟨j, k, u⟩ := lx
      exact ⟨j, k, by unfold Hit at *; omega⟩
    by_cases b : i = y
    · subst i
      simp only [if_true, if_neg a] at h g
      obtain ⟨j, k, u⟩ := ly
      exact ⟨j, k, by unfold Hit at *; omega⟩
    simp only [if_neg a, if_neg b] at h
    omega

noncomputable def number (P : Fin n → Prop) : Nat := by
  classical
  exact ((List.finRange n).filter fun i => decide (P i)).length

theorem positive {P : Fin n → Prop} {i} (h : P i) : 0 < number P := by
  classical
  unfold number
  apply List.length_pos_of_mem (a := i)
  exact List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true h⟩

theorem addCount {P Q R : Fin n → Prop}
    (p : ∀ i, P i → R i) (q : ∀ i, Q i → R i)
    (d : ∀ i, P i → Q i → False) : number P + number Q ≤ number R := by
  classical
  unfold number
  induction List.finRange n with
  | nil => simp
  | cons i xs ih =>
    simp only [List.filter_cons, decide_eq_true_eq]
    specialize p i
    specialize q i
    specialize d i
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> first | omega | grind

theorem mono {P Q : Fin n → Prop} (p : ∀ i, P i → Q i) : number P ≤ number Q :=
  Nat.le_trans (Nat.le_add_right _ _)
    (addCount (Q := fun _ => False) p (by simp) (by simp))

theorem strict {P Q : Fin n → Prop} (p : ∀ i, P i → Q i)
    {i} (h : Q i) (f : ¬ P i) : number P < number Q := by
  have a := addCount (Q := fun j => j = i) p (by rintro _ rfl; exact h)
    (by rintro _ x rfl; exact f x)
  have b := positive (P := fun j => j = i) (i := i) rfl
  omega

def Bound (s : Board n) := ∀ a b, a < b → Cover s a b →
  b + 3 ≤ a + 3 * number (Hit s a b)
def Strong (s : Board n) := ∀ a b, a < b → Cover s a b →
  ∀ x y, x ≠ y → Holds s x a → Holds s y b →
  b + 4 ≤ a + 3 * number (Hit s a b)

theorem cut {s : Board n} {a b t} (l : a ≤ t) (r : t < b) (h : ¬ Gap s t) :
    number (Hit s a t) + number (Hit s (t+1) b) ≤ number (Hit s a b) := by
  apply addCount
  · intro i u; unfold Hit at *; omega
  · intro i u; unfold Hit at *; omega
  · intro i u v
    exact h ⟨i, u.1, v.2⟩

-- An allowance of one player even for an empty side makes the cut estimates uniform.

theorem noHole {s : Board n} (H : Bound s) {a b} (h : Cover s a b) :
    b + 3 ≤ a + 3 * max 1 (number (Hit s a b)) := by
  by_cases e : a < b
  · have := H a b e h; omega
  omega

theorem oneHole {s : Board n} (H : Bound s) {a b t}
    (c : ∀ i, a ≤ i → i < b → i ≠ t → Gap s i) :
    b + 2 ≤ a + 3 * max 1 (number (Hit s a b)) := by
  classical
  by_cases h : Cover s a b
  · have := noHole H h; omega
  have l : a ≤ t := Classical.byContradiction fun k => h fun i x y => c i x y (by omega)
  have r : t < b := Classical.byContradiction fun k => h fun i x y => c i x y (by omega)
  have f : ¬ Gap s t := fun g => h fun i x y => by
    by_cases e : i = t
    · exact e.symm ▸ g
    exact c i x y e
  have m := cut l r f
  have u : a < t → t + 3 ≤ a + 3 * number (Hit s a t) := fun e =>
    H a t e (fun i x y => c i x (by omega) (by omega))
  have v : t+1 < b → b + 3 ≤ t+1 + 3 * number (Hit s (t+1) b) := fun e =>
    H (t+1) b e (fun i x y => c i (by omega) y (by omega))
  omega

theorem twoHoles {s : Board n} (H : Bound s) {a b t u k}
    (c : ∀ i, a ≤ i → i < b → i ≠ t → i ≠ u → Gap s i)
    (m : ∀ z, a ≤ z → z < b → ¬ Gap s z →
      max 1 (number (Hit s a z)) + max 1 (number (Hit s (z+1) b)) ≤ k)
    (f : ¬ Cover s a b) : b + 4 ≤ a + 3 * k := by
  classical
  have e : ∃ z, a ≤ z ∧ z < b ∧ ¬ Gap s z := Classical.byContradiction fun g =>
    f fun i x y => Classical.byContradiction fun h => g ⟨i,x,y,h⟩
  obtain ⟨z,x,y,h⟩ := e
  specialize m z x y h
  have p : ∃ v, ∀ i, a ≤ i → i < b → i ≠ z → i ≠ v → Gap s i := by
    by_cases w : z = t
    · exact ⟨u, by subst z; exact c⟩
    have j : z = u := Classical.byContradiction fun q => h (c z x y w q)
    subst u
    exact ⟨t, fun i l r d g => c i l r g d⟩
  obtain ⟨v,pv⟩ := p
  by_cases w : v < z
  · have j := oneHole H (a:=a) (b:=z) (t:=v) fun i l r => pv i l (by omega) (by omega)
    have q := noHole H (a:=z+1) (b:=b) fun i l r => pv i (by omega) r (by omega) (by omega)
    omega
  have j := oneHole H (a:=z+1) (b:=b) (t:=v) fun i l r => pv i (by omega) r (by omega)
  have q := noHole H (a:=a) (b:=z) fun i l r => pv i l (by omega) (by omega) (by omega)
  omega

theorem protectedStep {s : Board n} {w l x y : Fin n}
    (B : Bound (after s w l)) (S : Strong (after s w l))
    {a b} (ab : a < b) (c : Cover s a b)
    (xy : x ≠ y) (hx : Holds s x a) (hy : Holds s y b)
    (wx : w ≠ x) (ly : l ≠ y) : b + 4 ≤ a + 3 * number (Hit s a b) := by
  classical
  let r := after s w l
  have xl : r.lo x ≤ a := by simp [r, after, Ne.symm wx]; exact hx.1
  have yr : b ≤ r.hi y := by simp [r, after, Ne.symm ly]; exact hy.2
  have px : Hit s a b x := ⟨Nat.le_trans hx.1 (Nat.le_of_lt ab), hx.2⟩
  have py : Hit s a b y := ⟨hy.1, Nat.le_trans (Nat.le_of_lt ab) hy.2⟩
  have inc : ∀ i, Hit r a b i → Hit s a b i := fun _ => shrinks
  by_cases g : Cover r a b
  · by_cases d : number (Hit r a b) < number (Hit s a b)
    · have := B a b ab g; change _ ≤ a + 3 * number (Hit r a b) at this; omega
    have u : Hit r a b x := Classical.byContradiction fun h => d (strict inc px h)
    have v : Hit r a b y := Classical.byContradiction fun h => d (strict inc py h)
    exact Nat.le_trans (S a b ab g x y xy ⟨xl,u.2⟩ ⟨v.1,yr⟩)
      (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (mono inc)) a)
  apply twoHoles B (t:=s.lo w) (u:=s.hi l - 1) _ _ g
  · intro i a1 a2 e1 e2
    obtain ⟨j,hj⟩ := c i a1 a2
    refine ⟨j, ?_⟩
    unfold Across at *
    simp only [after]
    split <;> split <;> subst_vars <;> omega
  · intro z az zb f
    change ¬ Gap r z at f
    let P := fun i => Hit r a z i ∨ i = x
    let Q := fun i => Hit r (z+1) b i ∨ i = y
    have d : number P + number Q ≤ number (Hit s a b) := by
      apply addCount
      · rintro i (u|rfl)
        · exact inc i ⟨Nat.le_trans u.1 (Nat.le_of_lt zb),u.2⟩
        exact px
      · rintro i (u|rfl)
        · exact inc i ⟨u.1,by have := u.2; omega⟩
        exact py
      · rintro i (u|rfl) (v|rfl)
        · exact f ⟨i,u.1,v.2⟩
        · exact f ⟨_,u.1,by omega⟩
        · exact f ⟨_,by omega,v.2⟩
        · exact xy rfl
    have h₁ : max 1 (number (Hit r a z)) ≤ number P :=
      Nat.max_le.mpr ⟨(positive (i:=x) (Or.inr rfl)),(mono fun _ => Or.inl)⟩
    have h₂ : max 1 (number (Hit r (z+1) b)) ≤ number Q :=
      Nat.max_le.mpr ⟨(positive (i:=y) (Or.inr rfl)),(mono fun _ => Or.inl)⟩
    exact Nat.le_trans (Nat.add_le_add h₁ h₂) d

theorem strongStep {s : Board n} {w l : Fin n} (ne : w ≠ l)
    (p : Bound (after s w l) ∧ Strong (after s w l))
    (q : Bound (after s l w) ∧ Strong (after s l w)) : Strong s := by
  intro a b ab c x y xy hx hy
  by_cases ok : w ≠ x ∧ l ≠ y
  · exact protectedStep p.1 p.2 ab c xy hx hy ok.1 ok.2
  exact protectedStep q.1 q.2 ab c xy hx hy (by grind) (by grind)

theorem valid (s : Board n) (h : Win s) : ∀ i, s.lo i ≤ s.hi i := by
  induction h with
  | done e => intro i; exact Nat.le_of_eq (e i)
  | play _ _ _ _ _ _ _ _ _ ih _ =>
    intro i
    specialize ih i
    simp only [after] at ih
    split at ih <;> split at ih <;> omega

theorem ordinaryStep {s : Board n} {w l : Fin n} (ne : w ≠ l)
    (dw : s.lo w < s.hi w) (dl : s.lo l < s.hi l) (W : Witness s) (V : ∀ i, s.lo i ≤ s.hi i)
    (S : Strong s) (B : Bound (after s w l)) (T : Strong (after s w l)) : Bound s := by
  classical
  intro a b ab c
  have aa := c a (by omega) ab
  have bb := c (b-1) (by omega) (by omega)
  obtain ⟨x,hx⟩ := aa
  obtain ⟨y,hy⟩ := bb
  unfold Across at hx hy
  have left : Holds s x a := ⟨hx.1, by omega⟩
  have right : Holds s y b := ⟨by omega,by omega⟩
  by_cases d : ∃ i j, i ≠ j ∧ Holds s i a ∧ Holds s j b
  · obtain ⟨i,j,p,u,v⟩ := d
    have := S a b ab c i j p u v
    omega
  have e : x = y := Classical.byContradiction fun k => d ⟨x,y,k,left,right⟩
  subst y
  obtain ⟨j,jn,jh⟩ := W x a hx
  obtain ⟨k,kn,kh⟩ := W x (b-1) hy
  unfold Hit at jh kh
  have vj := V j
  have vk := V k
  have jl : ¬ Holds s j a := fun p => d ⟨j,x,Ne.symm jn,p,right⟩
  have kr : ¬ Holds s k b := fun p => d ⟨x,k,kn,left,p⟩
  unfold Holds Hit at jl kr
  have a1 : s.lo j = a+1 := by omega
  have b1 : s.hi k = b-1 := by omega
  have px : Hit s a b x := ⟨by omega,by omega⟩
  have pj : Hit s a b j := ⟨by omega,by omega⟩
  have two := strict (P:=fun i => i=x) (Q:=Hit s a b)
    (by rintro _ rfl; exact px) pj (Ne.symm jn)
  have one := positive (P:=fun i => i=x) (i:=x) rfl
  by_cases sm : b ≤ a+1
  · omega
  let r := after s w l
  by_cases u : x = w
  · subst w
    have h₁ : Holds r j (a+1) := by
      simp only [Holds,Hit,r,after,if_neg (Ne.symm jn)]
      split <;> subst_vars <;> omega
    have h₂ : Holds r x b := by simp only [Holds,Hit,r,after,if_true,if_neg ne]; omega
    have h₃ : Cover r (a+1) b := by
      intro t i o
      refine ⟨x, ?_⟩
      simp only [Across,r,after,if_true,if_neg ne]; omega
    have h₄ := T (a+1) b (by omega) h₃ j x (Ne.symm jn) h₁ h₂
    have h₅ : number (Hit (after s x l) (a+1) b) ≤ number (Hit s a b) := by
      apply mono; intro i v; have g := shrinks v; unfold Hit at *; omega
    omega
  by_cases v : x = l
  · subst l
    have h₁ : Holds r k (b-1) := by
      simp only [Holds,Hit,r,after,if_neg (Ne.symm kn)]
      split <;> subst_vars <;> omega
    have h₂ : Holds r x a := by simp only [Holds,Hit,r,after,if_true,if_neg u]; omega
    have h₃ : Cover r a (b-1) := by
      intro t i o
      refine ⟨x, ?_⟩
      simp only [Across,r,after,if_true,if_neg u]; omega
    have h₄ := T a (b-1) (by omega) h₃ x k kn h₂ h₁
    have h₅ : number (Hit (after s w x) a (b-1)) ≤ number (Hit s a b) := by
      apply mono; intro i h; have g := shrinks h; unfold Hit at *; omega
    omega
  have h : Cover r a b := by
    intro t i o
    refine ⟨x, ?_⟩
    simp only [Across,r,after,if_neg u,if_neg v]; omega
  exact Nat.le_trans (B a b ab h)
    (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (mono (fun _ => shrinks))) a)

theorem span (s : Board n) (h : Win s) : Bound s ∧ Strong s := by
  induction h with
  | @done s eq =>
    have f : ∀ a b, a < b → Cover s a b → False := by
      intro a b ab c
      obtain ⟨i,u⟩ := c a (Nat.le_refl a) ab
      have := eq i
      unfold Across at u
      omega
    exact ⟨fun a b l c => (f a b l c).elim,fun a b l c => (f a b l c).elim⟩
  | @play s x y ne dx dy lx ly p q ih jh =>
    have S := strongStep ne ih jh
    have W := witness s (.play x y ne dx dy lx ly p q)
    exact ⟨ordinaryStep ne dx dy W (valid s (.play x y ne dx dy lx ly p q)) S ih.1 ih.2, S⟩

#print axioms witness
#print axioms span
end Stakes

namespace Stakes.Fixtures
variable {n : Nat}
abbrev Games (n : Nat) := List (Fin n × Fin n)
abbrev Score (n : Nat) := Fin n → Nat

def degree (p : Fin n) : Games n → Nat
  | [] => 0
  | (i,j)::xs => (if p = i ∨ p = j then 1 else 0) + degree p xs

def board (s : Score n) (g : Games n) : Board n :=
  ⟨s,fun p => s p + degree p g⟩

def award (s : Score n) (w : Fin n) : Score n :=
  fun i => if i = w then s i + 1 else s i

inductive Policy : Score n → Games n → Prop where
  | finish (s : Score n) : Policy s []
  | schedule (s : Score n) (u v : Games n) (i j : Fin n) (ne : i ≠ j)
      (li : Live (board s (u ++ (i,j)::v)) i)
      (lj : Live (board s (u ++ (i,j)::v)) j)
      (first : Policy (award s i) (u ++ v))
      (second : Policy (award s j) (u ++ v)) :
        Policy s (u ++ (i,j)::v)

theorem remove (u v : Games n) (i j p : Fin n) :
    degree p (u ++ (i,j)::v) =
      (if p = i ∨ p = j then 1 else 0) + degree p (u ++ v) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨x,y⟩ := a
    simp only [List.cons_append, degree, ih]
    omega

theorem step (s : Score n) (u v : Games n) (i j w l : Fin n) (ne : i ≠ j)
    (order : w = i ∧ l = j ∨ w = j ∧ l = i) :
    after (board s (u ++ (i,j)::v)) w l = board (award s w) (u ++ v) := by
  unfold after board award
  congr 1
  funext p
  simp only [remove]
  rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> by_cases a : p = w <;>
    by_cases b : p = l <;> simp_all <;> omega

theorem relax {s : Score n} {g : Games n} (h : Policy s g) : Win (board s g) := by
  induction h with
  | finish s => exact .done (fun i => rfl)
  | schedule s u v i j ne li lj _ _ hi hj =>
    refine .play i j ne ?_ ?_ li lj ?_ ?_
    · simp only [board, remove, true_or, if_true]; omega
    · simp only [board, remove, or_true, if_true]; omega
    · rw [step s u v i j i j ne (.inl ⟨rfl,rfl⟩)]
      exact hi
    · rw [step s u v i j j i ne (.inr ⟨rfl,rfl⟩)]
      exact hj

theorem necessary {s : Score n} {g : Games n} (h : Policy s g) :
    Witness (board s g) ∧ Bound (board s g) ∧ Strong (board s g) :=
  ⟨witness _ (relax h), span _ (relax h)⟩

#print axioms necessary
end Stakes.Fixtures
