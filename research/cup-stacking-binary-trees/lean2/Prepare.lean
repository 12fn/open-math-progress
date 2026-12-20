import Top
namespace Cup.Large

/-- The upper packets may be prepared independently of any choices made
for the bottom layers. The remaining path segment has length n. -/
def Prepared (l m n : ℕ) (u v : Multiset ℕ) : Prop :=
  ∀ A B, St 3 m A → St 3 m B →
    ∃ a b, Reach (m+1+l) (stem l (init (m+1))) (segment 0 n + side l a b) ∧
      pop m m a = A + supply (2*(m+1)) u ∧ pop m m b = B + supply (2*(m+1)) v

lemma segment_eq_stem (l : ℕ) (a b : Config) :
    stem l (glue 1 a b) = segment 0 (l+1) + side l a b := by
  induction l with
  | zero =>
    rw [segment_one]; funext q
    match q with
    | [] | false::_ | true::_ => simp [side,stem,below,glue,oneStack]
  | succ l ih =>
    funext q
    match q with
    | [] => simp [side,stem,below,glue,segment]
    | true::_ => simp [side,stem,below,glue,segment]
    | false::q =>
      rw [stem,ih]
      simp [glue,segment,side,below]

lemma side_sum (l : ℕ) (a b c d : Config) :
    side l (a+c) (b+d) = side l a b + side l c d := by
  unfold side
  rw [← below_add]
  congr 1; funext p
  match p with
  | [] | false::_ | true::_ => simp [glue]

lemma prepare_aux {m l n : ℕ} (hm : 4 ≤ m) {a b : Config}
    {u v : Multiset ℕ}
    (r : Reach (m-4+1+l) (stem l (init (m-4+1))) (segment 0 n + side l a b))
    (pa : ∀ x, pop m m (a+cut m x) = pop 3 m x + supply (2*(m+1)) u)
    (pb : ∀ x, pop m m (b+cut m x) = pop 3 m x + supply (2*(m+1)) v) :
    Prepared l m n u v := by
  rintro A B ⟨x,rx,tx,ex⟩ ⟨y,ry,ty,ey⟩
  refine ⟨_,_,?_,by rw [← ex]; exact pa x,by rw [← ey];exact pb y⟩
  have rr := (rx.glue ry 1).stem l
  rw [← init_succ,cut_split hm tx,cut_split hm ty] at rr
  have eg : glue 1 (init (m-4)+cut m x) (init (m-4)+cut m y) =
      init (m-4+1) + glue 0 (cut m x) (cut m y) := by
    rw [init_succ]; funext p
    match p with
    | [] | false::_ | true::_ => simp [glue]
  rw [eg,stem_add] at rr
  have ap : Apart (init (m-4+1)) (glue 0 (cut m x) (cut m y)) := by
    intro p hp
    simp [init] at hp
    match p with
    | [] => rfl
    | false::p | true::p => simp at hp; simp [glue,cut,show p.length+3 < m by omega]
  apply rr.trans'
  rw [side_sum,← add_assoc]
  exact (r.frame (ap.stem l)).mono (by omega)

lemma prep_stock {m t a} (hm : 4 ≤ m)
    (r : Reach (m-4+t) (stem t (init (m-4))) (below t a)) (ha : Ready (m+2) a) :
    ∃ u : Multiset ℕ, u.sum = 2^(m-4+1)-1+t ∧ (∀ x ∈ u, 0 < x ∧ x ≤ 2*(m+1)) ∧
      (∀ b, pop m m (a+cut m b) = pop 3 m b + supply (2*(m+1)) u) := by
  obtain ⟨u,e,hu,b⟩ := pop_supply m m (2*(m+1)) le_rfl (by omega) a (by
    intro p hp
    have h : p.length ≤ m-4 := by by_contra hn; exact hp (smaller r p (by omega))
    have := ha p hp
    omega)
  exact ⟨u,hu.trans (upper_mass r (by omega)),b,e⟩

/-- The left side accounts for the root and stem. -/
lemma prepare {m l : ℕ} (hm : 4 ≤ m)
    (h : ∀ t ≤ m+1, ZP (m-4) t (m+2)) :
    ∃ n u v, (n=0 ∨ (m+1 ≤ l ∧ n=l+1)) ∧
      (u : Multiset ℕ).sum+n = 2^(m-4+1)+l ∧ (v : Multiset ℕ).sum+1 = 2^(m-4+1) ∧
      (∀ x ∈ u, 0 < x ∧ x ≤ 2*(m+1)) ∧ (∀ x ∈ v, 0 < x ∧ x ≤ 2*(m+1)) ∧
      Prepared l m n u v := by
  obtain ⟨_,b,rb,hb⟩ := h 0 (by omega)
  obtain ⟨v,hv,bv,ev⟩ := prep_stock hm rb hb
  have pos : 1 ≤ 2^(m-4+1) := Nat.one_le_two_pow
  by_cases hl : l < m+1
  · obtain ⟨_,a,ra,ha⟩ := h (l+1) (by omega)
    obtain ⟨u,hu,bu,eu⟩ := prep_stock hm ra ha
    refine ⟨0,u,v,.inl rfl,by omega,by omega,bu,bv,prepare_aux hm ?_ eu ev⟩
    rw [show segment 0 0 = 0 by funext p; simp [segment],zero_add]
    exact joinHalves ra rb
  · refine ⟨l+1,v,v,.inr ⟨by omega,rfl⟩,by omega,by omega,bv,bv,prepare_aux hm ?_ ev ev⟩
    rw [← segment_eq_stem,init_succ]
    exact (rb.glue rb 1).stem l

end Cup.Large
