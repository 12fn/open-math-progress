import Response

/- Three connectors oriented bottom to next top. -/
namespace Star
noncomputable section
structure Piece where
  w : Weight
  b : Load
  n : ℕ

def resp (A : Piece) := reduce A.w A.b A.n
def topRoot (A : Piece) (v : Volt) := top v A.n
def botRoot (A : Piece) (v : Volt) := bot v A.n
def internal (A : Piece) (v : Volt) := score A.w A.b v A.n

def objective (M : ℝ) (A B C : Piece) (u v w : Volt) :=
  internal A u + internal B v + internal C w -
  ((botRoot A u - topRoot B v)^2 +
   (botRoot B v - topRoot C w)^2 +
   (botRoot C w - topRoot A u)^2)/M

def tilt (A : Piece) (v : Volt) (i j : ℝ) :=
  internal A v + 2*i*topRoot A v - 2*j*botRoot A v

def gain (a : Resp) (s : ℝ) := a.C + (a.t+s)^2/(2*a.k)
def rootD (a : Resp) (s : ℝ) := (a.t+s)/(2*a.k)

lemma tilt_identity (a : Resp) (x d i j : ℝ) (hk : 0 < a.k) (h : a.Q = j-i) :
    model a x d + 2*i*(x+d) - 2*j*(x-d) =
    gain a (i+j) - 2*a.k*(d - rootD a (i+j))^2 := by
  unfold model gain rootD
  rw [h]
  field_simp
  ring

theorem tilt_max (A : Piece) (h : Pos A.w A.n) (i j : ℝ) (hq : (resp A).Q = j-i) :
    (∀ v, tilt A v i j ≤ gain (resp A) (i+j)) ∧
    (∀ x, ∃ v, topRoot A v = x + rootD (resp A) (i+j) ∧
               botRoot A v = x - rootD (resp A) (i+j) ∧
               tilt A v i j = gain (resp A) (i+j)) := by
  have hk : 0 < (resp A).k := positive h A.b
  obtain ⟨bound,attain⟩ := arm_max h A.b
  constructor
  · intro v
    unfold tilt internal topRoot botRoot top bot
    refine (sub_le_sub_iff_right _ |>.mpr (add_le_add_left (bound v) _)).trans ?_
    rw [tilt_identity (reduce A.w A.b A.n) _ _ _ _ hk hq]
    exact sub_le_self _ (by positivity)
  · intro x
    obtain ⟨v,hx,hd,hv⟩ := attain x (rootD (resp A) (i+j))
    refine ⟨v, by simp [topRoot,top,hx,hd], by simp [botRoot,bot,hx,hd], ?_⟩
    unfold tilt internal topRoot botRoot top bot
    rw [hv,hx,hd,tilt_identity (reduce A.w A.b A.n) _ _ _ _ hk hq]
    simp [resp]

def dual (M : ℝ) (a b c : Resp) (i j l : ℝ) :=
  gain a (l+i) + gain b (i+j) + gain c (j+l) + M*(i^2+j^2+l^2)

lemma joins (M : ℝ) (A B C : Piece) (u v w : Volt) (i j l : ℝ) (hM : 0 < M) :
    objective M A B C u v w =
      tilt A u l i + tilt B v i j + tilt C w j l + M*(i^2+j^2+l^2) -
     ((botRoot A u - topRoot B v - M*i)^2 +
      (botRoot B v - topRoot C w - M*j)^2 +
      (botRoot C w - topRoot A u - M*l)^2)/M := by
  unfold objective tilt
  field_simp
  ring

def best (M : ℝ) (A B C : Piece) (r : ℝ) : Prop :=
  (∀ u v w, objective M A B C u v w ≤ r) ∧ (∃ u v w, objective M A B C u v w = r)

theorem close (M : ℝ) (A B C : Piece) (ha : Pos A.w A.n)
    (hb : Pos B.w B.n) (hc : Pos C.w C.n) (hM : 0 < M) (i j l : ℝ)
    (qa : (resp A).Q = i-l) (qb : (resp B).Q = j-i) (qc : (resp C).Q = l-j)
    (loop : M*(i+j+l) + 2*(rootD (resp A) (l+i) + rootD (resp B) (i+j) +
      rootD (resp C) (j+l)) = 0) :
    best M A B C (dual M (resp A) (resp B) (resp C) i j l) := by
  obtain ⟨ba,aa⟩ := tilt_max A ha l i qa
  obtain ⟨bb,ab⟩ := tilt_max B hb i j qb
  obtain ⟨bc,ac⟩ := tilt_max C hc j l qc
  constructor
  · intro u v w
    rw [joins _ _ _ _ _ _ _ i j l hM]
    exact (sub_le_self _ (by positivity)).trans
      (add_le_add_left (add_le_add (add_le_add (ba u) (bb v)) (bc w)) _)
  · let da := rootD (resp A) (l+i)
    let db := rootD (resp B) (i+j)
    let dc := rootD (resp C) (j+l)
    let x := -da-db-M*i
    let y := x-db-dc-M*j
    obtain ⟨u,hu,lu,tu⟩ := aa 0
    obtain ⟨v,hv,lv,tv⟩ := ab x
    obtain ⟨w,hw,lw,tw⟩ := ac y
    have e₁ : botRoot A u - topRoot B v - M*i = 0 := by
      rw [lu,hv]; unfold x da db; ring
    have e₂ : botRoot B v - topRoot C w - M*j = 0 := by
      rw [lv,hw]; unfold y db dc; ring
    have e₃ : botRoot C w - topRoot A u - M*l = 0 := by
      rw [lw,hu]; unfold y x da db dc; linarith only [loop]
    refine ⟨u,v,w,?_⟩
    rw [joins _ _ _ _ _ _ _ i j l hM,tu,tv,tw,e₁,e₂,e₃]
    simp [dual]

def shift (M : ℝ) (a b c : Resp) :=
  -(M*(a.Q-c.Q) + (a.t+a.Q)/a.k + (b.t+a.Q-c.Q)/b.k + (c.t-c.Q)/c.k) /
    (3*M + 2/a.k + 2/b.k + 2/c.k)

def answer (M : ℝ) (a b c : Resp) :=
  let s := shift M a b c
  dual M a b c (s+a.Q) (s-c.Q) s

lemma voltage (M : ℝ) (a b c : Resp) (hM : 0 < M) (ha : 0 < a.k)
    (hb : 0 < b.k) (hc : 0 < c.k) (s : ℝ) (hs : s = shift M a b c) :
    M*((s+a.Q)+(s-c.Q)+s) + 2*(rootD a (s+(s+a.Q)) +
    rootD b ((s+a.Q)+(s-c.Q)) + rootD c ((s-c.Q)+s)) = 0 := by
  have hp : 0 < 3*M + 2/a.k + 2/b.k + 2/c.k := by positivity
  have he := (eq_div_iff hp.ne').mp hs
  unfold rootD
  field_simp at he ⊢
  linarith only [he]

theorem solve (M : ℝ) (A B C : Piece) (ha : Pos A.w A.n)
    (hb : Pos B.w B.n) (hc : Pos C.w C.n) (hM : 0 < M)
    (bal : (resp A).Q + (resp B).Q + (resp C).Q = 0) :
    best M A B C (answer M (resp A) (resp B) (resp C)) := by
  apply close M A B C ha hb hc hM
  · ring
  · linarith only [bal]
  · ring
  · exact voltage _ _ _ _ hM (positive ha A.b) (positive hb B.b) (positive hc C.b) _ rfl

end
end Star
