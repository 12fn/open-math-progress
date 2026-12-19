import Pot

namespace Rainbow
def f2 (t : ℕ) := if t = 3 then 18 else 5*t+1+t/8+(t+5)/8
def f3 (t : ℕ) := if t = 3 then 22 else if t%6 = 1 ∨ t%6 = 5 then 6*t
  else if t%6 = 3 then 6*t+6 else 6*t+3

variable {k t w m u a : ℕ}
def AtRoot (F : ℕ → ℕ) (s : State k) :=
  ∀ t w, 4 ≤ t → Walk t s (rot s) w → F t ≤ w

theorem telescope {f : Fin m → State k → ℕ} {next : Fin m → Fin m}
    (h : ∀ r, Bound u a [] (f r) (f (next r)))
    (phase : ℕ → Fin m) (e : ∀ i, phase (i+1) = next (phase i))
    {s b : State k} (l : Walk t s b w) (i : ℕ) :
    f (phase (i+t)) b + a*t ≤ f (phase i) s + u*w := by
  induction t generalizing s w i with
  | zero => rw [Walk] at l; simp [l.1]
  | succ t ih =>
    rw [Walk] at l
    obtain ⟨b,c,d,r,q,rfl⟩ := l
    have h₁ := h (phase i) s b c (by simp) r
    rw [← e] at h₁
    have h₂ := ih q (i+1)
    rw [show i+t.succ = i+1+t by omega,Nat.mul_succ,Nat.mul_add u]
    omega

def next2 (r : Fin 8) : Fin 8 := ⟨(r.val+1)%8, by omega⟩
def due2 (r : Fin 8) := 12 + (4*(1+(r.val+5)/8) - r.val)
def phase2 (i : ℕ) : Fin 8 := ⟨i%8,by omega⟩
def next3 (r : Fin 10) : Fin 10 := ⟨if r.val < 9 then r.val+1 else 4,by split <;> omega⟩
def phase3 (i : ℕ) : Fin 10 :=
  if h : i < 4 then ⟨i,by omega⟩ else ⟨4+(i-4)%6,by omega⟩
def due3 (r : Fin 10) :=
  if r.val < 4 then 0 else if r.val%6 = 1 ∨ r.val%6 = 5 then 0 else if r.val%6 = 3 then 6 else 3

theorem via2 {f : Fin 8 → State 2 → ℕ} {s : State 2}
    (h : ∀ r, Bound 4 21 [] (f r) (f (next2 r)))
    (start : f 0 s ≤ 12) (stop : ∀ r, due2 r ≤ f r (rot s)) : AtRoot f2 s := by
  intro t w ht l
  have e (i : ℕ) : phase2 (i+1) = next2 (phase2 i) := by
    apply Fin.ext; simp [phase2,next2,Nat.mod_add_mod]
  have b := telescope h phase2 e l 0
  rw [zero_add,show phase2 0 = 0 from rfl] at b
  have z := stop (phase2 t)
  simp only [due2,phase2] at z b
  unfold f2; split <;> omega

theorem via3 {f : Fin 10 → State 3 → ℕ} {s : State 3}
    (h : ∀ r, Bound 1 6 [] (f r) (f (next3 r)))
    (start : f 0 s ≤ 0) (stop : ∀ r, due3 r ≤ f r (rot s)) : AtRoot f3 s := by
  intro t w ht l
  have e (i : ℕ) : phase3 (i+1) = next3 (phase3 i) := by
    apply Fin.ext; simp only [next3,phase3]; split_ifs <;> simp_all only <;> omega
  have b := telescope h phase3 e l 0
  rw [zero_add,show phase3 0 = 0 from rfl] at b
  have z := stop (phase3 t)
  simp only [due3,phase3,dif_neg (show ¬t < 4 by omega)] at z b
  unfold f3; split_ifs at z ⊢ <;> omega

theorem outside2 {t w : ℕ} (ht : 4 ≤ t) (h : 37*t ≤ 7*w) : f2 t ≤ w := by
  unfold f2; split
  · omega
  have : t%8 = 0 ∨ t%8 = 1 ∨ t%8 = 2 ∨ t%8 = 3 ∨ t%8 = 4 ∨ t%8 = 5 ∨ t%8 = 6 ∨ t%8 = 7 := by omega
  rcases this with h|h|h|h|h|h|h|h <;> omega
theorem outside3 {t w : ℕ} (ht : 4 ≤ t) (h : 20*t ≤ 3*w) : f3 t ≤ w := by
  unfold f3; split_ifs <;> omega

theorem rotateBill (s z : State k) (j : Row) :
    ∑ r : Row, cost (s (r+j)) (z (r+j+1)) = bill s z := by
  exact Fintype.sum_equiv (⟨fun r => r+j,fun r => r-j,by intro; simp,by intro; simp⟩ : Row ≃ Row)
    _ _ (fun _ => rfl)

def Auto (g : D k → D k) :=
  ∀ a b c d, Cell a b c d → Cell (g a) (g b) (g c) (g d) ∧ cost (g b) (g d) = cost b d
instance (g : D k → D k) : Decidable (Auto g) := by unfold Auto; infer_instance
def twist (j : Row) (g : D k → D k) (s : State k) : State k := fun r => g (s (r+j))

theorem mapWalk {g : D k → D k} (hg : Auto g) (j : Row)
    {s b : State k} (l : Walk t s b w) :
    Walk t (twist j g s) (twist j g b) w := by
  induction t generalizing s w with
  | zero => rw [Walk] at *; exact ⟨congrArg _ l.1,l.2⟩
  | succ t ih =>
    rw [Walk] at l ⊢
    obtain ⟨d,c,f,⟨v,h,rfl⟩,q,rfl⟩ := l
    refine ⟨_,_,_,⟨twist j g v,?_,?_⟩,ih q,rfl⟩
    · intro r; unfold twist; rw [add_right_comm r 1]; exact (hg _ _ _ _ (h _)).1
    · rw [← rotateBill d v j]
      unfold bill
      apply Finset.sum_congr rfl
      intro r _; unfold twist; rw [add_right_comm r 1]; exact (hg _ _ _ _ (h _)).2

theorem rotWalk {s b : State k} (l : Walk t s b w) : Walk t (rot s) (rot b) w :=
  mapWalk (g := id) (fun _ _ _ _ h => ⟨h,rfl⟩) 1 l

def orbit (gs : List (D k → D k)) (s : State k) : List (State k) :=
  gs.flatMap fun g => (List.finRange 6).map fun j => twist j g s
def InverseAuto (g h : D k → D k) := Auto h ∧ ∀ i, h (g i) = i
instance (g h : D k → D k) : Decidable (InverseAuto g h) := by unfold InverseAuto; infer_instance

theorem orbit_ok {gs : List (D k → D k)} {s : State k} {F : ℕ → ℕ}
    (hg : ∀ g ∈ gs, ∃ h, InverseAuto g h) (b : AtRoot F s) :
    ∀ x ∈ orbit gs s, AtRoot F x := by
  intro x hx t w ht l
  obtain ⟨g,hm,hh⟩ := List.mem_flatMap.mp hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hh
  obtain ⟨f,hf,r⟩ := hg g hm
  have q := mapWalk hf (-j) l
  apply b t w ht
  have a : twist (-j) f (twist j g s) = s := by funext i; simp [twist,r]
  have e : twist (-j) f (rot (twist j g s)) = rot s := by
    funext i; simp [twist,rot,add_right_comm _ 1 j,r]
  rwa [a,e] at q

theorem avoid {f : State k → ℕ} {l : List (State k)} (h : Bound u a l f f)
    {s b : State k} (q : Walk t s b w) :
    f b + a*t ≤ f s + u*w ∨
    ∃ x ∈ l, ∃ m n c d, Walk m s x c ∧ Walk n x b d ∧ t=m+n ∧ w=c+d := by
  induction t generalizing s w with
  | zero => rw [Walk] at q; left; simp [q.1]
  | succ t ih =>
    by_cases hl : s ∈ l
    · exact .inr ⟨s,hl,0,t+1,0,w,by simp [Walk],q,by omega,by omega⟩
    rw [Walk] at q
    obtain ⟨z,c,d,e,g,rfl⟩ := q
    rcases ih g with r|⟨x,hx,m,n,i,j,p,r,et,ew⟩
    · left; have := h s z c hl e; rw [Nat.mul_succ,Nat.mul_add u]; omega
    exact .inr ⟨x,hx,m+1,n,c+i,j,by rw [Walk]; exact ⟨z,c,i,e,p,rfl⟩,r,by omega,by omega⟩

theorem lowerLarge {f : State k → ℕ} {l : List (State k)} {F : ℕ → ℕ}
    (h : Bound u a l f f) (o : ∀ {t w}, 4 ≤ t → a*t ≤ u*w → F t ≤ w)
    (hl : ∀ x ∈ l, AtRoot F x) (ht : 4 ≤ t) (q : Trace k t w) : F t ≤ w := by
  obtain ⟨s,q⟩ := q
  suffices ∀ n x, f x = n → Walk t x (rot x) w → F t ≤ w from this _ _ rfl q
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x ex g
    rcases avoid h g with b|⟨y,hy,m,r,c,d,z,v,et,ew⟩
    · by_cases a' : a*t ≤ u*w
      · exact o ht a'
      exact ih (f (rot x)) (by omega) _ rfl (rotWalk g)
    apply hl y hy t w ht
    rw [show t = r+m by omega,walk_split]
    exact ⟨_,_,_,v,rotWalk z,by omega⟩
end Rainbow
