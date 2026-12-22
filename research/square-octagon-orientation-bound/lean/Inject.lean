import Faces
namespace Oct
open Port
variable {m n x y : ℕ} {f g : Field} {r : V}

def H (p : Field) (x y : ℕ) := X p x y - D p x y - A p (x+1) y
def K (p : Field) (x y : ℕ) := Y p x y - A p x (y+1) - B p x (y+1)

-- Path from the southwest N port, first north, then east.
def base (p : Field) : ℕ → ℕ → ℤ
| 0, 0 => 0
| 0, y+1 => base p 0 y + K p 0 y
| x+1, y => base p x y + H p x y

def liftP (p : Field) (v : V) :=
  let (x,y,d) := v
  base p x y + match d with
    | N => 0
    | W => A p x y
    | S => A p x y + B p x y
    | E => -D p x y

def Flat (m n : ℕ) (p : Field) :=
  (∀ x y, x < m → y < n → sq p x y = 0) ∧
  (∀ x y, x+1 < m → y+1 < n → oc p x y = 6)

theorem closed (hp : Flat m n f) (i : x+1 < m) (j : y+1 < n) :
    H f x y + K f (x+1) y = K f x y + H f x (y+1) := by
  have a := hp.1 x (y+1) (by omega) j
  have b := hp.2 x y i j
  unfold sq at a
  unfold oc at b
  unfold H K
  omega

theorem vertical (hp : Flat m n f) (i : x < m) (j : y+1 < n) :
    base f x (y+1) = base f x y + K f x y := by
  induction x with
  | zero => rw [base]
  | succ x ih =>
    have := closed hp i j
    simp only [base, ih (by omega)]
    omega

def Grad (m n : ℕ) (p : Field) (t : V → ℤ) :=
  ∀ u v, Edge m n u v → p u v = t v - t u

theorem gradient (hp : Flat m n f) : Grad m n f (liftP f) := by
  intro u v e
  cases e with
  | a i j => simp [liftP,A]
  | b i j => simp [liftP,B]
  | c i j =>
    have z := hp.1 _ _ i j
    unfold sq A B C D at z
    dsimp [liftP,A,B,D]
    omega
  | d i j => simp [liftP,D]
  | h i j =>
    dsimp [liftP]
    rw [base]
    unfold H X
    omega
  | v i j =>
    dsimp [liftP]
    rw [vertical hp i j]
    unfold K Y
    omega

theorem flat_diff (s : ∀ x y, x < m → y < n → sq f x y = sq g x y)
    (o : ∀ x y, x+1 < m → y+1 < n → oc f x y = oc g x y) :
    Flat m n (fun u v => f u v - g u v) := by
  constructor
  · intro x y i j
    have h := s x y i j
    unfold sq A B C D at h ⊢
    dsimp only
    omega
  · intro x y i j
    have h := o x y i j
    unfold oc X Y A B C D at h ⊢
    dsimp only
    omega

theorem mono_path {t : V → ℤ} (hg : Valid m n r g)
    (h : Grad m n (fun u v => f u v - g u v) t) {u v : V}
    (path : Relation.ReflTransGen (Arrow m n f) u v) : t u ≤ t v := by
  induction path with
  | refl => exact le_rfl
  | tail _ a ih =>
    rcases a with ⟨e,b⟩ | ⟨e,b⟩ <;>
      have z := h _ _ e <;> dsimp only at z <;> have := hg.bits _ _ e <;> omega

theorem endpoints {u v : V} (e : Edge m n u v) :
    inside m n u ∧ inside m n v := by
  cases e <;> dsimp [inside] <;> omega

theorem grad_unique (hf : Valid m n r f) (hg : Valid m n r g)
    {t : V → ℤ} (h : Grad m n (fun u v => f u v - g u v) t) : f = g := by
  have h' : Grad m n (fun u v => g u v - f u v) (fun v => -t v) := by
    intro u v e
    have := h u v e
    dsimp only at this ⊢
    omega
  have const (v) (i : inside m n v) : t v = t r := by
    have a := mono_path hg h (hf.reach v i)
    have b := mono_path hf h' (hg.reach v i)
    omega
  funext u v
  by_cases e : Edge m n u v
  · obtain ⟨i,j⟩ := endpoints e
    have := h u v e
    rw [const u i, const v j] at this
    dsimp only at this
    omega
  · rw [hf.zero u v e, hg.zero u v e]

theorem determined (hf : Valid m n r f) (hg : Valid m n r g)
    (s : ∀ x y, x < m → y < n → sq f x y = sq g x y)
    (o : ∀ x y, x+1 < m → y+1 < n → oc f x y = oc g x y) : f = g := by
  exact grad_unique hf hg (gradient (flat_diff s o))
end Oct
