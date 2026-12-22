import Upper
import Lower
import Mathlib.Tactic.Ring
namespace Companion
open Classical Function
noncomputable section
variable {n : ℕ} {B M : Type} (f : Bool ↪ B)

def embed (p : P n) : Page n B := (p.1,f p.2)
def liftC (c : C n) : Cache n B := fun s => (c s).map (embed f)

theorem has_lift (c : C n) (p : P n) :
    has (liftC f c) (embed f p) ↔ has c p := by
  unfold has
  apply exists_congr
  intro s
  simp [liftC, Option.map_eq_some_iff,embed, Prod.ext_iff]

theorem put_lift (c : C n) (s : Slot n) (p : P n) :
    liftC f (put c s p) = put (liftC f c) s (embed f p) := by
  funext t
  by_cases h : t = s
  · subst t; simp [liftC]
  · rw [away _ _ h]; simp [liftC,away _ _ h]

theorem lift_run {xs : List (P n)} {c : C n} {d : ℕ} (r : Run xs c d) :
    Run (xs.map (embed f)) (liftC f c) d := by
  induction r with
  | start => exact Run.start
  | hit _ h ih => exact .hit ih ((has_lift f _ _).2 h)
  | miss _ h l ih =>
    rw [put_lift,List.map_cons]
    exact .miss ih (mt (has_lift f _ _).1 h) l

variable (a : Policy n B M)
def restrictP : Policy n Bool M where
  init := a.init
  hit m c p := a.hit m (liftC f c) (embed f p)
  load m c p :=
    let z := a.load m (liftC f c) (embed f p)
    (⟨z.1.val,z.1.property⟩,z.2)

def liftState (x : State n Bool M) : State n B M := ⟨liftC f x.c,x.mem,x.cost⟩
theorem lift_play (xs : List (P n)) :
    play a (xs.map (embed f)) = liftState f (play (restrictP f a) xs) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [List.map_cons,play,ih,play]
    simp only [liftState,has_lift]
    split
    · rfl
    · simp [restrictP,put_lift]

theorem arbitrary_pages (T : ℕ) (g : Bool ↪ B) :
    ∃ (xs : List (Page n B)) (o : Cache n B) (d : ℕ),
      xs.length = T ∧ (play a xs).cost = T ∧ Run xs o d ∧
      (2*n+1)*d ≤ T + (2*n+1)*(2*n+1) := by
  obtain ⟨ys,o,d,len,cost,r,b⟩ := lower (restrictP g a) T
  exact ⟨_,_,_,(List.length_map (f := embed g)).trans len,
    by rw [lift_play]; exact cost, lift_run g r,b⟩

-- Numerator, denominator, and additive allowance after clearing denominators.
def competitive (u v z : ℕ) : Prop :=
  ∀ (xs : List (Page n B)) (o : Cache n B) (d : ℕ), Run xs o d →
    v * (play a xs).cost ≤ u * d + z

theorem attainable (n : ℕ) (B : Type) :
    competitive (marking n B) (2*n+1) 1 (2*n+1) := by
  intro xs o d r
  rw [one_mul]; exact upper r

theorem necessary (g : Bool ↪ B) {u v z : ℕ} (h : competitive a u v z) :
    (2*n+1)*v ≤ u := by
  let k := 2*n+1
  let T := u*(k*k)+k*z+1
  obtain ⟨xs,o,d,_,cost,r,b⟩ := arbitrary_pages a T g
  have pay := h _ _ _ r
  rw [cost] at pay
  by_contra! lt
  have le : u+1 ≤ k*v := lt
  have bad : (u+1)*T ≤ u*T + (u*(k*k)+k*z) := calc
    _ ≤ (k*v)*T := Nat.mul_le_mul_right T le
    _ = k*(v*T) := Nat.mul_assoc .. 
    _ ≤ k*(u*d+z) := Nat.mul_le_mul_left _ pay
    _ = u*(k*d)+k*z := by ring
    _ ≤ u*(T+k*k)+k*z := Nat.add_le_add_right (Nat.mul_le_mul_left u b) _
    _ = _ := by ring
  rw [Nat.add_mul,one_mul] at bad
  exact Nat.not_succ_le_self _ (Nat.le_of_add_le_add_left bad)

#print axioms necessary
#print axioms attainable
end
end Companion
