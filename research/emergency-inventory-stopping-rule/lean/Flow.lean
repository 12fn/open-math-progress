import Inventory
namespace Inventory

def ind (y x : X) : ℕ := if x = y then 1 else 0
def balanced (p : Policy) (w : Mass) (v : X → ℕ) :=
  dot (nextV p v) w = 11 * dot v w

theorem bal_add {p : Policy} {w : Mass} {v u : X → ℕ}
    (hv : balanced p w v) (hu : balanced p w u) (a : ℕ) :
    balanced p w (fun x => v x + a*u x) := by
  have e : nextV p (fun x => v x + a*u x) =
      fun x => nextV p v x + a * nextV p u x := by
    funext x; unfold nextV; ring
  unfold balanced at *
  rw [e,dot_add,dot_add,dot_scale a,dot_scale a,hv,hu]
  ring

theorem bal_span (p : Policy) (w : Mass) (l : List X)
    (hb : ∀ y ∈ l, balanced p w (ind y))
    (hz : ∀ v : X → ℕ, (∀ y ∈ l, v y = 0) → balanced p w v) :
    ∀ v, balanced p w v := by
  induction l with
  | nil => exact fun v => hz v (by simp)
  | cons y l ih =>
    apply ih (fun x hx => hb x (by simp [hx]))
    intro v hv
    let f := fun x => if x = y then 0 else v x
    have he : v = fun x => f x + v y * ind y x := by
      funext x; by_cases h : x = y <;> simp [h,f,ind]
    have hf : balanced p w f := by
      apply hz
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp [f]
      · simp [f,hv x hx]
    exact he.symm ▸ bal_add hf (hb y (by simp)) (v y)

theorem dot_zero {w : Mass} {v : X → ℕ} (h : ∀ z ∈ w, v z.1 = 0) :
    dot v w = 0 := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    rw [dot,h z (by simp),ih (fun x hx => h x (by simp [hx]))]
    simp

def flowTest (p : Policy) (w : Mass) : Bool :=
  decide (0 < total w) && w.all fun z =>
    decide (valid p z.1) &&
    decide (demand p z.1 ∈ w.map Prod.fst) &&
    decide (switchTo p z.1 (jump p z.1.2) ∈ w.map Prod.fst) &&
    decide (dot (nextV p (ind z.1)) w = 11 * dot (ind z.1) w)

theorem flow_sound {p : Policy} {w : Mass} (ht : flowTest p w) :
    stationary p w := by
  simp only [flowTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ht
  refine ⟨ht.1,fun z hz => (ht.2 z hz).1.1.1,bal_span p w (w.map Prod.fst) ?_ ?_⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact (ht.2 z hz).2
  · intro v hv
    have e : dot v w = 0 :=
      dot_zero fun z hz => hv _ (List.mem_map.mpr ⟨z,hz,rfl⟩)
    unfold balanced
    rw [e,mul_zero]
    apply dot_zero
    intro z hz
    simp only [nextV,hv _ (ht.2 z hz).1.1.2,hv _ (ht.2 z hz).1.2,mul_zero,add_zero]

theorem attain {p : Policy} {w : Mass} {g d : ℕ}
    (hp : legal p) (ht : flowTest p w) (hd : 0 < d)
    (he : dot (rate p) w * d = g * (10*total w)) :
    Feasible p.S (ratio g d) := by
  have hw := flow_sound ht
  have hpos : 0 < 10 * total w := Nat.mul_pos (by decide) hw.1
  exact ⟨p,w,hp,rfl,hw, le_antisymm ((ratio_le hpos hd).mpr he.le)
    ((ratio_le hd hpos).mpr he.ge)⟩
