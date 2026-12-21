import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators

/- Exact column elimination for a loaded two-rail network. -/
namespace Star
noncomputable section
structure Weight where
  r : ℕ → ℝ
  p : ℕ → ℝ

structure Pos (w : Weight) (n : ℕ) : Prop where
  start : 0 < w.r 0
  rung : ∀ i ≤ n, 0 ≤ w.r i
  rail : ∀ i < n, 0 < w.p i

structure Load where
  q : ℕ → ℝ
  z : ℕ → ℝ

structure Volt where
  x : ℕ → ℝ
  d : ℕ → ℝ

def top (v : Volt) (j : ℕ) := v.x j + v.d j
def bot (v : Volt) (j : ℕ) := v.x j - v.d j

def site (w : Weight) (b : Load) (v : Volt) (j : ℕ) :=
  2 * b.q j * v.x j + 2 * b.z j * v.d j - w.r j * (top v j - bot v j)^2

def score (w : Weight) (b : Load) (v : Volt) : ℕ → ℝ
  | 0 => site w b v 0
  | j+1 => score w b v j + site w b v (j+1) -
    w.p j * ((top v j - top v (j+1))^2 + (bot v j - bot v (j+1))^2)

structure Resp where
  Q : ℝ
  t : ℝ
  k : ℝ
  C : ℝ

def model (u : Resp) (x d : ℝ) := 2*u.Q*x + 2*u.t*d - 2*u.k*d^2 + u.C

def step (u : Resp) (q z r p : ℝ) : Resp :=
  ⟨u.Q + q, z+p*u.t/(p+u.k), 2*r + p*u.k/(p+u.k),
   u.C + u.Q^2/(2*p) + u.t^2/(2*(p+u.k))⟩

def reduce (w : Weight) (b : Load) : ℕ → Resp
  | 0 => ⟨b.q 0, b.z 0, 2*w.r 0, 0⟩
  | j+1 => step (reduce w b j) (b.q (j+1)) (b.z (j+1)) (w.r (j+1)) (w.p j)

variable {w : Weight} {n : ℕ}

lemma Pos.down (h : Pos w (n+1)) : Pos w n :=
  ⟨h.start, fun i hi => h.rung i (by omega), fun i hi => h.rail i (by omega)⟩

theorem positive (h : Pos w n) (b : Load) : 0 < (reduce w b n).k := by
  induction n with
  | zero =>
    have := h.start
    simp only [reduce]
    positivity
  | succ j ih =>
    have := ih h.down
    have := h.rung (j+1) le_rfl
    have := h.rail j (by omega)
    simp only [reduce, step]
    positivity

lemma score_congr (b : Load) (v u : Volt)
    (hx : ∀ i ≤ n, v.x i = u.x i) (hd : ∀ i ≤ n, v.d i = u.d i) :
    score w b v n = score w b u n := by
  induction n with
  | zero => simp only [score, site, top, bot, hx 0 le_rfl, hd 0 le_rfl]
  | succ j ih =>
    simp only [score, ih (fun i hi => hx i (by omega)) (fun i hi => hd i (by omega)),
      site, top, bot, hx j (by omega), hd j (by omega), hx (j+1) le_rfl, hd (j+1) le_rfl]

lemma square_step (u : Resp) (q z r p x d y e : ℝ) (hk : 0 < u.k) (hp : 0 < p) :
    model u y e + (2*q*x + 2*z*d - r*((x+d)-(x-d))^2) -
      p*(((y+e)-(x+d))^2+((y-e)-(x-d))^2) =
    model (step u q z r p) x d -
      2*p*(y-(x+u.Q/(2*p)))^2 -
      2*(p+u.k)*(e-(2*p*d+u.t)/(2*(p+u.k)))^2 := by
  have hk' : 0 < p+u.k := by positivity
  unfold model step
  dsimp
  field_simp
  ring

theorem arm_max (h : Pos w n) (b : Load) :
    (∀ v, score w b v n ≤ model (reduce w b n) (v.x n) (v.d n)) ∧
    (∀ x d, ∃ v, v.x n = x ∧ v.d n = d ∧ score w b v n = model (reduce w b n) x d) := by
  induction n with
  | zero =>
    constructor
    · intro v
      simp only [score, site, top, bot, reduce, model]
      exact le_of_eq (by ring)
    · intro x d
      refine ⟨⟨fun _ => x, fun _ => d⟩, rfl, rfl, ?_⟩
      simp only [score, site, top, bot, reduce, model]
      ring
  | succ j ih =>
    obtain ⟨upper,attain⟩ := ih h.down
    let a := reduce w b j
    let p := w.p j
    have hk : 0 < a.k := positive h.down b
    have hp : 0 < p := h.rail j (by omega)
    have eqn (v : Volt) :
        score w b v (j+1) = model (reduce w b (j+1)) (v.x (j+1)) (v.d (j+1)) -
         2*p*(v.x j-(v.x (j+1)+a.Q/(2*p)))^2 -
         2*(p+a.k)*(v.d j-(2*p*v.d (j+1)+a.t)/(2*(p+a.k)))^2 +
         (score w b v j - model a (v.x j) (v.d j)) := by
      rw [score, reduce, ← square_step _ _ _ _ _ _ _ _ _ hk hp]
      unfold site top bot
      ring
    constructor
    · intro v
      rw [eqn]
      exact add_le_of_nonpos_right (sub_nonpos.mpr (upper v)) |>.trans
        ((sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity)))
    · intro x d
      obtain ⟨u,ux,ud,hu⟩ := attain (x+a.Q/(2*p)) ((2*p*d+a.t)/(2*(p+a.k)))
      let v : Volt := ⟨fun i => if i ≤ j then u.x i else x,
                       fun i => if i ≤ j then u.d i else d⟩
      have sx : v.x (j+1) = x := by simp [v]
      have sd : v.d (j+1) = d := by simp [v]
      have sv : score w b v j = score w b u j :=
        score_congr b v u (fun i hi => if_pos hi) (fun i hi => if_pos hi)
      refine ⟨v, sx, sd, ?_⟩
      rw [eqn, sx, sd, sv, hu, show v.x j = u.x j from if_pos le_rfl,
          show v.d j = u.d j from if_pos le_rfl, ux, ud]
      simp [a]

end
end Star
