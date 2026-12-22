import Volumes
import Laws

noncomputable section
namespace Ruin
open Finset
variable {d : ℕ} (K : Kernel d) (v : ℕ → ℝ)

def coeff (j : ℕ) : ℝ :=
  Nat.strongRecOn (motive := fun _ => ℝ) j fun i prev =>
    if hi : i < d then v i else
      (prev (i-d) (by have := K.pos; omega) -
        ∑ t ∈ range (i-1), K.q (i-d) (t+1) *
          prev (i-(t+1)) (by have := K.pos; omega)) / K.q (i-d) 0

theorem initial (i : ℕ) (hi : i < d) : coeff K v i = v i := by
  unfold coeff
  rw [Nat.strongRecOn_eq, dif_pos hi]

theorem recurrence : Harm K (coeff K v) := by
  intro n
  have hd := K.pos
  have h : coeff K v (n+d) =
      (coeff K v n - ∑ t ∈ range (n+d-1), K.q n (t+1) * coeff K v (n+d-(t+1))) /
        K.q n 0 := by
    unfold coeff
    rw [Nat.strongRecOn_eq, dif_neg (show ¬ n+d < d by omega)]
    simp only [Nat.add_sub_cancel]
  have e : n+d = n+d-1+1 := by omega
  conv_rhs =>
    arg 1
    rw [e]
  rw [sum_range_succ', Nat.sub_zero, h, mul_div_cancel₀ _ (K.top n).ne']
  ring

def v2 (a b : ℝ) (i : ℕ) := if i = 0 then a else b
def v3 (a b c : ℝ) (i : ℕ) := if i = 0 then a else if i = 1 then b else c
def v4 (a b c e : ℝ) (i : ℕ) :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else e

def detH (k : Kernel 2) := H (coeff k (v2 1 0)) (coeff k (v2 0 1))
def detB (k : Kernel 3) (a b : ℝ) :=
  B (coeff k (v3 1 0 (-1/b))) (coeff k (v3 0 1 (-a/b)))
def detC (k : Kernel 4) (a b c : ℝ) :=
  C (coeff k (v4 1 0 0 (-1/c))) (coeff k (v4 0 1 0 (-a/c))) (coeff k (v4 0 0 1 (-b/c)))

theorem fullH (k : Kernel 2) : Strong (detH k) := by
  apply buildStrong
  · simp [detH, H, initial, v2]
  · exact stepH (recurrence k _) (recurrence k _)

theorem fullB (k : Kernel 3) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    ∀ n, 1 ≤ detB k a b n ∧ detB k a b n ≤ detB k a b (n+1) := by
  have base : 1 ≤ detB k a b 0 := by
    simp [detB, B, initial, v3]
    field_simp
    linarith
  have step (n : ℕ) (hn : 1 ≤ detB k a b n) : detB k a b n ≤ detB k a b (n+1) := by
    apply stepB (recurrence k _) (recurrence k _) ha hb.le _ _ n (zero_le_one.trans hn)
    all_goals simp [Bal3, initial, v3]; field_simp; ring
  intro n
  have lb : 1 ≤ detB k a b n := by
    induction n with
    | zero => exact base
    | succ n ih => exact ih.trans (step n ih)
  exact ⟨lb, step _ lb⟩

theorem fullC (k : Kernel 4) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    Strong (fun n => -detC k a b c n) := by
  apply buildStrong
  · simp [detC, C, initial, v4]
    field_simp
    linarith
  · intro n s hs
    have st := stepC (recurrence k (v4 1 0 0 (-1/c))) (recurrence k (v4 0 1 0 (-a/c)))
      (recurrence k (v4 0 0 1 (-b/c))) ha hb hc.le
    unfold detC at hs ⊢
    have t := st (by simp [Bal4, initial, v4]; field_simp; ring)
      (by simp [Bal4, initial, v4]; field_simp; ring)
      (by simp [Bal4, initial, v4]; field_simp; ring) n (-s) (by linarith only [hs])
    linarith only [t]

end Ruin
