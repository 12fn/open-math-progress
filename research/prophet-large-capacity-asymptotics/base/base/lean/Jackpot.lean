import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Finite expectations in the highest-block reduction. All expectations involving
   R i are on the *unconditional* probability space with the original H. -/

namespace Prophet

variable {Ω I L : Type} [Fintype Ω] [Fintype I] [Fintype L]

def av (p f : Ω → ℝ) := ∑ w, p w * f w

lemma av_mono {p f g : Ω → ℝ} (hp : ∀ w, 0 ≤ p w)
    (h : ∀ w, f w ≤ g w) : av p f ≤ av p g :=
  Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (hp w)

lemma av_sub (p f g : Ω → ℝ) :
    av p (fun w => f w - g w) = av p f - av p g := by
  simp only [av, mul_sub, Finset.sum_sub_distrib]

lemma av_const {p : Ω → ℝ} (h : ∑ w, p w = 1) (a : ℝ) :
    av p (fun _ => a) = a := by
  unfold av
  rw [← Finset.sum_mul, h, one_mul]

lemma av_layers (l : I → ℝ) (z : I → L → ℝ) (d : L → ℝ) :
    av l (fun i => ∑ j, z i j * d j) =
    ∑ j, av l (fun i => z i j) * d j := by
  simp only [av, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

def cap (k h : ℕ) : ℝ := ↑(min k h)
def defic (p : Ω → ℝ) (k : ℕ) (H S : Ω → ℕ) :=
  av p (fun w => (k : ℝ) - cap k (H w + S w))

lemma cap_shift (k h r s : ℕ) (hr : r ≤ h) :
    cap k (h+s) - cap k (r+s) ≤ cap k h - cap k r := by
  rw [sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le]
  unfold cap
  norm_cast
  omega

lemma defic_change (k : ℕ) (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w)
    (H R S : Ω → ℕ) (hr : ∀ w, R w ≤ H w) :
    defic p k R S - defic p k H S ≤
      av p (fun w => cap k (H w)) - av p (fun w => cap k (R w)) := by
  unfold defic
  rw [← av_sub, ← av_sub]
  apply av_mono hp
  intro w
  linarith [cap_shift k (H w) (R w) (S w) (hr w)]

def hit (h : ℕ) : ℝ := if h = 0 then 0 else 1

lemma cap_pred (k h : ℕ) : cap k h - hit h ≤ cap k (h-1) := by
  by_cases hh : h = 0
  · simp [hh, hit]
  · rw [hit, if_neg hh, sub_le_iff_le_add]
    unfold cap
    norm_cast
    omega

-- The mixture identity need only be provided at the capped count.
lemma allowance (k : ℕ) (p : Ω → ℝ) (l : I → ℝ) (H : Ω → ℕ) (R : I → Ω → ℕ)
    (hp : ∀ w, 0 ≤ p w) (hl : ∑ i, l i = 1)
    (q A : ℝ) (hq : 0 < q) (hitq : av p (fun w => hit (H w)) = q)
    (high : av p (fun w => cap k (H w)) = q*A)
    (mix : q * av l (fun i => av p (fun w => cap k (R i w))) =
             av p (fun w => cap k (H w - 1))) :
    av l (fun i => av p (fun w => cap k (H w)) -
                 av p (fun w => cap k (R i w))) ≤ 1 - (1-q)*A := by
  have h := av_mono hp (fun w => cap_pred k (H w))
  rw [av_sub, high, hitq, ← mix, ← mul_sub_one] at h
  have h' := le_of_mul_le_mul_left h hq
  rw [av_sub, av_const hl, high]
  linarith

lemma layers {z : L → ℝ} {d e : L → ℝ} {u : ℝ}
    (hz : ∀ j, 0 ≤ z j) (hs : ∑ j, z j ≤ 1) (hu : 0 ≤ u)
    (h : ∀ j, e j - d j ≤ u) :
    (∑ j, z j * e j) - ∑ j, z j * d j ≤ u := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, z j * u := by
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (h j) (hz j)
    _ ≤ u := by
      rw [← Finset.sum_mul]
      simpa using mul_le_mul_of_nonneg_right hs hu

-- The layer indices L can be empty (one slot). The original drops are
-- written as their mixtures, as follows from the linear tie updates.
theorem jackpot (k : ℕ) (p : Ω → ℝ) (l : I → ℝ) (H : Ω → ℕ)
    (R : I → Ω → ℕ) (S : L → Ω → ℕ) (z : I → L → ℝ)
    (hp : ∀ w, 0 ≤ p w) (hl0 : ∀ i, 0 ≤ l i) (hl : ∑ i, l i = 1)
    (hr : ∀ i w, R i w ≤ H w)
    (hz : ∀ i j, 0 ≤ z i j) (hs : ∀ i, ∑ j, z i j ≤ 1)
    (q A : ℝ) (hq : 0 < q) (hitq : av p (fun w => hit (H w)) = q)
    (high : av p (fun w => cap k (H w)) = q*A)
    (mix : q * av l (fun i => av p (fun w => cap k (R i w))) =
             av p (fun w => cap k (H w - 1))) :
    (k : ℝ) + (1-q)*A - (∑ j, av l (fun i => z i j) * defic p k H (S j)) ≤
    av l (fun i => (k : ℝ) + 1 - ∑ j, z i j * defic p k (R i) (S j)) := by
  have bound := allowance k p l H R hp hl q A hq hitq high mix
  have paid : av l (fun i => (∑ j, z i j * defic p k (R i) (S j)) -
                   ∑ j, z i j * defic p k H (S j)) ≤ 1 - (1-q)*A := by
    refine le_trans (av_mono hl0 ?_) bound
    intro i
    apply layers (hz i) (hs i) _ (fun j => defic_change k p hp H (R i) (S j) (hr i))
    apply sub_nonneg.mpr
    apply av_mono hp
    intro w
    unfold cap
    exact_mod_cast min_le_min_left k (hr i w)
  rw [av_sub, av_layers l z (fun j => defic p k H (S j))] at paid
  rw [av_sub, av_const hl]
  linarith

-- If each comparison list satisfies a linear inequality, the mixture
-- satisfies it with any offline benchmark no larger than its mixture.
theorem transfer (l B D : I → ℝ) (hl : ∀ i, 0 ≤ l i) (P c : ℝ) (hc : 0 ≤ c)
    (hD : P ≤ av l D) (h : ∀ i, c * D i ≤ B i) : c * P ≤ av l B := by
  refine le_trans (mul_le_mul_of_nonneg_left hD hc) ?_
  unfold av
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h i) (hl i)

-- e i is the indicator of first success at i. Only independence
-- between that event and its own strict suffix is needed.
structure First (p : Ω → ℝ) (l : I → ℝ) (H : Ω → ℕ)
    (R : I → Ω → ℕ) (q : ℝ) where
  e : I → Ω → ℝ
  partition : ∀ w, ∑ i, e i w = hit (H w)
  tail : ∀ i w, e i w ≠ 0 → R i w = H w - 1
  weight : ∀ i, q * l i = av p (e i)
  indep : ∀ i (f : ℕ → ℝ),
    av p (e i) * av p (fun w => f (R i w)) =
    av p (fun w => e i w * f (R i w))

variable {p : Ω → ℝ} {l : I → ℝ} {H : Ω → ℕ} {R : I → Ω → ℕ} {q : ℝ}

theorem first_success (a : First p l H R q) (f : ℕ → ℝ) :
    q * av l (fun i => av p (fun w => f (R i w))) =
      av p (fun w => hit (H w) * f (H w - 1)) := by
  calc
    _ = ∑ i, av p (fun w => a.e i w * f (R i w)) := by
      rw [av, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc, a.weight, a.indep]
    _ = ∑ i, av p (fun w => a.e i w * f (H w - 1)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply congrArg (av p)
      funext w
      by_cases he : a.e i w = 0
      · simp [he]
      · rw [a.tail i w he]
    _ = _ := by
      unfold av
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      rw [← Finset.mul_sum, ← Finset.sum_mul, a.partition]

theorem first_cap (a : First p l H R q) (k : ℕ) :
    q * av l (fun i => av p (fun w => cap k (R i w))) =
      av p (fun w => cap k (H w - 1)) := by
  rw [first_success a (cap k)]
  apply congrArg (av p)
  funext w
  by_cases h : H w = 0 <;> simp [hit, h, cap]

-- Coordinates are one-based. A count x added to e_1 gives
-- entry r equal to the indicator r ≤ x+1.
theorem first_vector (a : First p l H R q) (hq : 0 < q) (r : ℕ) (hr : 1 ≤ r) :
    av p (fun w => if r ≤ H w then (1 : ℝ) else 0) / q =
    av l (fun i => av p (fun w => if r ≤ R i w + 1 then (1 : ℝ) else 0)) := by
  rw [div_eq_iff (ne_of_gt hq), mul_comm, first_success a (fun x =>
    if r ≤ x + 1 then (1 : ℝ) else 0)]
  apply congrArg (av p)
  funext w
  by_cases h : H w = 0
  · simp [hit, h, show ¬ r ≤ 0 by omega]
  · simp [hit, h, Nat.sub_add_cancel (show 1 ≤ H w by omega)]

def shiftIndex (j x r : ℕ) := if r ≤ j then r else max j (r-x)

theorem compose (j x y r : ℕ) :
    shiftIndex j y (shiftIndex j x r) = shiftIndex j (x+y) r := by
  unfold shiftIndex
  split_ifs <;> omega

-- Arbitrary lists of averaged shifts commute with a fixed mixture.
def run (a : ℕ → ℝ) : List (ℕ × (Ω → ℝ) × (Ω → ℕ)) → ℕ → ℝ
  | [] => a
  | (j,b,X)::xs => run (fun r => av b (fun w => a (shiftIndex j (X w) r))) xs

theorem mix_run (l : I → ℝ) (v : I → ℕ → ℝ)
    (blocks : List (ℕ × (Ω → ℝ) × (Ω → ℕ))) (r : ℕ) :
    run (fun s => av l (fun i => v i s)) blocks r =
      av l (fun i => run (v i) blocks r) := by
  induction blocks generalizing v with
  | nil => rfl
  | cons h xs ih =>
    obtain ⟨j,b,X⟩ := h
    let u (i : I) (s : ℕ) := av b (fun w => v i (shiftIndex j (X w) s))
    have step : (fun s => av b (fun w => av l (fun i => v i (shiftIndex j (X w) s)))) =
        fun s => av l (fun i => u i s) := by
      funext s
      simp only [u, av, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro w _
      ring
    simp only [run, step]
    exact ih u

end Prophet
#print axioms Prophet.first_cap
#print axioms Prophet.first_vector
#print axioms Prophet.compose
#print axioms Prophet.mix_run
#print axioms Prophet.jackpot
#print axioms Prophet.transfer
