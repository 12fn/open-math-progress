import Odds

open Finset Real
noncomputable section
namespace Gasket
variable {A : Type} [DecidableEq A] [Fintype A] {w : Weight A}
local notation "q" => (Fintype.card A : ℝ)

/-- Both sides of the conjecture, with the ratio left as a parameter. -/
def bound (m : ℕ) (w : Weight A) (r : ℝ) :=
  2 * log (w ∅) / q ^ (m+1) + log (1 + r^2) / q ^ m

omit [DecidableEq A] in
lemma bound_mono {m : ℕ} {v : Weight A} {r t : ℝ}
    (h : 0 < w ∅) (hw : w ∅ ≤ v ∅) (hr : 0 ≤ r) (hrt : r ≤ t) :
    bound m w r ≤ bound m v t := by
  unfold bound
  gcongr

lemma exact_step (hq : 1 < q) (m : ℕ) (h : Good w) (r : ℝ) :
    bound (m+1) (glue (A := A) (geom (w ∅) r)) r = bound m w r := by
  have hn : 0 < q := by linarith
  have hp := h.pos ∅
  rw [glue_geom]
  unfold bound geom
  rw [card_empty, pow_zero, mul_one, log_mul (by positivity) (by positivity), log_pow,
    log_pow, Nat.cast_choose_two, pow_succ _ (m+1), pow_succ]
  field_simp
  ring

lemma lower_step (hq : 1 < q) (m : ℕ) (h : Good w) (i : A) :
    bound m w (alpha w i) ≤ bound (m+1) (glue w) (alpha (glue w) i) := by
  have ha := alpha_pos h i
  have hp := h.pos ∅
  have hl : geom (w ∅) (alpha w i) ≤ w := fun s => (sandwich h i s).1
  rw [← exact_step hq m h (alpha w i)]
  refine bound_mono ?_ (glue_mono ?_ hl ∅) ha.le (alpha_step h i)
  · rw [glue_geom]
    unfold geom
    positivity
  · intro s
    change 0 ≤ w ∅ * alpha w i ^ s.card
    positivity

lemma upper_step (hq : 1 < q) (m : ℕ) (h : Good w) (i : A) :
    bound (m+1) (glue w) (zeta (glue w) i) ≤ bound m w (zeta w i) := by
  have hu : w ≤ geom (w ∅) (zeta w i) := fun s => (sandwich h i s).2
  rw [← exact_step hq m h (zeta w i)]
  exact bound_mono ((glue_good h).pos _) (glue_mono (fun s => (h.pos s).le) hu ∅)
    (zeta_pos (glue_good h) _).le (zeta_step h i)

def seq (v : Weight A) : ℕ → Weight A
  | 0 => v
  | n+1 => glue (seq v n)

lemma good_seq (h : Good w) (n : ℕ) : Good (seq w n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact glue_good ih

def lower (w : Weight A) (i : A) (n : ℕ) :=
  bound (n+1) (seq w n) (alpha (seq w n) i)
def upper (w : Weight A) (i : A) (n : ℕ) :=
  bound (n+1) (seq w n) (zeta (seq w n) i)

lemma nested (hq : 1 < q) (h : Good w) (i : A) :
    Monotone (lower w i) ∧ Antitone (upper w i) ∧ lower w i ≤ upper w i := by
  refine ⟨monotone_nat_of_le_succ fun n => ?_, antitone_nat_of_succ_le fun n => ?_, fun n => ?_⟩
  · exact lower_step hq (n+1) (good_seq h n) i
  · exact upper_step hq (n+1) (good_seq h n) i
  · have hg := good_seq h n
    exact bound_mono (hg.pos _) le_rfl (alpha_pos hg i).le (alpha_le_zeta hg i)

end Gasket
