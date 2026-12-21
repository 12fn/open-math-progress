import Moment

noncomputable section
namespace Nine
set_option maxHeartbeats 800000

abbrev Table (K : Type) := ℕ → ℕ → K

def step {K : Type} [Semiring K] (p : K × K) (C : Table K) : Table K :=
  fun a b => p.1 * C (a+1) b + p.2 * C a (b+1)

def ev {K : Type} [Semiring K] (C : Table K) : List (K × K) → K
 | [] => C 0 0
 | p::l => ev (step p C) l

def unitP (p : ℂ × ℂ) := ‖p.1‖^2 + ‖p.2‖^2 = 1
def mag (p : ℂ × ℂ) : ℝ × ℝ := (‖p.1‖, ‖p.2‖)

private def wick : Table ℝ := fun a b => P a * P b

private def del (p : ℝ × ℝ) (C : Table ℝ) : Table ℝ :=
  fun a b => p.1 * a * C (a-1) b + p.2 * b * C a (b-1)

private lemma wick_step (p : ℝ × ℝ) : step p wick = del p wick := by
  funext a b
  cases a <;> cases b <;> simp only [step, wick, del, P, Nat.cast_succ, Nat.cast_zero,
    Nat.succ_sub_one, Nat.zero_sub] <;> ring

private lemma leibniz (p q : ℝ × ℝ) (C : Table ℝ) :
    step q (del p C) = fun a b => (p.1*q.1 + p.2*q.2) * C a b + del p (step q C) a b := by
  funext a b
  cases a <;> cases b <;> simp [step, del] <;> ring

private lemma lin_ev (r : ℝ) (C D : Table ℝ) (l : List (ℝ × ℝ)) :
    ev (fun a b => r * C a b + D a b) l = r * ev C l + ev D l := by
  induction l generalizing C D with
  | nil => rfl
  | cons p l ih =>
    simp only [ev]
    rw [← ih]
    congr 1
    funext a b
    simp only [step]
    ring

private lemma dot_le (p q : ℂ × ℂ) (hp : unitP p) (hq : unitP q) :
    (mag p).1*(mag q).1 + (mag p).2*(mag q).2 ≤ 1 := by
  unfold unitP at *
  simp only [mag]
  nlinarith [sq_nonneg (‖p.1‖ - ‖q.1‖), sq_nonneg (‖p.2‖ - ‖q.2‖)]

private lemma derivative_bound (p : ℂ × ℂ) (hp : unitP p) (C : Table ℝ)
    (l : List (ℂ × ℂ)) (hl : ∀ q ∈ l, unitP q) (B : ℝ) (hb : 0 ≤ B)
    (h : ∀ m : List (ℂ × ℂ), m.length+1 = l.length → (∀ q ∈ m, unitP q) →
      ev C (m.map mag) ≤ B) :
    ev (del (mag p) C) (l.map mag) ≤ l.length * B := by
  induction l generalizing C with
  | nil => simp [del, ev]
  | cons q l ih =>
    simp only [List.forall_mem_cons] at hl
    rw [List.map_cons, ev, leibniz, lin_ev, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_mul _ _ B, one_mul, add_comm ((l.length : ℝ)*B)]
    apply add_le_add
    · have hpq : 0 ≤ (mag p).1*(mag q).1 + (mag p).2*(mag q).2 := by
        simp only [mag]; positivity
      exact (mul_le_mul_of_nonneg_left (h l rfl hl.2) hpq).trans
        (mul_le_of_le_one_left hb (dot_le p q hp hl.1))
    · apply ih (step (mag q) C) hl.2
      intro m hm hu
      exact h (q::m) (by simp [hm]) (List.forall_mem_cons.mpr ⟨hl.1,hu⟩)

private lemma match_bound (l : List (ℂ × ℂ)) (hl : ∀ q ∈ l, unitP q)
    (n : ℕ) (hn : l.length = 2*n) : ev wick (l.map mag) ≤ P (2*n) := by
  induction n generalizing l with
  | zero =>
    simp at hn
    simp [hn, ev, wick, P]
  | succ n ih =>
    cases l with
    | nil => simp at hn
    | cons p l =>
      simp only [List.forall_mem_cons] at hl
      simp only [List.length_cons, Nat.mul_succ] at hn
      have he : l.length = 2*n+1 := by omega
      rw [List.map_cons, ev, wick_step, Nat.mul_succ, P]
      have e := derivative_bound p hl.1 wick l hl.2 (P (2*n)) (P_even n).le
        (fun m hm hu => ih m hu (by omega))
      rwa [he, Nat.cast_add, Nat.cast_one] at e

private lemma ev_bound (C : Table ℂ) (D : Table ℝ) (l : List (ℂ × ℂ))
    (h : ∀ a b : ℕ, a + b = l.length → ‖C a b‖ ≤ D a b) :
    ‖ev C l‖ ≤ ev D (l.map mag) := by
  induction l generalizing C D with
  | nil => exact h 0 0 rfl
  | cons p l ih =>
    apply ih (step p C) (step (mag p) D)
    intro a b hab
    simp only [step, mag]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    simp only [List.length_cons] at h
    exact add_le_add (mul_le_mul_of_nonneg_left (h _ _ (by omega)) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (h _ _ (by omega)) (norm_nonneg _))

theorem comparison (C : Table ℂ) (l : List (ℂ × ℂ)) (hl : ∀ q ∈ l, unitP q)
    (n : ℕ) (hn : l.length = 2*n) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ a b : ℕ, a + b = 2*n → P (2*n) * ‖C a b‖ ≤ M * (P a * P b)) :
    ‖ev C l‖ ≤ M := by
  let D : Table ℝ := fun a b => (M / P (2*n)) * wick a b
  have hp := P_even n
  refine (ev_bound C D l ?_).trans ?_
  · intro a b hab
    rw [hn] at hab
    simp only [D, wick, div_mul_eq_mul_div]
    exact (le_div_iff₀ hp).mpr (by rw [mul_comm]; exact h a b hab)
  · have hz (t : List (ℝ × ℝ)) : ev (fun _ _ => (0:ℝ)) t = 0 := by
      induction t with
      | nil => rfl
      | cons p t ih => rw [ev, show step p (fun _ _ => 0) = (fun _ _ => 0) by funext a b; simp [step], ih]
    have he := lin_ev (M / P (2*n)) wick (fun _ _ => 0) (l.map mag)
    simp only [hz, add_zero] at he
    unfold D
    rw [he]
    exact (mul_le_mul_of_nonneg_left (match_bound l hl n hn) (div_nonneg hM hp.le)).trans_eq
      (div_mul_cancel₀ _ hp.ne')
end Nine
