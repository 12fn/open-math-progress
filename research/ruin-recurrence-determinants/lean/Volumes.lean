import Window
namespace Ruin

def H (x y : ℕ → ℝ) (n : ℕ) := x n * y (n+1) - y n * x (n+1)
def B (x y : ℕ → ℝ) (n : ℕ) :=
  (x (n+1)-x n)*(y (n+2)-y n) - (y (n+1)-y n)*(x (n+2)-x n)
def C (x y z : ℕ → ℝ) (n : ℕ) :=
  (x (n+1)-x n)*((y (n+2)-y n)*(z (n+3)-z n)-(z (n+2)-z n)*(y (n+3)-y n))
  - (y (n+1)-y n)*((x (n+2)-x n)*(z (n+3)-z n)-(z (n+2)-z n)*(x (n+3)-x n))
  + (z (n+1)-z n)*((x (n+2)-x n)*(y (n+3)-y n)-(y (n+2)-y n)*(x (n+3)-x n))

variable {x y z : ℕ → ℝ}

theorem stepH {K : Kernel 2} (hx : Harm K x) (hy : Harm K y) (n : ℕ) (s : ℝ)
    (hs : 0 ≤ s * H x y n) : s * H x y n ≤ (-s) * H x y (n+1) := by
  have h := ((hx.scale (s*y (n+1))).add (hy.scale (-s*x (n+1))))
  have t := advance h n (.inr (by unfold H at hs; linarith)) (by
    intro i hi hj
    have e : i = n+1 := by omega
    rw [e]; unfold H at hs; linarith)
  unfold H
  linarith

-- The two balance laws, imposed separately on each column.
def Bal3 (a b : ℝ) (x : ℕ → ℝ) := x 0 + a*x 1 + b*x 2 = 0
def Bal4 (a b c : ℝ) (x : ℕ → ℝ) := x 0 + a*x 1 + b*x 2 + c*x 3 = 0

variable {a b c : ℝ}

theorem anchored3 (ha : 0 ≤ a) (hb : 0 ≤ b) (u : Bal3 a b x) (v : Bal3 a b y)
    (p q : ℝ) : Anchored 3 (fun i => p*x i + q*y i) := by
  intro M h
  by_contra! hn
  unfold Bal3 at u v
  have h1 := mul_nonpos_of_nonneg_of_nonpos ha ((h 1 (by decide)).trans hn.le)
  have h2 := mul_nonpos_of_nonneg_of_nonpos hb ((h 2 (by decide)).trans hn.le)
  linarith [congrArg (p * ·) u, congrArg (q * ·) v, h 0 (by decide)]

theorem anchored4 (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (u : Bal4 a b c x) (v : Bal4 a b c y) (w : Bal4 a b c z)
    (p q r : ℝ) : Anchored 4 (fun i => p*x i + q*y i + r*z i) := by
  intro M h
  by_contra! hn
  unfold Bal4 at u v w
  have h1 := mul_nonpos_of_nonneg_of_nonpos ha ((h 1 (by decide)).trans hn.le)
  have h2 := mul_nonpos_of_nonneg_of_nonpos hb ((h 2 (by decide)).trans hn.le)
  have h3 := mul_nonpos_of_nonneg_of_nonpos hc ((h 3 (by decide)).trans hn.le)
  linarith [congrArg (p * ·) u, congrArg (q * ·) v, congrArg (r * ·) w, h 0 (by decide)]

theorem stepB {K : Kernel 3} (hx : Harm K x) (hy : Harm K y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (u : Bal3 a b x) (v : Bal3 a b y)
    (n : ℕ) (hs : 0 ≤ B x y n) : B x y n ≤ B x y (n+1) := by
  let p := y (n+1) - y (n+2)
  let q := x (n+2) - x (n+1)
  have h := (hx.scale p).add (hy.scale q)
  have t := advance h n (.inl (anchored3 ha hb u v p q)) (by
    intro i hi hj
    have e : i = n+1 ∨ i = n+2 := by omega
    unfold B at hs
    rcases e with e|e <;> rw [e] <;> unfold p q <;> linarith)
  unfold p q at t
  unfold B
  linarith

set_option maxHeartbeats 900000 in
theorem stepC {K : Kernel 4} (hx : Harm K x) (hy : Harm K y) (hz : Harm K z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (u : Bal4 a b c x) (v : Bal4 a b c y) (w : Bal4 a b c z)
    (n : ℕ) (s : ℝ) (hs : 0 ≤ s * C x y z n) :
    s * C x y z n ≤ (-s) * C x y z (n+1) := by
  let cross := fun (f g : ℕ → ℝ) =>
    -s*((f (n+2)-f (n+1))*(g (n+3)-g (n+1)) - (g (n+2)-g (n+1))*(f (n+3)-f (n+1)))
  have h := ((hx.scale (cross y z)).add (hy.scale (cross z x))).add (hz.scale (cross x y))
  have t := advance h n (.inl (anchored4 ha hb hc u v w _ _ _)) (by
    intro i hi hj
    have e : i = n+1 ∨ i = n+2 ∨ i = n+3 := by omega
    unfold C at hs
    rcases e with e|e|e <;> rw [e] <;> unfold cross <;> linarith only [hs])
  unfold cross at t
  unfold C
  linarith only [t]

def Alternates (D : ℕ → ℝ) : Prop :=
  ∀ n, 1 ≤ D (2*n) ∧ D (2*n) ≤ D (2*n+2) ∧
    D (2*n+3) ≤ D (2*n+1) ∧ D (2*n+1) ≤ -1

def Strong (D : ℕ → ℝ) : Prop :=
  ∀ n, 1 ≤ (-1 : ℝ)^n * D n ∧ (-1 : ℝ)^n * D n ≤ (-1 : ℝ)^(n+1) * D (n+1)

theorem buildStrong (D : ℕ → ℝ) (h : 1 ≤ D 0)
    (step : ∀ n s, 0 ≤ s * D n → s * D n ≤ (-s) * D (n+1)) : Strong D := by
  intro n
  have next (i : ℕ) (e : 1 ≤ (-1 : ℝ)^i * D i) :
      (-1 : ℝ)^i * D i ≤ (-1 : ℝ)^(i+1) * D (i+1) := by
    rw [pow_succ, mul_neg_one]
    exact step _ _ (zero_le_one.trans e)
  have base : 1 ≤ (-1 : ℝ)^n * D n := by
    induction n with
    | zero => simpa using h
    | succ n ih => exact ih.trans (next n ih)
  exact ⟨base, next _ base⟩

theorem Strong.parity {D : ℕ → ℝ} (h : Strong D) : Alternates D := by
  intro n
  have a := h (2*n)
  have b := h (2*n+1)
  have c := h (2*n+2)
  simp only [pow_succ, pow_mul, pow_zero, neg_neg, one_pow, one_mul, mul_neg_one, neg_mul] at a b c
  refine ⟨a.1, ?_, ?_, ?_⟩ <;> linarith
end Ruin
