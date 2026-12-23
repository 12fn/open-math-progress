import LorenzFull.Core

namespace LorenzMean

/-- `B` is a valid block and its quadratic form expands to the polynomial `S`. -/
def Block.expands (B : Block) (S : P) : Bool :=
  B.ok && allZero (add (qf B.G B.F B.F) (smul (-1) S))

theorem Block.nonneg {B : Block} {S : P} (h : B.expands S = true) (X Y Z q : ℝ) :
    0 ≤ pev X Y Z q S := by
  simp only [Block.expands, Block.ok, Bool.and_eq_true] at h
  have e := pev_allZero X Y Z q h.2
  rw [pev_add, pev_smul, pev_qf X Y Z q B.G h.1.1 h.1.1] at e
  have p := quad_nonneg _ _ _ _ _ h.1.2 (B.F.map (pev X Y Z q)) (by simp)
  push_cast at e
  linarith

/-- The polynomial `S` with weight `c u^e v^f`. -/
structure Term where
  c : ℕ
  e : ℕ
  f : ℕ
  S : P

/-- Certificate for `a ≤ h q ≤ b` with expanded blocks. -/
structure SCert where
  a : ℕ
  b : ℕ
  h : ℕ
  K : ℕ
  V : P
  T : List Term

/-- The data of `C` without the blocks. -/
def SCert.base (C : SCert) : Cert := ⟨C.a, C.b, C.h, C.K, C.V, []⟩

def swt (C : SCert) (I : Term) : P := smul I.c (mul (ppow (uP C.base) I.e) (ppow (vP C.base) I.f))

def okT (C : SCert) (I : Term) : Bool :=
  okP I.S && okPow (uP C.base) I.e && okPow (vP C.base) I.f &&
    okP (ppow (uP C.base) I.e) && okP (ppow (vP C.base) I.f) && okP (swt C I)

def okTs (C : SCert) : List Term → Bool
  | [] => true
  | I :: l => okT C I && okTs C l

def srhs (C : SCert) : List Term → P
  | [] => []
  | I :: l => add (mul (swt C I) I.S) (srhs C l)

def SCert.check (C : SCert) : Bool :=
  okP (dX C.V) && okP (dY C.V) && okP (dZ C.V) && okTs C C.T && Nat.blt 0 C.K &&
    allZero (add (lhs C.base) (smul (-1) (srhs C C.T)))

/-- All expanded blocks are nonnegative. -/
def AllNonneg : List Term → Prop
  | [] => True
  | I :: l => (∀ X Y Z q : ℝ, 0 ≤ pev X Y Z q I.S) ∧ AllNonneg l

lemma srhs_nonneg (X Y Z q : ℝ) (C : SCert) {l : List Term} (h : okTs C l = true) (hn : AllNonneg l)
    (h1 : (C.a : ℝ) ≤ C.h * q) (h2 : (C.h : ℝ) * q ≤ C.b) : 0 ≤ pev X Y Z q (srhs C l) := by
  have hu : 0 ≤ pev X Y Z q (uP C.base) := by simp [uP, pev, mon, SCert.base]; linarith
  have hv : 0 ≤ pev X Y Z q (vP C.base) := by simp [vP, pev, mon, SCert.base]; linarith
  have ou : okP (uP C.base) = true := rfl
  have ov : okP (vP C.base) = true := rfl
  induction l with
  | nil => simp [srhs, pev]
  | cons I l ih =>
    simp only [okTs, okT, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨a1, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ := h
    rw [srhs, pev_add, pev_mul X Y Z q a7 a1]
    refine add_nonneg (mul_nonneg ?_ (hn.1 X Y Z q)) (ih a8 hn.2)
    rw [swt, pev_smul, pev_mul X Y Z q a5 a6, pev_ppow X Y Z q ou a3, pev_ppow X Y Z q ov a4]
    push_cast
    positivity

theorem SCert.sound (X Y Z q : ℝ) (C : SCert) (h : C.check = true) (hn : AllNonneg C.T)
    (h1 : (C.a : ℝ) ≤ C.h * q) (h2 : (C.h : ℝ) * q ≤ C.b) :
    pev X Y Z q (dX C.V) * (10 * (Y - X)) + pev X Y Z q (dY C.V) * ((q + 1) * X - Y - q * X * Z)
      + pev X Y Z q (dZ C.V) * (8 / 3 * (X * Y - Z)) ≤ C.K * q / 3 * (1 - X ^ 2 * Z) := by
  simp only [SCert.check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := h
  have e := pev_allZero X Y Z q a6
  have p := srhs_nonneg X Y Z q C a4 hn h1 h2
  have ox : okP vx = true := rfl
  have oy : okP vy = true := rfl
  have oz : okP vz = true := rfl
  have ex : pev X Y Z q vx = 30 * (Y - X) := by simp [vx, pev, mon]; ring
  have ey : pev X Y Z q vy = 3 * ((q + 1) * X - Y - q * X * Z) := by simp [vy, pev, mon]; ring
  have ez : pev X Y Z q vz = 8 * (X * Y - Z) := by simp [vz, pev, mon]; ring
  have ek : pev X Y Z q [(32768, (C.K : ℤ)), (33794, -(C.K : ℤ))] = C.K * q * (1 - X ^ 2 * Z) := by
    simp [pev, mon]; ring
  simp only [SCert.base] at e
  rw [pev_add, pev_smul, lhs, pev_add, pev_smul, pev_add, pev_add, pev_mul X Y Z q ox a1,
    pev_mul X Y Z q oy a2, pev_mul X Y Z q oz a3, ex, ey, ez, ek] at e
  push_cast at e
  linarith

/-- A checked certificate gives the sharp upper bound for `1 + a/h ≤ r ≤ 1 + b/h`. -/
theorem mean_le_of_scheck (C : SCert) (h : C.check = true) (hn : AllNonneg C.T) {r : ℝ} (hr : 1 < r)
    (h1 : (C.a : ℝ) ≤ C.h * (r - 1)) (h2 : (C.h : ℝ) * (r - 1) ≤ C.b) {x y z : ℝ → ℝ}
    (hs : IsLorenzSolution r x y z) : meanX2Z x z ≤ ((8 / 3 * (r - 1) ^ 2 : ℝ) : EReal) := by
  have hK : 0 < (C.K : ℝ) := by
    have := h
    simp only [SCert.check, Bool.and_eq_true, Nat.blt_eq] at this
    exact_mod_cast this.1.2
  have hq : 0 < r - 1 := by linarith
  exact hs.mean_le_of_certificate hr (fun X Y Z => pev X Y Z (r - 1) C.V)
    (fun X Y Z => pev X Y Z (r - 1) (dX C.V)) (fun X Y Z => pev X Y Z (r - 1) (dY C.V))
    (fun X Y Z => pev X Y Z (r - 1) (dZ C.V)) (C.K * (r - 1) / 3) (by positivity)
    (pev_continuous C.V (r - 1)) (pev_hasDerivAt C.V (r - 1))
    (fun X Y Z => C.sound X Y Z (r - 1) h hn h1 h2)

end LorenzMean
