/-!
Append to base/lean/Kernel.lean (see lean/run.sh).
Use the coefficients of u separately. h is an integer so the shift h-1 needs
no truncated subtraction. The matching count is zero outside its legal range.
-/
namespace Signed.Chromosomes
open MvPolynomial Finset

section Closing
variable {B C' : Type} [AddCommMonoid B] [AddCommMonoid C']

-- Choose a distinguished occurrence and close one chromosome.
def closeOne (F : List ℕ → B) : List ℕ → B
  | [] => 0
  | j::p => j • F ((j-1)::p) + closeOne (fun q => F (j::q)) p

lemma close_map (L : B →+ C') (F : List ℕ → B) (p : List ℕ) :
    L (closeOne F p) = closeOne (fun q => L (F q)) p := by
  induction p generalizing F with
  | nil => simp [closeOne]
  | cons j p ih =>
    rw [closeOne, map_add, map_nsmul, ih, closeOne]
end Closing

lemma close_congr (F G : List ℕ → ℤ) (p : List ℕ)
    (h : ∀ q : List ℕ, q.sum + 1 = p.sum → F q = G q) :
    closeOne F p = closeOne G p := by
  induction p generalizing F G with
  | nil => rfl
  | cons j p ih =>
    rw [closeOne, closeOne]
    congr 1
    · by_cases hj : j = 0
      · simp [hj]
      · rw [h _ (by simp only [List.sum_cons]; omega)]
    · apply ih
      intro q hq
      apply h
      simp only [List.sum_cons]
      omega

def delta : A →+ A := AddMonoidHom.mk' (flow 0) (by
  intro f g
  simp only [flow, map_add, mul_add]
  ring)

theorem delta_vals (p : List ℕ) : delta (vals p) = closeOne vals p := by
  change flow 0 (vals p) = _
  induction p with
  | nil => simp [vals, flow, closeOne]
  | cons j p ih =>
    have h : closeOne (fun q => vals (j::q)) p = R j * closeOne vals p :=
      (close_map (times (R j)) vals p).symm
    rw [closeOne, h, vals, flow_mul, ih, flow_R, zero_add, vals, nsmul_eq_mul, mul_assoc]

-- m is the number of contraction steps (input weight minus one).
def functional : ℕ → ℤ → A →+ ℤ
  | 0, h => if h = 1 then start else 0
  | m+1, h => (functional m h).comp T + (functional m (h-1)).comp delta

def listCount : ℕ → ℤ → List ℕ → ℤ
  | 0, h, p => if h = 1 then base p else 0
  | m+1, h, p => step (listCount m h) p + closeOne (listCount m (h-1)) p

theorem compression (m : ℕ) (h : ℤ) (p : List ℕ) :
    functional m h (vals p) = listCount m h p := by
  induction m generalizing h p with
  | zero =>
    by_cases h1 : h = 1 <;> simp [functional, listCount, h1, start_vals]
  | succ m ih =>
    change functional m h (T (vals p)) + functional m (h-1) (delta (vals p)) = _
    rw [T_vals, delta_vals, step_map, close_map, listCount]
    simp_rw [ih]

def shift {B : Type} [AddCommGroup B] (w : ℕ → ℕ → ℕ → B) (a b c : ℕ) : B :=
  a • w (a-1) b c + b • w a (b-1) c + c • w a b (c-1)

theorem delta_mon (a b c : ℕ) : delta (mon a b c) = shift mon a b c := by
  change flow 0 (mon a b c) = _
  simp only [flow, pow_zero, one_mul, mdx, mdy, mdz, shift, nsmul_eq_mul]

def weights : ℕ → ℤ → ℕ → ℕ → ℕ → ℤ
  | 0, h, a, b, c => if h = 1 then table 0 a b c else 0
  | m+1, h, a, b, c =>
    advance (weights m h) a b c + shift (weights m (h-1)) a b c

theorem compute (m : ℕ) (h : ℤ) (a b c : ℕ) :
    functional m h (mon a b c) = weights m h a b c := by
  induction m generalizing h a b c with
  | zero => by_cases h1 : h = 1 <;> simp [functional, weights, h1, start_mon]
  | succ m ih =>
    change functional m h (T (mon a b c)) + functional m (h-1) (delta (mon a b c)) = _
    rw [T_mon, delta_mon, weights]
    simp only [advance, shift, map_add, map_sub, map_nsmul, map_zsmul, map_sum, ih]

lemma expansion (m : ℕ) (h : ℤ) (p : List ℕ) (a b c : ℕ) :
    functional m h (mon a b c * vals p) = expand (weights m h) p a b c := by
  induction p generalizing a b c with
  | nil => rw [vals, mul_one, compute, expand]
  | cons j p ih =>
    have he : mon a b c * vals (j::p) =
        mon (a+j) b c * vals p + mon a (b+j) c * vals p -
        2 • (mon a b (c+j) * vals p) := by
      simp only [vals, R, mon, pow_add, nsmul_eq_mul]
      ring
    rw [he, map_sub, map_add, map_nsmul, ih, ih, ih, expand, nsmul_eq_mul]
    simp

/-- D h p is the coefficient of u^h in the auxiliary matching count.
The two hypotheses are the initial condition and the weighted contraction,
extended by zero on lists containing a zero. -/
theorem count_by_chromosomes (D : ℤ → List ℕ → ℤ)
    (init : ∀ (h : ℤ) (p : List ℕ), p.sum = 1 →
      (if h = 1 then base p else 0) = 2 * D h p)
    (contraction : ∀ (h : ℤ) (p : List ℕ), 1 < p.sum →
      step (D h) p + closeOne (D (h-1)) p = p.sum * D h p)
    (m : ℕ) (h : ℤ) (p : List ℕ) (weight : p.sum = m+1) :
    expand (weights m h) p 0 0 0 = 2 * (m+1).factorial * D h p := by
  rw [← expansion, show mon 0 0 0 = 1 by simp [mon], one_mul, compression]
  induction m generalizing h p with
  | zero => simpa [listCount] using init h p weight
  | succ m ih =>
    let L : ℤ →+ ℤ := AddMonoidHom.mk' (fun t => (2 * (m+1).factorial : ℤ) * t)
      (fun _ _ => mul_add _ _ _)
    have aux (i : ℤ) : ∀ q : List ℕ, q.sum + 1 = p.sum → listCount m i q = L (D i q) := by
      intro q hq
      exact ih i q (by omega)
    rw [listCount, step_congr _ _ _ (aux h), close_congr _ _ _ (aux (h-1)),
        ← step_map L (D h), ← close_map L (D (h-1)), ← map_add,
        contraction h p (by omega), weight]
    change (2 * (m+1).factorial : ℤ) * _ = _
    rw [Nat.factorial_succ (m+1)]
    push_cast
    ring

#print axioms delta_vals
#print axioms compression
#print axioms delta_mon
#print axioms compute
#print axioms count_by_chromosomes
end Signed.Chromosomes
