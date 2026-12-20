import Mathlib

/-! Two-ended Bernoulli junctions, with arbitrary edge multiplicities. -/
noncomputable section
namespace Gasket
open Finset Real

def mix (p x y : ℝ) := (1-p)*x + p*y

lemma mix_mono {p x y z w : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (hx : x ≤ z) (hy : y ≤ w) : mix p x y ≤ mix p z w :=
  add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hq))
    (mul_le_mul_of_nonneg_left hy hp)

lemma mix_pos {p x y : ℝ} (hp : 0 < p) (hq : p < 1)
    (hx : 0 < x) (hy : 0 < y) : 0 < mix p x y :=
  add_pos (mul_pos (sub_pos.mpr hq) hx) (mul_pos hp hy)

lemma mix_exp {p : ℝ} (hp : 0 < p) (hq : p < 1) (x y : ℝ) :
    exp (mix p x y) ≤ mix p (exp x) (exp y) := by
  let z := mix p x y
  have step (v : ℝ) : exp z * (v - z + 1) ≤ exp v := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (v-z)) (exp_pos z).le
    rw [← Real.exp_add, add_sub_cancel] at h
    exact h
  refine le_trans ?_ (mix_mono hp.le hq.le (step x) (step y))
  dsimp [z, mix]
  exact le_of_eq (by ring)

lemma mix_cs {p : ℝ} (hp : 0 < p) (hq : p < 1) (a b c d : ℝ) :
    mix p (a*b) (c*d) ≤ √(mix p (a^2) (c^2)) * √(mix p (b^2) (d^2)) := by
  have hn : 0 ≤ mix p (a^2) (c^2) :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hq.le) (sq_nonneg _))
      (mul_nonneg hp.le (sq_nonneg _))
  rw [← Real.sqrt_mul hn]
  apply Real.le_sqrt_of_sq_le
  rw [← sub_nonneg]
  have h := mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hq.le)) (sq_nonneg (a*d-b*c))
  unfold mix
  linarith

/-- The binomial expectation with n trials. -/
def bin (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => mix p (bin p n f) (bin p n (fun k => f (k+1)))

lemma bin_pos {p : ℝ} (hp : 0 < p) (hq : p < 1) (n : ℕ)
    {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) : 0 < bin p n f := by
  induction n generalizing f with
  | zero => exact hf 0
  | succ n ih => exact mix_pos hp hq (ih hf) (ih fun k => hf _)

variable {α : Type} [DecidableEq α]
def deg : List (α × α) → α → ℕ
  | [], _ => 0
  | e :: es, i => if i = e.1 ∨ i = e.2 then deg es i + 1 else deg es i

def turn (e : α × α) (f : α → ℕ → ℝ) (i : α) (k : ℕ) :=
  if i = e.1 ∨ i = e.2 then f i (k+1) else f i k

variable [Fintype α]

/-- Expectation of the product of block factors, branching on each junction. -/
def avg (p : ℝ) : List (α × α) → (α → ℕ → ℝ) → ℝ
  | [], f => ∏ i, f i 0
  | e :: es, f => mix p (avg p es f) (avg p es (turn e f))

lemma lower {p : ℝ} (hp : 0 < p) (hq : p < 1) (es : List (α × α))
    (f : α → ℕ → ℝ) (hf : ∀ i k, 0 < f i k) :
    exp (∑ i, bin p (deg es i) (fun k => log (f i k))) ≤ avg p es f := by
  induction es generalizing f with
  | nil => simp [deg, bin, avg, Real.exp_sum, Real.exp_log (hf _ _)]
  | cons e es ih =>
    have hturn : ∀ i k, 0 < turn e f i k := by
      intro i k
      unfold turn
      split <;> apply hf
    rw [avg]
    refine le_trans ?_ (mix_mono hp.le hq.le (ih f hf) (ih _ hturn))
    refine le_trans (le_of_eq ?_) (mix_exp hp hq _ _)
    congr 1
    unfold mix
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i = e.1 ∨ i = e.2
    · simp [deg, h, bin, turn, mix]
    · simp [deg, h, turn]
      ring

lemma pairprod {a b : α} (hab : a ≠ b) (x : α → ℝ) :
    ∏ i, x i = x a * x b * ∏ i ∈ (univ.erase a).erase b, x i := by
  rw [mul_assoc, Finset.mul_prod_erase _ _ (show b ∈ univ.erase a by simp [hab.symm]),
    Finset.mul_prod_erase _ _ (mem_univ a)]

lemma mix_prod {p : ℝ} (hp : 0 < p) (hq : p < 1)
    {a b : α} (hab : a ≠ b) (x y : α → ℝ)
    (hn : ∀ i, 0 ≤ x i) (he : ∀ i, i ≠ a → i ≠ b → x i = y i) :
    mix p (∏ i, x i) (∏ i, y i) ≤ ∏ i, √(mix p (x i ^ 2) (y i ^ 2)) := by
  let s := (univ.erase a).erase b
  have eq (i : α) (hi : i ∈ s) : x i = y i := by
    simp [s] at hi
    exact he i hi.2 hi.1
  have yy : ∏ i ∈ s, y i = ∏ i ∈ s, x i := (prod_congr rfl eq).symm
  have zz : ∏ i ∈ s, √(mix p (x i ^ 2) (y i ^ 2)) = ∏ i ∈ s, x i := by
    apply prod_congr rfl
    intro i hi
    rw [← eq i hi, show mix p (x i ^ 2) (x i ^ 2) = x i ^ 2 by unfold mix; ring,
        sqrt_sq (hn i)]
  rw [pairprod hab x, pairprod hab y, pairprod hab (fun i => √(mix p (x i ^ 2) (y i ^ 2))),
      yy, zz]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mix_cs hp hq (x a) (x b) (y a) (y b)) (prod_nonneg (s := s) fun i _ => hn i))
  unfold mix
  ring

def normAt (p : ℝ) (es : List (α × α)) (f : α → ℕ → ℝ) (i : α) :=
  √(bin p (deg es i) (fun k => (f i k)^2))

lemma upper {p : ℝ} (hp : 0 < p) (hq : p < 1) (es : List (α × α))
    (he : ∀ e ∈ es, e.1 ≠ e.2) (f : α → ℕ → ℝ) (hf : ∀ i k, 0 < f i k) :
    avg p es f ≤ ∏ i, normAt p es f i := by
  induction es generalizing f with
  | nil => simp [avg, normAt, bin, deg, Real.sqrt_sq (hf _ _).le]
  | cons e es ih =>
    have hturn : ∀ i k, 0 < turn e f i k := by
      intro i k
      unfold turn
      split <;> apply hf
    have ht : ∀ e ∈ es, e.1 ≠ e.2 := fun u hu => he u (List.mem_cons_of_mem _ hu)
    rw [avg]
    refine le_trans (mix_mono hp.le hq.le (ih ht f hf) (ih ht _ hturn)) ?_
    have aux : ∀ i, i ≠ e.1 → i ≠ e.2 →
        normAt p es f i = normAt p es (turn e f) i := by
      intro i ha hb
      simp [normAt, turn, ha, hb]
    refine le_trans (mix_prod hp hq (he e (by simp)) _ _ (fun i => sqrt_nonneg _) aux)
      (le_of_eq ?_)
    apply prod_congr rfl
    intro i _
    have pos (g : α → ℕ → ℝ) (hg : ∀ i k, 0 < g i k) :
        (normAt p es g i)^2 = bin p (deg es i) (fun k => (g i k)^2) :=
      sq_sqrt (bin_pos hp hq _ (fun k => pow_pos (hg i k) 2)).le
    rw [pos _ hf, pos _ hturn]
    by_cases h : i = e.1 ∨ i = e.2
    · simp [normAt, turn, h, deg, bin]
    · simp [normAt, turn, h, deg, mix]
      congr 1
      ring

/-- Logarithmic two-sided bound for all regular junction lists. -/
theorem comparison {p : ℝ} (hp : 0 < p) (hq : p < 1)
    (es : List (α × α)) (he : ∀ e ∈ es, e.1 ≠ e.2)
    (N : ℕ) (hd : ∀ i, deg es i = N) (g : ℕ → ℝ) (hg : ∀ k, 0 < g k) :
    (Fintype.card α : ℝ) * bin p N (fun k => log (g k)) ≤
      log (avg p es (fun _ => g)) ∧
    log (avg p es (fun _ => g)) ≤ (Fintype.card α : ℝ) *
      (log (bin p N (fun k => (g k)^2))/2) := by
  have lo := lower hp hq es (fun _ => g) (fun _ => hg)
  have hi := upper hp hq es he (fun _ => g) (fun _ => hg)
  have pos := bin_pos hp hq N (fun k => pow_pos (hg k) 2)
  have h₁ := log_le_log (exp_pos _) lo
  have h₂ := log_le_log ((exp_pos _).trans_le lo) hi
  simp only [Real.log_exp, hd, sum_const, card_univ, nsmul_eq_mul] at h₁
  simp only [normAt, hd, prod_const, card_univ, Real.log_pow, Real.log_sqrt pos.le] at h₂
  exact ⟨h₁,h₂⟩

end Gasket
#print axioms Gasket.comparison
