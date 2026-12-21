import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/- Analytic parts of the strip proof. See faithfulness.md for the interface
   with the colouring counts and external certificates. -/
open Matrix Finset Filter Topology Real
namespace Slab
noncomputable section
variable {ι : Type} [Fintype ι]

def mass (v : ι → ℝ) := v ⬝ᵥ v

theorem cs (u v : ι → ℝ) : (u ⬝ᵥ v)^2 ≤ mass u * mass v := by
  simpa only [mass, dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ u v

variable [DecidableEq ι]

def moment (T : Matrix ι ι ℝ) (v : ι → ℝ) (k : ℕ) :=
  mass ((T^k) *ᵥ v)

theorem log_convex (T : Matrix ι ι ℝ) (hT : Tᵀ = T) (v : ι → ℝ)
    (pos : ∀ k, 0 < moment T v k) (k : ℕ) :
    log (moment T v (k+1)) - log (moment T v k) ≤
      log (moment T v (k+2)) - log (moment T v (k+1)) := by
  have h : moment T v (k+1)^2 ≤ moment T v k * moment T v (k+2) := by
    have aux (u : ι → ℝ) : mass (T *ᵥ u) ^ 2 ≤ mass u * mass (T *ᵥ (T *ᵥ u)) := by
      have c := cs u (T *ᵥ (T *ᵥ u))
      rw [dotProduct_mulVec, ← mulVec_transpose, hT] at c
      exact c
    simp only [moment, pow_succ' T, ← mulVec_mulVec]
    exact aux _
  have q := log_le_log (pow_pos (pos (k+1)) 2) h
  rw [log_pow, log_mul (pos k).ne' (pos (k+2)).ne'] at q
  norm_num at q
  linarith

theorem slope (f : ℕ → ℝ) (h : ∀ k, f (k+1) - f k ≤ f (k+2) - f (k+1))
    (L : ℝ) (lim : Tendsto (fun k : ℕ => f k / k) atTop (𝓝 L))
    (m : ℕ) : f (m+1) - f m ≤ L := by
  let d := f (m+1) - f m
  have mono : Monotone (fun k => f (k+1) - f k) := monotone_nat_of_le_succ h
  have line : ∀ k ≥ m, f m - m*d + (k : ℝ)*d ≤ f k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => linarith
    | succ k hk ih =>
      have t : d ≤ f (k+1) - f k := mono hk
      push_cast
      linarith
  have hn : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun k : ℕ => (f m - m*d) / (k : ℝ) + d) atTop (𝓝 d) := by
    simpa using ((tendsto_const_nhds (x := f m - m*d)).div_atTop hn).add
      (tendsto_const_nhds (x := d))
  apply le_of_tendsto_of_tendsto ht lim
  filter_upwards [eventually_ge_atTop m, eventually_gt_atTop 0] with k hk hk'
  have kp : 0 < (k : ℝ) := by positivity
  change (f m - m*d) / (k : ℝ) + d ≤ f k / (k : ℝ)
  field_simp
  linarith [line k hk]

theorem moment_bound (T : Matrix ι ι ℝ) (hT : Tᵀ = T) (v : ι → ℝ)
    (pos : ∀ k, 0 < moment T v k) (L : ℝ)
    (lim : Tendsto (fun k : ℕ => log (moment T v k) / k) atTop (𝓝 (2*L)))
    (m : ℕ) : log (moment T v (m+1)) - log (moment T v m) ≤ 2*L :=
  slope _ (log_convex T hT v pos) _ lim m

-- A Rayleigh test at width nine, via the strip's own long direction.
theorem rayleigh (T : Matrix ι ι ℝ) (hT : Tᵀ = T) (v : ι → ℝ)
    (pos : ∀ k, 0 < moment T v k) (L : ℝ)
    (lim : Tendsto (fun k : ℕ => log (moment T v k) / k) atTop (𝓝 (2*L)))
    (a : ℝ) (ha : 0 < a) (hit : a * mass v ≤ v ⬝ᵥ (T *ᵥ v)) : log a ≤ L := by
  have hm := moment_bound T hT v pos L lim 0
  have hp := pos 0
  simp only [moment, Nat.zero_add, pow_zero, one_mulVec, pow_one] at hm hp
  have c := (pow_le_pow_left₀ (mul_pos ha hp).le hit 2).trans (cs v (T *ᵥ v))
  have l := log_le_log (pow_pos (mul_pos ha hp) 2) c
  have hq := pos 1
  simp only [moment, pow_one] at hq
  rw [log_pow, log_mul ha.ne' hp.ne', log_mul hp.ne' hq.ne'] at l
  norm_num at l
  linarith

-- For the diagonal cut. Seven steps give a rectangular factor of R^7.
theorem gram_factor (B : Matrix ι ι ℝ) :
    let R := B * Bᵀ
    let C := R^3 * B
    C * Cᵀ = R^7 := by
  dsimp
  rw [transpose_mul, transpose_pow, transpose_mul, transpose_transpose,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ B, ← pow_succ, ← pow_add]

omit [DecidableEq ι] in
theorem trace_bound (C : Matrix ι ι ℝ) (v : ι → ℝ) (hp : 0 < mass v)
    (a : ℝ) (hv : (C * Cᵀ) *ᵥ v = a • v) : a ≤ trace (C * Cᵀ) := by
  have e : mass (Cᵀ *ᵥ v) = a * mass v := by
    rw [← mulVec_mulVec] at hv
    calc
      _ = v ⬝ᵥ (C *ᵥ (Cᵀ *ᵥ v)) := by
        rw [dotProduct_mulVec, ← mulVec_transpose]; rfl
      _ = _ := by rw [hv, dotProduct_smul]; rfl
  rw [← mul_le_mul_iff_left₀ hp, ← e]
  rw [trace_mul_comm, trace, sum_mul]
  simp only [mass, dotProduct, mulVec, diag_apply, Matrix.mul_apply, transpose_apply]
  apply sum_le_sum
  intro i _
  simpa only [sq] using sum_mul_sq_le_sq_mul_sq univ (fun j => C j i) v

theorem diagonal_trace (B : Matrix ι ι ℝ) (v : ι → ℝ) (hp : 0 < mass v)
    (a : ℝ) (hv : (B * Bᵀ) *ᵥ v = a • v) : a^7 ≤ trace ((B * Bᵀ)^7) := by
  have h (k : ℕ) : ((B * Bᵀ)^k) *ᵥ v = (a^k) • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hv, smul_smul, pow_succ]
  have g := gram_factor B
  dsimp at g
  rw [← g]
  apply trace_bound _ v hp
  rw [g, h]


-- Iterate the supersolution, allowing either orientation of a diagonal.
omit [DecidableEq ι] in
theorem pass (D : Matrix ι ι ℝ) (x v : ι → ℝ) (b c : ℝ)
    (hD : ∀ i j, 0 ≤ D i j) (hc : 0 ≤ c)
    (test : ∀ i, (D *ᵥ v) i ≤ b * v i) (hx : ∀ i, x i ≤ c * v i) (i : ι) :
    (D *ᵥ x) i ≤ (c*b) * v i := by
  calc
    _ ≤ ∑ j, D i j * (c * v j) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx j) (hD i j)
    _ = c * (D *ᵥ v) i := by
      simp only [mulVec, dotProduct, mul_sum]
      apply sum_congr rfl
      intros
      ring
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (test i) hc

theorem alternating (D : Matrix ι ι ℝ) (v : ι → ℝ) (b : ℝ)
    (hD : ∀ i j, 0 ≤ D i j) (hb : 1 ≤ b) (hv : ∀ i, 1 ≤ v i)
    (t : ∀ i, (D *ᵥ v) i ≤ b * v i) (u : ∀ i, (Dᵀ *ᵥ v) i ≤ b * v i) (n : ℕ) :
    (∑ i, (((D * Dᵀ)^n * D) *ᵥ 1) i) ≤ b^(2*(n+1)) * ∑ i, v i := by
  have hn : 0 ≤ b := by linarith
  have h (k : ℕ) : ∀ i, (((D * Dᵀ)^k * D) *ᵥ 1) i ≤ b^(2*k+1) * v i := by
    induction k with
    | zero =>
      simpa using pass D 1 v b 1 hD zero_le_one t (by simpa)
    | succ k ih =>
      have ht : ∀ i j, 0 ≤ Dᵀ i j := fun i j => hD j i
      have r := pass Dᵀ _ v b _ ht (pow_nonneg hn _) u ih
      have s := pass D _ v b _ hD (mul_nonneg (pow_nonneg hn _) hn) t r
      rw [pow_succ', Matrix.mul_assoc, show 2*(k+1)+1 = 2*k+1+1+1 by omega,
          pow_succ b, pow_succ b (2*k+1), ← mulVec_mulVec, ← mulVec_mulVec]
      exact s
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  exact (h n i).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hb (by omega)) (zero_le_one.trans (hv i)))

-- A prefactor independent of n has no contribution to the limit.
theorem drop_constant (x y K : ℝ)
    (ineq : ∀ n : ℕ, (n+1 : ℝ)*x ≤ (n+1 : ℝ)*y + K) : x ≤ y := by
  have lim : Tendsto (fun n : ℕ => y + K * (1 / ((n : ℝ)+1))) atTop (𝓝 y) := by
    simpa using (tendsto_const_nhds (x := y)).add
      ((tendsto_const_nhds (x := K)).mul tendsto_one_div_add_atTop_nhds_zero_nat)
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds (x := x)) lim
  apply Eventually.of_forall
  intro n
  change x ≤ y + K * (1 / ((n : ℝ)+1))
  field_simp
  linarith [ineq n]

variable {J : ℕ → Type} [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)]

theorem diagonal_upper (D : Matrix ι ι ℝ) (v : ι → ℝ) (b W : ℝ)
    (hD : ∀ i j, 0 ≤ D i j) (hb : 1 ≤ b) (hv : ∀ i, 1 ≤ v i)
    (vp : 0 < ∑ i, v i) (wp : 0 < W)
    (t : ∀ i, (D *ᵥ v) i ≤ b * v i) (u : ∀ i, (Dᵀ *ᵥ v) i ≤ b * v i)
    (B : ∀ n, Matrix (J n) (J n) ℝ) (x : ∀ n, J n → ℝ) (a : ℕ → ℝ)
    (xp : ∀ n, 0 < mass (x n))
    (eig : ∀ n, (B n * (B n)ᵀ) *ᵥ x n = a n • x n)
    (tile : ∀ n, W^(6*(n+1)) ≤ a n)
    (cut : ∀ n, trace ((B n * (B n)ᵀ)^7) = ∑ i, (((D * Dᵀ)^n * D) *ᵥ 1) i) :
    21 * log W ≤ log b := by
  have bp : 0 < b := by linarith
  apply drop_constant _ _ (log (∑ i, v i) / 2)
  intro n
  have h := diagonal_trace (B n) (x n) (xp n) (a n) (eig n)
  rw [cut n] at h
  have z := (pow_le_pow_left₀ (pow_pos wp _).le (tile n) 7).trans
    (h.trans (alternating D v b hD hb hv t u n))
  have l := log_le_log (pow_pos (pow_pos wp _) 7) z
  rw [log_pow, log_pow, log_mul (pow_pos bp _).ne' vp.ne', log_pow] at l
  push_cast at l
  linarith

omit [DecidableEq ι] [Fintype ι] in
theorem strip_lower (T : ∀ n, Matrix (J n) (J n) ℝ) (v : ∀ n, J n → ℝ)
    (sym : ∀ n, (T n)ᵀ = T n)
    (pos : ∀ n k, 0 < moment (T n) (v n) k) (L : ℕ → ℝ) (W r s : ℝ)
    (along : ∀ n, Tendsto (fun k : ℕ => log (moment (T n) (v n) k) / k)
      atTop (𝓝 (2*L n)))
    (slab : Tendsto (fun n : ℕ => L n / n) atTop (𝓝 (3 * log W)))
    (small : Tendsto (fun n : ℕ => log (moment (T n) (v n) 3) / n) atTop (𝓝 r))
    (large : Tendsto (fun n : ℕ => log (moment (T n) (v n) 4) / n) atTop (𝓝 s)) :
    s - r ≤ 6 * log W := by
  have h : s - r ≤ 2 * (3*log W) := by
    apply le_of_tendsto_of_tendsto (large.sub small) ((tendsto_const_nhds (x := (2:ℝ))).mul slab)
    apply Eventually.of_forall
    intro n
    simp only [← sub_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (moment_bound _ (sym n) _ (pos n) _ (along n) 3) (by positivity)
  linarith

end
end Slab

namespace Slab
noncomputable section
variable {ι : Type} [Fintype ι]

-- A left eigenvector can be any nonnegative Perron vector.
theorem positive_test (T : Matrix ι ι ℝ) (p v : ι → ℝ) (a lo hi : ℝ)
    (hp : ∀ i, 0 ≤ p i) (pv : 0 < p ⬝ᵥ v) (eig : p ᵥ* T = a • p)
    (h : ∀ i, lo * v i ≤ (T *ᵥ v) i ∧ (T *ᵥ v) i ≤ hi * v i) :
    lo ≤ a ∧ a ≤ hi := by
  have eq : p ⬝ᵥ (T *ᵥ v) = a * (p ⬝ᵥ v) := by
    rw [dotProduct_mulVec, eig, smul_dotProduct]; rfl
  have f (b : ℝ) : b * (p ⬝ᵥ v) = ∑ i, p i * (b * v i) := by
    simp only [dotProduct, mul_sum]
    apply sum_congr rfl
    intros
    ring
  constructor
  · rw [← mul_le_mul_iff_left₀ pv, ← eq, f]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).1 (hp i)
  · rw [← mul_le_mul_iff_left₀ pv, ← eq, f]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).2 (hp i)

-- Exact last pair of reduced moments.
theorem last_pair :
    54271688 * 901158896592291262987 < (48907414564311747903654468222 : ℕ) := by
  decide +kernel

theorem enclosure (W r s : ℝ) (wp : 0 < W)
    (small : r ≤ log (164161523 / 100))
    (large : log 54271688 ≤ s)
    (lower : s - r ≤ 6 * log W)
    (upper : 21 * log W ≤ log (2130504 / 10)) :
    17915007 / 10000000 < W ∧ W < 17936482 / 10000000 := by
  have h₁ : ((17915007 / 10000000 : ℝ)^6) * (164161523 / 100) < 54271688 := by
    norm_num
  have h₂ : (2130504 / 10 : ℝ) < (17936482 / 10000000)^21 := by norm_num
  have u := (log_lt_log_iff (by positivity) (by positivity)).mpr h₁
  have v := (log_lt_log_iff (by positivity) (by positivity)).mpr h₂
  rw [log_mul (by positivity) (by positivity), log_pow] at u
  rw [log_pow] at v
  push_cast at u v
  constructor
  · apply (log_lt_log_iff (by positivity) wp).mp
    linarith
  · apply (log_lt_log_iff wp (by positivity)).mp
    linarith

theorem old_bound (Wold L : ℝ) (eq : 11 * Wold^3 = L)
    (a : 6250529247 / 100000000 ≤ L) (b : L ≤ 6250529249 / 100000000) :
    17844650 / 10000000 < Wold ∧ Wold < 17844651 / 10000000 := by
  constructor
  · by_contra! h
    have e := (Odd.strictMono_pow (show Odd 3 by decide)).monotone h
    linarith
  · by_contra! h
    have e := (Odd.strictMono_pow (show Odd 3 by decide)).monotone h
    linarith

end
-- Ordered proper triangle colourings. Normalized first tile is 012.
abbrev Tile := Fin 4 × Fin 4 × Fin 4
def valid (t : Tile) : Bool :=
  t.1 != t.2.1 && t.1 != t.2.2 && t.2.1 != t.2.2
def compatible (t u : Tile) : Bool :=
  t.1 != u.1 && t.2.1 != u.2.1 && t.2.2 != u.2.2

theorem alphabet :
    (univ.filter (fun t => valid t)).card = 24 ∧
    (univ.filter (fun t => valid t && compatible (0,1,2) t)).card = 11 := by
  decide +kernel

def tiles : List Tile :=
  ((List.finRange 4).flatMap fun a =>
    (List.finRange 4).flatMap fun b =>
      (List.finRange 4).map fun c => (a,b,c)).filter valid

def base : Tile := (0,1,2)
def nextTo (a : Tile) : List Tile := tiles.filter (compatible a)
def total (a : Tile) := a.1.val + a.2.1.val + a.2.2.val

-- The test vector in F2.0, directly on an ordered pair of triples.
def tubeValue (a b : Tile) : ℕ :=
  if total a = total b then 100000000000
  else if (a.1 = b.2.1 ∧ a.2.1 = b.1) ∨
          (a.1 = b.2.2 ∧ a.2.2 = b.1) ∨
          (a.2.1 = b.2.2 ∧ a.2.2 = b.2.1) then 91886328886
  else 93673175403

def tubeImage (t : Tile) : ℕ :=
  ((nextTo base).map fun a =>
    ((nextTo t).map fun b => if compatible a b then tubeValue a b else 0).sum).sum

def tubeOK (t : Tile) : Bool :=
  let value := tubeValue base t
  let image := 100000000 * tubeImage t
  decide (6250529247 * value ≤ image ∧ image ≤ 6250529249 * value)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem tube_test : (nextTo base).all tubeOK = true := by
  decide +kernel

#print axioms tube_test

#print axioms alphabet
#print axioms positive_test
#print axioms rayleigh
#print axioms strip_lower
#print axioms diagonal_upper
#print axioms last_pair
#print axioms enclosure
#print axioms old_bound
end Slab
