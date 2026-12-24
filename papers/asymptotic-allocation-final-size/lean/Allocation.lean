import Mathlib

/-!
# Allocation in a system of final size equations at large `b`

This file is mathematics about a system of equations only. Nothing here is advice about real
vaccination.

**Model.** Finitely many groups `j` of sizes `N j > 0`, a matrix `D ≥ 0` with exposure indices
`e j = ∑ k, D j k * N k > 0`, a factor `0 < ε < 1`, a number `b > 0`. For an allocation `v` with
`0 ≤ v j ≤ N j` and `∑ v j = V`, the final sizes `z` are the solution with all `z j > 0` of
`N j - z j = (N j - v j) exp(-b (D z)_j) + v j exp(-ε b (D z)_j)`.
The aim is the least total `∑ z j`.

**Context.** Conjecture 1 of N. Gavish and G. Katriel (arXiv 2202.03909v1, p. 7) reads: "For
sufficiently large R0 the optimal allocation v_optimal solving (2) coincides with the asymptotic
allocation v* given by (3)." Here (3) is the vector `(N_1, ..., N_m, V - (N_1 + ... + N_m), 0, ...)`
for groups numbered so that `e_1 ≤ e_2 ≤ ... ≤ e_n`; equal indices are allowed. The Lean source of
the formal version by Google DeepMind has not been read, only its README; some names below follow
that README, but the definitions are our own. In the model the reproduction number is a fixed
positive multiple of `b` (this is not formalised here), so "large `b`" stands for "large
reproduction number".

**Results** (section "Main theorems" and section "The tie example")
1. `existsUnique_positiveSolution`: for all large `b`, exactly one positive solution for every
   allocation in the box. (`positiveSolution_unique`: at most one, for every `b > 0`.)
2. `optimal_fills_by_levels`: one `b0` for all `v` and `V`; for `b ≥ b0` every optimal allocation
   has `v i = N i` or `v k = 0` whenever `e i < e k`.
3. `optimal_iff_greedy_of_injective`, `greedy_strictly_best_of_injective`: with pairwise distinct
   `e j` the greedy allocation is the exact and only optimum for `b ≥ b0` and all `0 < V < ∑ N j`.
   `optimal_iff_greedy`: the same if no level with two or more groups is partly filled.
   `optimal_maximises_linear`: with or without ties, every optimum for `b ≥ b0` maximises
   `∑ v j exp(-ε b e_j)`.
4. `tie_equal_split_better`: `N = (1/2, 1/2)`, `D = [[0,2],[2,0]]`, `V = 1/2`, `ε = 1/5`: for every
   `b ≥ 36` the equal split is strictly better than `(1/2, 0)` and `(0, 1/2)`.

**Proof idea of 2.** Moving any amount `s > 0` from group `k` to group `i` with `e i < e k` strictly
lowers the total (`exchange_strict`). The two solutions are compared directly; no derivatives, no
inverse matrix and no implicit functions are used.
-/

open Finset Filter Topology

namespace LeakyAllocation

variable {ι : Type*} [Fintype ι]

/-! ## Definitions -/

/-- The exposure `(D z)_j = ∑ k, D j k * z k` of group `j` when the final sizes are `z`. -/
def exposure (D : Matrix ι ι ℝ) (z : ι → ℝ) (j : ι) : ℝ := ∑ k, D j k * z k

/-- The exposure index `e_j = (D N)_j = ∑ k, D j k * N k` of group `j`. -/
def exposureIndex (N : ι → ℝ) (D : Matrix ι ι ℝ) (j : ι) : ℝ := exposure D N j

/-- The standing assumptions on the parameters: all group sizes `N j` are positive, the matrix `D`
has non-negative entries, all exposure indices are positive, and `0 < eps j < 1`. -/
structure IsModel (N : ι → ℝ) (D : Matrix ι ι ℝ) (eps : ι → ℝ) : Prop where
  N_pos : ∀ j, 0 < N j
  D_nonneg : ∀ j k, 0 ≤ D j k
  index_pos : ∀ j, 0 < exposureIndex N D j
  eps_pos : ∀ j, 0 < eps j
  eps_lt_one : ∀ j, eps j < 1

/-- The box of all allocations: `0 ≤ v j ≤ N j` for every group `j`. -/
def allocationBox (N : ι → ℝ) : Set (ι → ℝ) := {v | ∀ j, 0 ≤ v j ∧ v j ≤ N j}

/-- The allocations with total supply `V`: `0 ≤ v j ≤ N j` and `∑ j, v j = V`. -/
def feasibleAllocations (N : ι → ℝ) (V : ℝ) : Set (ι → ℝ) :=
  {v | v ∈ allocationBox N ∧ ∑ j, v j = V}

/-- The final size equations for the allocation `v`:
`N_j - z_j = (N_j - v_j) exp(-b (D z)_j) + v_j exp(-eps_j b (D z)_j)` for every `j`. -/
def SatisfiesFinalSizeEq (N : ι → ℝ) (D : Matrix ι ι ℝ) (eps : ι → ℝ) (b : ℝ)
    (v z : ι → ℝ) : Prop :=
  ∀ j, N j - z j = (N j - v j) * Real.exp (-(b * exposure D z j))
    + v j * Real.exp (-(eps j * b * exposure D z j))

/-- `z` is a solution of the final size equations with all `z j > 0`. -/
def IsPositiveSolution (N : ι → ℝ) (D : Matrix ι ι ℝ) (eps : ι → ℝ) (b : ℝ)
    (v z : ι → ℝ) : Prop :=
  SatisfiesFinalSizeEq N D eps b v z ∧ ∀ j, 0 < z j

/-- `v` is an optimal allocation of the supply `V`: it is feasible, it has a positive solution `z`,
and for every feasible allocation `v'` and every positive solution `z'` for `v'` the total of `z`
is at most the total of `z'`. (Positive solutions are unique, see `positiveSolution_unique`,
so it does not matter which positive solution of `v` is taken.) -/
def IsOptimalAllocation (N : ι → ℝ) (D : Matrix ι ι ℝ) (eps : ι → ℝ) (b V : ℝ)
    (v : ι → ℝ) : Prop :=
  v ∈ feasibleAllocations N V ∧ ∃ z, IsPositiveSolution N D eps b v z ∧
    ∀ v' ∈ feasibleAllocations N V, ∀ z', IsPositiveSolution N D eps b v' z' →
      ∑ j, z j ≤ ∑ j, z' j

/-- `v` fills by levels of the index `a`: if `a i < a k` then group `i` is full or group `k`
is empty. -/
def FillsByLevels (N a v : ι → ℝ) : Prop := ∀ i k, a i < a k → v i = N i ∨ v k = 0

/-- The greedy allocation for the index `a`: group `j` gets what is left of `V` after all groups
with a strictly lower index are full, but at least `0` and at most `N j`. If the values `a j` are
pairwise distinct this is the vector `(N_1, ..., N_m, V - (N_1 + ... + N_m), 0, ..., 0)` in the
numbering with `a_1 < a_2 < ...`. -/
noncomputable def greedyAllocation (N a : ι → ℝ) (V : ℝ) (j : ι) : ℝ :=
  max 0 (min (N j) (V - ∑ k ∈ univ.filter (fun k => a k < a j), N k))

/-- No level of the index `a` with two or more groups is partly filled by the supply `V`:
if two different groups have the same index, then the supply is used up before their level
begins, or it is enough to fill their level completely. True if `a` is injective. -/
def NoTieAtPartialLevel (N a : ι → ℝ) (V : ℝ) : Prop :=
  ∀ i j, i ≠ j → a i = a j →
    V ≤ ∑ k ∈ univ.filter (fun k => a k < a j), N k ∨
    ∑ k ∈ univ.filter (fun k => a k ≤ a j), N k ≤ V

/-! ## Elementary facts -/

lemma exposure_mono {D : Matrix ι ι ℝ} (hD : ∀ j k, 0 ≤ D j k) {z z' : ι → ℝ}
    (h : ∀ j, z j ≤ z' j) (j : ι) : exposure D z j ≤ exposure D z' j :=
  sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (hD j k)

lemma exposure_smul (D : Matrix ι ι ℝ) (t : ℝ) (z : ι → ℝ) (j : ι) :
    exposure D (fun k => t * z k) j = t * exposure D z j := by
  unfold exposure; rw [mul_sum]; exact sum_congr rfl fun k _ => by ring

lemma exposure_pos {N : ι → ℝ} {D : Matrix ι ι ℝ} {eps : ι → ℝ} (M : IsModel N D eps)
    {z : ι → ℝ} (hz : ∀ j, 0 < z j) (j : ι) : 0 < exposure D z j := by
  have h0 : ∀ k ∈ univ, 0 ≤ D j k * z k := fun k _ => mul_nonneg (M.D_nonneg j k) (hz k).le
  refine lt_of_le_of_ne (sum_nonneg h0) fun h => ?_
  have h1 := (sum_eq_zero_iff_of_nonneg h0).1 h.symm
  have h2 : exposureIndex N D j = 0 := by
    refine sum_eq_zero fun k hk => ?_
    rcases mul_eq_zero.1 (h1 k hk) with h | h
    · rw [h, zero_mul]
    · exact absurd h (hz k).ne'
  exact (M.index_pos j).ne' h2

/-- `1 - exp(-t x) > t (1 - exp(-x))` for `0 < t < 1` and `x > 0`. -/
lemma one_sub_exp_strict {t x : ℝ} (ht : 0 < t) (ht1 : t < 1) (hx : 0 < x) :
    t * (1 - Real.exp (-x)) < 1 - Real.exp (-(t * x)) := by
  have h := strictConvexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ 0) (by linarith : -x ≠ 0)
    ht (by linarith : 0 < 1 - t) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  rw [show t * -x = -(t * x) by ring] at h
  linarith

/-- `exp(-x) - exp(-y) ≤ (y - x) exp(-x)`. -/
lemma exp_diff_le (x y : ℝ) :
    Real.exp (-x) - Real.exp (-y) ≤ (y - x) * Real.exp (-x) := by
  have h : Real.exp (-y) = Real.exp (-x) * Real.exp (-(y - x)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 := Real.add_one_le_exp (-(y - x))
  rw [h]
  nlinarith [Real.exp_pos (-x)]

/-! ## Existence and uniqueness of the positive solution -/

section solution
variable {N : ι → ℝ} {D : Matrix ι ι ℝ} {eps : ι → ℝ} {b : ℝ} {v : ι → ℝ}

/-- One half of the uniqueness proof: two positive solutions are ordered. -/
lemma positiveSolution_le (M : IsModel N D eps) (hb : 0 < b) (hv : v ∈ allocationBox N)
    {z z' : ι → ℝ} (hz : IsPositiveSolution N D eps b v z)
    (hz' : IsPositiveSolution N D eps b v z') (j : ι) : z' j ≤ z j := by
  obtain ⟨m, -, hm⟩ := exists_min_image univ (fun j => z j / z' j) ⟨j, mem_univ j⟩
  set t := z m / z' m with ht
  have ht0 : 0 < t := div_pos (hz.2 m) (hz'.2 m)
  have hle : ∀ k, t * z' k ≤ z k := fun k => (le_div_iff₀ (hz'.2 k)).1 (hm k (mem_univ k))
  by_cases ht1 : 1 ≤ t
  · nlinarith [hle j, hz'.2 j]
  exfalso
  rw [not_le] at ht1
  have hE : t * exposure D z' m ≤ exposure D z m := by
    rw [← exposure_smul]; exact exposure_mono M.D_nonneg hle m
  have hE' := exposure_pos M hz'.2 m
  have hzm : z m = t * z' m := by rw [ht]; field_simp [(hz'.2 m).ne']
  have e1 := hz.1 m
  have e2 := hz'.1 m
  have heb : 0 < eps m * b := mul_pos (M.eps_pos m) hb
  have a1 := one_sub_exp_strict ht0 ht1 (mul_pos hb hE')
  have a2 := one_sub_exp_strict ht0 ht1 (mul_pos heb hE')
  have b1 : Real.exp (-(b * exposure D z m)) ≤ Real.exp (-(t * (b * exposure D z' m))) :=
    Real.exp_le_exp.2 (by nlinarith)
  have b2 : Real.exp (-(eps m * b * exposure D z m))
      ≤ Real.exp (-(t * (eps m * b * exposure D z' m))) :=
    Real.exp_le_exp.2 (by nlinarith)
  obtain ⟨hv0, hv1⟩ := hv m
  have hN := M.N_pos m
  set A := Real.exp (-(b * exposure D z m))
  set B := Real.exp (-(eps m * b * exposure D z m))
  set A' := Real.exp (-(b * exposure D z' m))
  set B' := Real.exp (-(eps m * b * exposure D z' m))
  have c1 : 0 < 1 - A - t * (1 - A') := by linarith
  have c2 : 0 < 1 - B - t * (1 - B') := by linarith
  have key : (N m - v m) * (1 - A - t * (1 - A')) + v m * (1 - B - t * (1 - B')) = 0 := by
    linear_combination e1 - t * e2 + hzm
  rcases eq_or_lt_of_le hv0 with h | h
  · rw [← h] at key; nlinarith [mul_pos hN c1]
  · nlinarith [mul_pos h c2, mul_nonneg (sub_nonneg.2 hv1) c1.le]

/-- There is at most one positive solution, for every `b > 0` and every allocation in the box. -/
theorem positiveSolution_unique (M : IsModel N D eps) (hb : 0 < b) (hv : v ∈ allocationBox N)
    {z z' : ι → ℝ} (hz : IsPositiveSolution N D eps b v z)
    (hz' : IsPositiveSolution N D eps b v z') : z = z' :=
  funext fun j => le_antisymm (positiveSolution_le M hb hv hz' hz j)
    (positiveSolution_le M hb hv hz hz' j)

/-- The size condition on `b` under which the positive solution exists and is at least `N / 2`. -/
def HalfBoxCondition (N : ι → ℝ) (D : Matrix ι ι ℝ) (eps : ι → ℝ) (b : ℝ) : Prop :=
  ∀ j, Real.exp (-(eps j * b * (exposureIndex N D j / 2))) ≤ 1 / 2

/-- A positive solution exists with `N j / 2 ≤ z j ≤ N j`. -/
lemma exists_solution_halfBox (M : IsModel N D eps) (hb : 0 < b) (hv : v ∈ allocationBox N)
    (hh : HalfBoxCondition N D eps b) :
    ∃ z, IsPositiveSolution N D eps b v z ∧ ∀ j, N j / 2 ≤ z j ∧ z j ≤ N j := by
  let F : (ι → ℝ) → (ι → ℝ) := fun z j =>
    N j - ((N j - v j) * Real.exp (-(b * exposure D z j))
      + v j * Real.exp (-(eps j * b * exposure D z j)))
  have hFmono : Monotone F := by
    intro z z' h j
    have hE := exposure_mono M.D_nonneg h j
    have heb := mul_pos (M.eps_pos j) hb
    have b1 : Real.exp (-(b * exposure D z' j)) ≤ Real.exp (-(b * exposure D z j)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have b2 : Real.exp (-(eps j * b * exposure D z' j)) ≤ Real.exp (-(eps j * b * exposure D z j)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have := mul_le_mul_of_nonneg_left b1 (sub_nonneg.2 (hv j).2)
    have := mul_le_mul_of_nonneg_left b2 (hv j).1
    simp only [F]; linarith
  have hFN : F N ≤ N := by
    intro j
    have := mul_nonneg (sub_nonneg.2 (hv j).2) (Real.exp_pos (-(b * exposure D N j))).le
    have := mul_nonneg (hv j).1 (Real.exp_pos (-(eps j * b * exposure D N j))).le
    simp only [F]; linarith
  let H : ι → ℝ := fun j => N j / 2
  have hHN : H ≤ N := fun j => by have := M.N_pos j; simp only [H]; linarith
  have hEH : ∀ j, exposure D H j = exposureIndex N D j / 2 := by
    intro j
    have : H = fun k => (1 / 2) * N k := by funext k; simp only [H]; ring
    rw [this, exposure_smul]; unfold exposureIndex; ring
  have hFH : H ≤ F H := by
    intro j
    have h1 := hh j
    have he := M.index_pos j
    have h2 : Real.exp (-(b * (exposureIndex N D j / 2)))
        ≤ Real.exp (-(eps j * b * (exposureIndex N D j / 2))) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_pos hb he
      nlinarith [M.eps_lt_one j]
    have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) (sub_nonneg.2 (hv j).2)
    have h4 := mul_le_mul_of_nonneg_left h1 (hv j).1
    simp only [F, hEH, H]; linarith
  have hanti : Antitone fun n => F^[n] N := hFmono.antitone_iterate_of_map_le hFN
  have hlow : ∀ n, H ≤ F^[n] N := by
    intro n
    induction n with
    | zero => simpa using hHN
    | succ n ih =>
      rw [Function.iterate_succ_apply']; exact hFH.trans (hFmono ih)
  have hlim : Tendsto (fun n => F^[n] N) atTop (𝓝 fun j => ⨅ n, F^[n] N j) := by
    refine tendsto_pi_nhds.2 fun j => ?_
    refine tendsto_atTop_ciInf (fun m n h => hanti h j) ⟨H j, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hlow n j
  have hcont : Continuous F := by
    refine continuous_pi fun j => ?_
    simp only [F, exposure]
    fun_prop
  have hfix := isFixedPt_of_tendsto_iterate hlim hcont.continuousAt
  set z : ι → ℝ := fun j => ⨅ n, F^[n] N j
  have hz1 : ∀ j, N j / 2 ≤ z j := fun j =>
    ge_of_tendsto' (tendsto_pi_nhds.1 hlim j) fun n => hlow n j
  have hz2 : ∀ j, z j ≤ N j := fun j =>
    le_of_tendsto' (tendsto_pi_nhds.1 hlim j) fun n => by
      have := hanti (Nat.zero_le n) j
      simpa using this
  refine ⟨z, ⟨fun j => ?_, fun j => ?_⟩, fun j => ⟨hz1 j, hz2 j⟩⟩
  · have := congrFun hfix j
    simp only [F] at this
    linarith
  · have := hz1 j; have := M.N_pos j; linarith

/-- Every positive solution satisfies `N j / 2 ≤ z j ≤ N j`. -/
lemma positiveSolution_halfBox (M : IsModel N D eps) (hb : 0 < b) (hv : v ∈ allocationBox N)
    (hh : HalfBoxCondition N D eps b) {z : ι → ℝ} (hz : IsPositiveSolution N D eps b v z) (j : ι) :
    N j / 2 ≤ z j ∧ z j ≤ N j := by
  obtain ⟨y, hy, hy'⟩ := exists_solution_halfBox M hb hv hh
  rw [positiveSolution_unique M hb hv hz hy]; exact hy' j

/-- Every positive solution satisfies `N j - z j ≤ N j * q` as soon as `q` bounds the
exponentials of the half box condition. -/
lemma survivors_le (M : IsModel N D eps) (hb : 0 < b) (hv : v ∈ allocationBox N)
    (hh : HalfBoxCondition N D eps b) {z : ι → ℝ} (hz : IsPositiveSolution N D eps b v z) (j : ι) :
    N j - z j ≤ N j * Real.exp (-(eps j * b * (exposureIndex N D j / 2))) := by
  have hE : exposureIndex N D j / 2 ≤ exposure D z j := by
    have h1 : ∀ k, (1 / 2) * N k ≤ z k := fun k => by
      have := (positiveSolution_halfBox M hb hv hh hz k).1; linarith
    have h2 := exposure_mono M.D_nonneg h1 j
    rw [exposure_smul] at h2
    unfold exposureIndex; linarith
  have he := M.index_pos j
  have heb := mul_pos (M.eps_pos j) hb
  have h1 : Real.exp (-(eps j * b * exposure D z j))
      ≤ Real.exp (-(eps j * b * (exposureIndex N D j / 2))) :=
    Real.exp_le_exp.2 (by nlinarith)
  have h2 : Real.exp (-(b * exposure D z j))
      ≤ Real.exp (-(eps j * b * (exposureIndex N D j / 2))) := by
    refine le_trans (Real.exp_le_exp.2 ?_) h1
    have : 0 < b * exposure D z j := mul_pos hb (by linarith)
    nlinarith [M.eps_lt_one j]
  rw [hz.1 j]
  have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 (hv j).2)
  have h4 := mul_le_mul_of_nonneg_left h1 (hv j).1
  linarith

end solution

/-! ## The exchange step -/

section exchange
variable {N : ι → ℝ} {D : Matrix ι ι ℝ} {eps : ι → ℝ} {b : ℝ}

/-- The right side of equation `j`, as a function of the exposure `L`. -/
noncomputable def surv (N eps : ι → ℝ) (b : ℝ) (v : ι → ℝ) (j : ι) (L : ℝ) : ℝ :=
  (N j - v j) * Real.exp (-(b * L)) + v j * Real.exp (-(eps j * b * L))

/-- The gain factor `g_j(L) = exp(-eps_j b L) - exp(-b L)`. -/
noncomputable def gain (eps : ι → ℝ) (b : ℝ) (j : ι) (L : ℝ) : ℝ :=
  Real.exp (-(eps j * b * L)) - Real.exp (-(b * L))

/-- Uniform bounds that hold for all large `b`: `q` bounds the relative number of survivors,
`tau` bounds the feedback. -/
structure Bounds (N : ι → ℝ) (D : Matrix ι ι ℝ) (eps : ι → ℝ) (b q tau : ℝ) : Prop where
  b_pos : 0 < b
  le_q : ∀ j, Real.exp (-(eps j * b * (exposureIndex N D j / 2))) ≤ q
  q_le : q ≤ 1 / 2
  le_tau : ∀ j, b * exposureIndex N D j
    * Real.exp (-(eps j * b * (exposureIndex N D j / 2))) ≤ tau
  tau_nonneg : 0 ≤ tau
  tau_le : tau ≤ 1 / 2

lemma Bounds.half {q tau : ℝ} (B : Bounds N D eps b q tau) : HalfBoxCondition N D eps b :=
  fun j => (B.le_q j).trans B.q_le

/-- Bounds for the exposure of a positive solution: `(1 - q) e_j ≤ (D z)_j ≤ e_j`. -/
lemma exposure_bounds {q tau : ℝ} (M : IsModel N D eps) (B : Bounds N D eps b q tau)
    {v z : ι → ℝ} (hv : v ∈ allocationBox N) (hz : IsPositiveSolution N D eps b v z) (j : ι) :
    (1 - q) * exposureIndex N D j ≤ exposure D z j ∧ exposure D z j ≤ exposureIndex N D j := by
  constructor
  · unfold exposureIndex
    rw [← exposure_smul]
    refine exposure_mono M.D_nonneg (fun k => ?_) j
    have h1 := survivors_le M B.b_pos hv B.half hz k
    have h2 := mul_le_mul_of_nonneg_left (B.le_q k) (M.N_pos k).le
    linarith
  · exact exposure_mono M.D_nonneg
      (fun k => (positiveSolution_halfBox M B.b_pos hv B.half hz k).2) j

/-- The feedback estimate: if the exposure grows by at most `nu * e_j`, the right side of
equation `j` falls by at most `tau * N j * nu`. -/
lemma surv_drop_le {q tau : ℝ} (M : IsModel N D eps) (B : Bounds N D eps b q tau)
    {v : ι → ℝ} (hv : v ∈ allocationBox N) (j : ι) {L L' nu : ℝ} (hnu : 0 ≤ nu)
    (hL : (1 - q) * exposureIndex N D j ≤ L) (hL' : L' ≤ L + nu * exposureIndex N D j) :
    surv N eps b v j L - surv N eps b v j L' ≤ tau * N j * nu := by
  have he := M.index_pos j
  have hb := B.b_pos
  have heb := mul_pos (M.eps_pos j) hb
  obtain ⟨hv0, hv1⟩ := hv j
  set e := exposureIndex N D j with hedef
  set X := Real.exp (-(eps j * b * (e / 2))) with hX
  have hX0 : 0 < X := Real.exp_pos _
  have hLe : e / 2 ≤ L := by nlinarith [B.q_le]
  have hne : 0 ≤ nu * e := mul_nonneg hnu he.le
  have hv1' := sub_nonneg.2 hv1
  have x2 : Real.exp (-(eps j * b * L)) ≤ X := Real.exp_le_exp.2 (by nlinarith)
  have x1 : Real.exp (-(b * L)) ≤ X := by
    refine le_trans (Real.exp_le_exp.2 ?_) x2
    have : 0 < b * L := mul_pos hb (by linarith)
    nlinarith [M.eps_lt_one j]
  have mono1 : Real.exp (-(b * (L + nu * e))) ≤ Real.exp (-(b * L')) :=
    Real.exp_le_exp.2 (by nlinarith)
  have mono2 : Real.exp (-(eps j * b * (L + nu * e))) ≤ Real.exp (-(eps j * b * L')) :=
    Real.exp_le_exp.2 (by nlinarith)
  have d1 := exp_diff_le (b * L) (b * (L + nu * e))
  have d2 := exp_diff_le (eps j * b * L) (eps j * b * (L + nu * e))
  have hbn : 0 ≤ b * (nu * e) := mul_nonneg hb.le hne
  have f1 : Real.exp (-(b * L)) - Real.exp (-(b * L')) ≤ b * (nu * e) * X := by
    have : (b * (L + nu * e) - b * L) * Real.exp (-(b * L)) ≤ b * (nu * e) * X := by
      rw [show b * (L + nu * e) - b * L = b * (nu * e) by ring]
      exact mul_le_mul_of_nonneg_left x1 hbn
    linarith
  have f2 : Real.exp (-(eps j * b * L)) - Real.exp (-(eps j * b * L')) ≤ b * (nu * e) * X := by
    have : (eps j * b * (L + nu * e) - eps j * b * L) * Real.exp (-(eps j * b * L))
        ≤ b * (nu * e) * X := by
      rw [show eps j * b * (L + nu * e) - eps j * b * L = eps j * (b * (nu * e)) by ring]
      refine mul_le_mul ?_ x2 (Real.exp_pos _).le hbn
      nlinarith [M.eps_lt_one j]
    linarith
  have g1 := mul_le_mul_of_nonneg_left f1 hv1'
  have g2 := mul_le_mul_of_nonneg_left f2 hv0
  have g3 : N j * nu * (b * e * X) ≤ N j * nu * tau :=
    mul_le_mul_of_nonneg_left (B.le_tau j) (mul_nonneg (M.N_pos j).le hnu)
  unfold surv
  nlinarith

/-- **The exchange step.** Move an amount `s > 0` of supply from group `k` to group `i`. If the
gap condition `hgap` holds for the pair, then the total of the final sizes strictly decreases.
This holds for every allocation in the box and for every size of the step `s`. -/
theorem exchange_strict {q tau : ℝ} (M : IsModel N D eps) (B : Bounds N D eps b q tau)
    {i k : ι} (hik : i ≠ k)
    (hgap : (1 + 2 * tau * (∑ j, N j) / N k)
        * Real.exp (-(eps k * b * ((1 - q) * exposureIndex N D k)))
      < Real.exp (-(eps i * b * exposureIndex N D i))
        * (1 - Real.exp (-((1 - eps i) * b * (exposureIndex N D i / 2)))))
    {v v' z z' : ι → ℝ} (hv : v ∈ allocationBox N) (hv' : v' ∈ allocationBox N)
    {s : ℝ} (hs : 0 < s) (hi : v' i = v i + s) (hk : v' k = v k - s)
    (ho : ∀ j, j ≠ i → j ≠ k → v' j = v j)
    (hz : IsPositiveSolution N D eps b v z) (hz' : IsPositiveSolution N D eps b v' z') :
    ∑ j, z' j < ∑ j, z j := by
  have hb := B.b_pos
  set L := exposure D z with hLdef
  set L' := exposure D z' with hLdef'
  set gi := gain eps b i (L' i) with hgi
  set gk := gain eps b k (L' k) with hgk
  have hLb := exposure_bounds M B hv hz
  have hLb' := exposure_bounds M B hv' hz'
  have he := M.index_pos
  have hNk := M.N_pos k
  -- bounds for the two gain factors
  have hgk0 : 0 ≤ gk := by
    have h1 : 0 < b * L' k := mul_pos hb (exposure_pos M hz'.2 k)
    have : Real.exp (-(b * L' k)) ≤ Real.exp (-(eps k * b * L' k)) :=
      Real.exp_le_exp.2 (by nlinarith [M.eps_lt_one k])
    simp only [hgk, gain]; linarith
  have hgk1 : gk ≤ Real.exp (-(eps k * b * ((1 - q) * exposureIndex N D k))) := by
    have h1 : Real.exp (-(eps k * b * L' k))
        ≤ Real.exp (-(eps k * b * ((1 - q) * exposureIndex N D k))) :=
      Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_left (hLb' k).1 (mul_pos (M.eps_pos k) hb).le))
    have := Real.exp_pos (-(b * L' k))
    simp only [hgk, gain]; linarith
  have hgi1 : Real.exp (-(eps i * b * exposureIndex N D i))
        * (1 - Real.exp (-((1 - eps i) * b * (exposureIndex N D i / 2)))) ≤ gi := by
    have h0 : gi = Real.exp (-(eps i * b * L' i)) * (1 - Real.exp (-((1 - eps i) * b * L' i))) := by
      simp only [hgi, gain]
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 3; ring
    have h1b : 0 < (1 - eps i) * b := mul_pos (by linarith [M.eps_lt_one i]) hb
    have h2 : exposureIndex N D i / 2 ≤ L' i := by nlinarith [(hLb' i).1, B.q_le, he i]
    rw [h0]
    refine mul_le_mul ?_ ?_ ?_ (Real.exp_pos _).le
    · exact Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_left (hLb' i).2 (mul_pos (M.eps_pos i) hb).le))
    · have : Real.exp (-((1 - eps i) * b * L' i))
          ≤ Real.exp (-((1 - eps i) * b * (exposureIndex N D i / 2))) :=
        Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h2 h1b.le))
      linarith
    · have : Real.exp (-((1 - eps i) * b * (exposureIndex N D i / 2))) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [he i])
      linarith
  -- the largest relative loss `nu`
  obtain ⟨m, -, hm⟩ := exists_max_image univ (fun j => (z' j - z j) / N j) ⟨i, mem_univ i⟩
  set nu := max ((z' m - z m) / N m) 0 with hnu
  have hnu0 : 0 ≤ nu := le_max_right _ _
  have hloss : ∀ j, z' j - z j ≤ nu * N j := fun j =>
    (div_le_iff₀ (M.N_pos j)).1 ((hm j (mem_univ j)).trans (le_max_left _ _))
  have hLnu : ∀ j, L' j ≤ L j + nu * exposureIndex N D j := by
    intro j
    have h1 : ∀ k, z' k ≤ z k + nu * N k := fun k => by linarith [hloss k]
    have h2 := exposure_mono M.D_nonneg h1 j
    have h3 : exposure D (fun k => z k + nu * N k) j = L j + nu * exposureIndex N D j := by
      simp only [hLdef, exposureIndex, exposure, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [h3] at h2; exact h2
  have hdrop : ∀ j, surv N eps b v j (L j) - surv N eps b v j (L' j) ≤ tau * N j * nu :=
    fun j => surv_drop_le M B hv j hnu0 (hLb j).1 (hLnu j)
  -- the difference of the survivors, group by group
  have hdiff : ∀ j, z j - z' j = (v' j - v j) * gain eps b j (L' j)
      + (surv N eps b v j (L' j) - surv N eps b v j (L j)) := by
    intro j
    have h1 := hz.1 j
    have h2 := hz'.1 j
    simp only [surv, gain, hLdef, hLdef']
    linear_combination h2 - h1
  have hlow : ∀ j, (v' j - v j) * gain eps b j (L' j) - tau * N j * nu ≤ z j - z' j :=
    fun j => by linarith [hdiff j, hdrop j]
  have hT : 0 < ∑ j, N j := sum_pos (fun j _ => M.N_pos j) ⟨i, mem_univ i⟩
  have hgi0 : 0 ≤ gi := by
    refine le_trans ?_ hgi1
    refine (lt_of_le_of_lt (mul_nonneg ?_ (Real.exp_pos _).le) hgap).le
    have := B.tau_nonneg
    positivity
  -- the bound for `nu`
  have hnuk : nu * N k ≤ 2 * (s * gk) := by
    rcases le_or_gt ((z' m - z m) / N m) 0 with h | h
    · have : nu = 0 := max_eq_right h
      rw [this, zero_mul]; positivity
    · have h1 : nu * N m = z' m - z m := by
        have : nu = (z' m - z m) / N m := max_eq_left h.le
        rw [this]; exact div_mul_cancel₀ _ (M.N_pos m).ne'
      have hnupos : 0 < nu := lt_of_lt_of_le h (le_max_left _ _)
      have h2 := hlow m
      have h3 : tau * N m * nu ≤ 1 / 2 * (nu * N m) := by
        have := mul_nonneg hnu0 (M.N_pos m).le
        nlinarith [B.tau_le]
      have hNm := mul_pos hnupos (M.N_pos m)
      by_cases hmk : m = k
      · subst hmk
        rw [hk] at h2
        have : (v m - s - v m) * gain eps b m (L' m) = -(s * gk) := by rw [hgk]; ring
        linarith
      · exfalso
        have h4 : 0 ≤ (v' m - v m) * gain eps b m (L' m) := by
          by_cases hmi : m = i
          · subst hmi
            rw [hi, add_sub_cancel_left]; exact mul_nonneg hs.le hgi0
          · rw [ho m hmi hmk, sub_self, zero_mul]
        linarith
  -- sum over all groups
  have hsum1 : ∑ j, (v' j - v j) * gain eps b j (L' j) = s * gi - s * gk := by
    classical
    rw [← add_sum_erase univ _ (mem_univ i),
      ← add_sum_erase (univ.erase i) _ (mem_erase.2 ⟨hik.symm, mem_univ k⟩), sum_eq_zero, hi, hk]
    · simp only [hgi, hgk]; ring
    · intro j hj
      simp only [mem_erase, mem_univ, and_true] at hj
      rw [ho j hj.2 hj.1, sub_self, zero_mul]
  have hsum := sum_le_sum fun j (_ : j ∈ univ) => hlow j
  rw [sum_sub_distrib, sum_sub_distrib, hsum1, ← sum_mul, ← mul_sum] at hsum
  have hfin : tau * (∑ j, N j) * nu ≤ s * (2 * tau * (∑ j, N j) / N k * gk) := by
    have h1 : nu ≤ 2 * (s * gk) / N k := (le_div_iff₀ hNk).2 hnuk
    calc tau * (∑ j, N j) * nu ≤ tau * (∑ j, N j) * (2 * (s * gk) / N k) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg B.tau_nonneg hT.le)
      _ = _ := by ring
  have hgg : (1 + 2 * tau * (∑ j, N j) / N k) * gk < gi := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hgk1 ?_) (lt_of_lt_of_le hgap hgi1)
    have := B.tau_nonneg
    positivity
  have := mul_lt_mul_of_pos_left hgg hs
  nlinarith

end exchange

/-! ## All bounds hold for large `b` -/

section large
variable {N : ι → ℝ} {D : Matrix ι ι ℝ} {eps : ι → ℝ}

/-- `exp(-(c b))` tends to `0` for `c > 0`. -/
lemma tendsto_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun b : ℝ => Real.exp (-(c * b))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)

/-- `b exp(-(c b))` tends to `0` for `c > 0`. -/
lemma tendsto_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun b : ℝ => b * Real.exp (-(c * b))) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop hc)
  have h2 := h.const_mul c⁻¹
  rw [mul_zero] at h2
  refine h2.congr fun b => ?_
  simp only [Function.comp, id, pow_one]
  field_simp

/-- The bound `q(b)` for the relative number of survivors. -/
noncomputable def qBound (N : ι → ℝ) (D : Matrix ι ι ℝ) (eps : ι → ℝ) (b : ℝ) : ℝ :=
  ∑ j, Real.exp (-(eps j * b * (exposureIndex N D j / 2)))

/-- The bound `tau(b)` for the feedback. -/
noncomputable def tauBound (N : ι → ℝ) (D : Matrix ι ι ℝ) (eps : ι → ℝ) (b : ℝ) : ℝ :=
  ∑ j, b * exposureIndex N D j * Real.exp (-(eps j * b * (exposureIndex N D j / 2)))

lemma half_index_pos (M : IsModel N D eps) (j : ι) : 0 < eps j * exposureIndex N D j / 2 :=
  half_pos (mul_pos (M.eps_pos j) (M.index_pos j))

lemma tendsto_tauBound (M : IsModel N D eps) : Tendsto (tauBound N D eps) atTop (𝓝 0) := by
  have : Tendsto (tauBound N D eps) atTop (𝓝 (∑ _j : ι, (0 : ℝ))) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    have h := (tendsto_mul_exp_neg_mul (half_index_pos M j)).const_mul (exposureIndex N D j)
    rw [mul_zero] at h
    refine h.congr fun b => ?_
    rw [show eps j * exposureIndex N D j / 2 * b = eps j * b * (exposureIndex N D j / 2) by ring]
    ring
  simpa using this

lemma tendsto_mul_qBound (M : IsModel N D eps) :
    Tendsto (fun b => b * qBound N D eps b) atTop (𝓝 0) := by
  have : Tendsto (fun b => b * qBound N D eps b) atTop (𝓝 (∑ _j : ι, (0 : ℝ))) := by
    simp only [qBound, mul_sum]
    refine tendsto_finsetSum _ fun j _ => ?_
    refine (tendsto_mul_exp_neg_mul (half_index_pos M j)).congr fun b => ?_
    rw [show eps j * exposureIndex N D j / 2 * b = eps j * b * (exposureIndex N D j / 2) by ring]
  simpa using this

lemma eventually_bounds (M : IsModel N D eps) :
    ∀ᶠ b in atTop, Bounds N D eps b (qBound N D eps b) (tauBound N D eps b) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_tauBound M).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    (tendsto_mul_qBound M).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with b h1 h2 h3
  have hb : 0 < b := by linarith
  have hq0 : 0 ≤ qBound N D eps b := sum_nonneg fun j _ => (Real.exp_pos _).le
  have ht0 : ∀ j ∈ (univ : Finset ι), 0 ≤ b * exposureIndex N D j
      * Real.exp (-(eps j * b * (exposureIndex N D j / 2))) := fun j _ =>
    mul_nonneg (mul_pos hb (M.index_pos j)).le (Real.exp_pos _).le
  exact
    { b_pos := hb
      le_q := fun j => single_le_sum
        (f := fun j => Real.exp (-(eps j * b * (exposureIndex N D j / 2))))
        (fun j _ => (Real.exp_pos _).le) (mem_univ j)
      q_le := by nlinarith
      le_tau := fun j => single_le_sum ht0 (mem_univ j)
      tau_nonneg := sum_nonneg ht0
      tau_le := h2 }

/-- For a pair with `eps i * e i < eps k * e k` the gap condition of the exchange step holds for
all large `b`. -/
lemma eventually_gap (M : IsModel N D eps) {i k : ι}
    (h : eps i * exposureIndex N D i < eps k * exposureIndex N D k) :
    ∀ᶠ b in atTop, (1 + 2 * tauBound N D eps b * (∑ j, N j) / N k)
        * Real.exp (-(eps k * b * ((1 - qBound N D eps b) * exposureIndex N D k)))
      < Real.exp (-(eps i * b * exposureIndex N D i))
        * (1 - Real.exp (-((1 - eps i) * b * (exposureIndex N D i / 2)))) := by
  set ai := eps i * exposureIndex N D i
  set ak := eps k * exposureIndex N D k
  have hc : 0 < (1 - eps i) * exposureIndex N D i / 2 :=
    half_pos (mul_pos (by linarith [M.eps_lt_one i]) (M.index_pos i))
  -- both sides are divided by `exp(-(b ai))`
  have hl : Tendsto (fun b => (1 + 2 * tauBound N D eps b * (∑ j, N j) / N k)
      * (Real.exp (-((ak - ai) * b)) * Real.exp (ak * (b * qBound N D eps b)))) atTop
      (𝓝 ((1 + 2 * 0 * (∑ j, N j) / N k) * (0 * Real.exp (ak * 0)))) := by
    refine Tendsto.mul ?_ ((tendsto_exp_neg_mul (by linarith)).mul ?_)
    · exact ((((tendsto_tauBound M).const_mul 2).mul_const _).div_const _).const_add 1
    · exact (Real.continuous_exp.tendsto _).comp ((tendsto_mul_qBound M).const_mul ak)
  have hr : Tendsto (fun b => 1 - Real.exp (-((1 - eps i) * exposureIndex N D i / 2 * b))) atTop
      (𝓝 (1 - 0)) := (tendsto_exp_neg_mul hc).const_sub 1
  filter_upwards [hl.eventually_lt hr (by simp)] with b hb
  have h1 := mul_lt_mul_of_pos_left hb (Real.exp_pos (-(eps i * b * exposureIndex N D i)))
  have e1 : Real.exp (-(eps k * b * ((1 - qBound N D eps b) * exposureIndex N D k)))
      = Real.exp (-(eps i * b * exposureIndex N D i))
        * (Real.exp (-((ak - ai) * b)) * Real.exp (ak * (b * qBound N D eps b))) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; simp only [ak, ai]; ring
  have e2 : (1 - eps i) * b * (exposureIndex N D i / 2)
      = (1 - eps i) * exposureIndex N D i / 2 * b := by ring
  rw [e1, e2]
  linarith

/-- The threshold: one `b0`, depending on `N`, `D`, `eps` only, from which all bounds and all gap
conditions hold. -/
lemma exists_threshold (M : IsModel N D eps) :
    ∃ b0 : ℝ, ∀ b ≥ b0, Bounds N D eps b (qBound N D eps b) (tauBound N D eps b) ∧
      ∀ i k, eps i * exposureIndex N D i < eps k * exposureIndex N D k →
        (1 + 2 * tauBound N D eps b * (∑ j, N j) / N k)
          * Real.exp (-(eps k * b * ((1 - qBound N D eps b) * exposureIndex N D k)))
        < Real.exp (-(eps i * b * exposureIndex N D i))
          * (1 - Real.exp (-((1 - eps i) * b * (exposureIndex N D i / 2)))) := by
  refine eventually_atTop.1 ((eventually_bounds M).and ?_)
  refine eventually_all.2 fun i => eventually_all.2 fun k => ?_
  by_cases h : eps i * exposureIndex N D i < eps k * exposureIndex N D k
  · filter_upwards [eventually_gap M h] with b hb _ using hb
  · exact Eventually.of_forall fun b h' => absurd h' h

end large

/-! ## Optimal allocations: existence, filling by levels -/

section optimum
variable {N : ι → ℝ} {D : Matrix ι ι ℝ} {eps : ι → ℝ} {b V : ℝ}

/-- An optimal allocation exists for every supply `0 ≤ V ≤ ∑ N j` when `b` satisfies the half box
condition. (Compactness of the set of pairs allocation, solution.) -/
theorem exists_optimalAllocation (M : IsModel N D eps) (hb : 0 < b)
    (hh : HalfBoxCondition N D eps b) (hV0 : 0 ≤ V) (hV1 : V ≤ ∑ j, N j) :
    ∃ v, IsOptimalAllocation N D eps b V v := by
  let K : Set ((ι → ℝ) × (ι → ℝ)) :=
    {p | p.1 ∈ feasibleAllocations N V ∧ SatisfiesFinalSizeEq N D eps b p.1 p.2 ∧
      ∀ j, N j / 2 ≤ p.2 j ∧ p.2 j ≤ N j}
  have hKc : IsCompact K := by
    refine IsCompact.of_isClosed_subset
      ((isCompact_Icc (a := (0 : ι → ℝ)) (b := N)).prod
        (isCompact_Icc (a := fun j => N j / 2) (b := N))) ?_ ?_
    · have hK : K = {p | (∀ j, 0 ≤ p.1 j ∧ p.1 j ≤ N j) ∧ ∑ j, p.1 j = V} ∩
          ({p | ∀ j, N j - p.2 j = (N j - p.1 j) * Real.exp (-(b * ∑ k, D j k * p.2 k))
            + p.1 j * Real.exp (-(eps j * b * ∑ k, D j k * p.2 k))} ∩
          {p | ∀ j, N j / 2 ≤ p.2 j ∧ p.2 j ≤ N j}) := rfl
      rw [hK]
      simp only [Set.ofPred_and, Set.ofPred_forall]
      refine IsClosed.inter (IsClosed.inter (isClosed_iInter fun j => IsClosed.inter ?_ ?_) ?_)
        (IsClosed.inter (isClosed_iInter fun j => ?_)
          (isClosed_iInter fun j => IsClosed.inter ?_ ?_))
      · exact isClosed_le (by fun_prop) (by fun_prop)
      · exact isClosed_le (by fun_prop) (by fun_prop)
      · exact isClosed_eq (by fun_prop) (by fun_prop)
      · exact isClosed_eq (by fun_prop) (by fun_prop)
      · exact isClosed_le (by fun_prop) (by fun_prop)
      · exact isClosed_le (by fun_prop) (by fun_prop)
    · rintro ⟨v, z⟩ ⟨h1, -, h3⟩
      exact ⟨⟨fun j => (h1.1 j).1, fun j => (h1.1 j).2⟩, ⟨fun j => (h3 j).1, fun j => (h3 j).2⟩⟩
  have hKne : K.Nonempty := by
    have hv : ∃ v, v ∈ feasibleAllocations N V := by
      rcases eq_or_lt_of_le hV0 with h | h
      · exact ⟨0, fun j => ⟨le_rfl, (M.N_pos j).le⟩, by simp [← h]⟩
      · have hT : 0 < ∑ j, N j := h.trans_le hV1
        refine ⟨fun j => V / (∑ j, N j) * N j, fun j => ⟨?_, ?_⟩, ?_⟩
        · exact mul_nonneg (div_nonneg hV0 hT.le) (M.N_pos j).le
        · exact mul_le_of_le_one_left (M.N_pos j).le ((div_le_one hT).2 hV1)
        · rw [← mul_sum, div_mul_cancel₀ _ hT.ne']
    obtain ⟨v, hv⟩ := hv
    obtain ⟨z, hz, hz'⟩ := exists_solution_halfBox M hb hv.1 hh
    exact ⟨(v, z), hv, hz.1, hz'⟩
  obtain ⟨⟨v, z⟩, ⟨h1, h2, h3⟩, hmin⟩ := hKc.exists_isMinOn hKne
    (f := fun p => ∑ j, p.2 j) (by fun_prop)
  refine ⟨v, h1, z, ⟨h2, fun j => ?_⟩, fun v' hv' z' hz' => ?_⟩
  · have := (h3 j).1; have := M.N_pos j; simp only at *; linarith
  · exact hmin (show (v', z') ∈ K from
      ⟨hv', hz'.1, positiveSolution_halfBox M hb hv'.1 hh hz'⟩)

/-- If the bounds and the gap conditions hold at `b`, every optimal allocation fills by levels of
the index `eps j * e j`, for every supply `V`. -/
lemma optimal_fillsByLevels {q tau : ℝ} (M : IsModel N D eps) (B : Bounds N D eps b q tau)
    (hgap : ∀ i k, eps i * exposureIndex N D i < eps k * exposureIndex N D k →
        (1 + 2 * tau * (∑ j, N j) / N k)
          * Real.exp (-(eps k * b * ((1 - q) * exposureIndex N D k)))
        < Real.exp (-(eps i * b * exposureIndex N D i))
          * (1 - Real.exp (-((1 - eps i) * b * (exposureIndex N D i / 2)))))
    {v : ι → ℝ} (hv : IsOptimalAllocation N D eps b V v) :
    FillsByLevels N (fun j => eps j * exposureIndex N D j) v := by
  classical
  intro i k hik
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨⟨hbox, hsum⟩, z, hz, hopt⟩ := hv
  have hne : i ≠ k := by rintro rfl; exact lt_irrefl _ hik
  have h1 : 0 < N i - v i := sub_pos.2 (lt_of_le_of_ne (hbox i).2 hcon.1)
  have h2 : 0 < v k := lt_of_le_of_ne (hbox k).1 (Ne.symm hcon.2)
  set s := min (N i - v i) (v k) with hs
  have hs0 : 0 < s := lt_min h1 h2
  let v' : ι → ℝ := fun j => if j = i then v i + s else if j = k then v k - s else v j
  have hi : v' i = v i + s := by simp [v']
  have hk : v' k = v k - s := by simp [v', hne.symm]
  have ho : ∀ j, j ≠ i → j ≠ k → v' j = v j := fun j a c => by simp [v', a, c]
  have hbox' : v' ∈ allocationBox N := by
    intro j
    by_cases hji : j = i
    · subst hji; rw [hi]
      exact ⟨by linarith [(hbox j).1], by linarith [min_le_left (N j - v j) (v k)]⟩
    by_cases hjk : j = k
    · subst hjk; rw [hk]
      exact ⟨by linarith [min_le_right (N i - v i) (v j)], by linarith [(hbox j).2]⟩
    rw [ho j hji hjk]; exact hbox j
  have hsum' : ∑ j, v' j = V := by
    rw [← hsum, ← sub_eq_zero, ← sum_sub_distrib, ← add_sum_erase univ _ (mem_univ i),
      ← add_sum_erase (univ.erase i) _ (mem_erase.2 ⟨hne.symm, mem_univ k⟩), sum_eq_zero, hi, hk]
    · ring
    · intro j hj
      simp only [mem_erase, mem_univ, and_true] at hj
      rw [ho j hj.2 hj.1, sub_self]
  obtain ⟨z', hz', -⟩ := exists_solution_halfBox M B.b_pos hbox' B.half
  have := exchange_strict M B hne (hgap i k hik) hbox hbox' hs0 hi hk ho hz hz'
  exact absurd (hopt v' ⟨hbox', hsum'⟩ z' hz') (not_le.2 this)

end optimum

/-! ## Greedy allocation and the linear problem -/

section greedy
variable {N a v : ι → ℝ} {V : ℝ}

/-- If no level with two or more groups is partly filled, the only feasible allocation that fills
by levels is the greedy one. -/
lemma eq_greedy_of_fillsByLevels (hN : ∀ j, 0 < N j) (hv : v ∈ feasibleAllocations N V)
    (hf : FillsByLevels N a v) (hT : NoTieAtPartialLevel N a V) : v = greedyAllocation N a V := by
  classical
  obtain ⟨hbox, hsum⟩ := hv
  funext j
  -- supply given to lower groups, to the level of `j`, and to higher groups
  have split : ∀ f : ι → ℝ, ∑ k, f k = ∑ k ∈ univ.filter (fun k => a k < a j), f k
      + (f j + (∑ k ∈ univ.filter (fun k => k ≠ j ∧ a k = a j), f k
        + ∑ k ∈ univ.filter (fun k => a j < a k), f k)) := by
    intro f
    simp only [sum_filter]
    rw [← Fintype.sum_ite_eq' j f, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy (a k) (a j) with h | h | h
    · have : k ≠ j := by rintro rfl; exact lt_irrefl _ h
      simp [h, h.ne, not_lt.2 h.le, this]
    · by_cases hk : k = j
      · subst hk; simp
      · simp [h, hk]
    · have : k ≠ j := by rintro rfl; exact lt_irrefl _ h
      simp [h, h.ne', not_lt.2 h.le, this]
  have splitle : ∑ k ∈ univ.filter (fun k => a k ≤ a j), N k
      = ∑ k ∈ univ.filter (fun k => a k < a j), N k
        + (N j + ∑ k ∈ univ.filter (fun k => k ≠ j ∧ a k = a j), N k) := by
    simp only [sum_filter]
    rw [← Fintype.sum_ite_eq' j N, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy (a k) (a j) with h | h | h
    · have : k ≠ j := by rintro rfl; exact lt_irrefl _ h
      simp [h, h.le, h.ne, this]
    · by_cases hk : k = j
      · subst hk; simp
      · simp [h, hk]
    · have : k ≠ j := by rintro rfl; exact lt_irrefl _ h
      simp [h.ne', not_lt.2 h.le, not_le.2 h, this]
  have hs := split v
  rw [hsum] at hs
  set P := ∑ k ∈ univ.filter (fun k => a k < a j), N k with hP
  set p := ∑ k ∈ univ.filter (fun k => a k < a j), v k with hp
  set m := ∑ k ∈ univ.filter (fun k => k ≠ j ∧ a k = a j), v k with hm
  set m' := ∑ k ∈ univ.filter (fun k => k ≠ j ∧ a k = a j), N k with hm'
  set r := ∑ k ∈ univ.filter (fun k => a j < a k), v k with hr
  have hpP : p ≤ P := sum_le_sum fun k _ => (hbox k).2
  have hm0 : 0 ≤ m := sum_nonneg fun k _ => (hbox k).1
  have hmm' : m ≤ m' := sum_le_sum fun k _ => (hbox k).2
  have hr0 : 0 ≤ r := sum_nonneg fun k _ => (hbox k).1
  have hlow : v j ≠ 0 → p = P := fun h => sum_congr rfl fun k hk =>
    (hf k j (mem_filter.1 hk).2).resolve_right h
  have hhigh : v j ≠ N j → r = 0 := fun h => sum_eq_zero fun k hk =>
    (hf j k (mem_filter.1 hk).2).resolve_left h
  obtain ⟨hj0, hj1⟩ := hbox j
  have hNj := hN j
  have hgr : greedyAllocation N a V j = max 0 (min (N j) (V - P)) := rfl
  rw [hgr]
  -- the level of `j` is a single group, or it is empty, or it is full
  have hcases : (m = 0 ∧ m' = 0) ∨ V ≤ P ∨ P + (N j + m') ≤ V := by
    by_cases h : ∃ k, k ≠ j ∧ a k = a j
    · obtain ⟨k, hk, hk'⟩ := h
      rcases hT k j hk hk' with h | h
      · exact Or.inr (Or.inl h)
      · rw [splitle] at h; exact Or.inr (Or.inr h)
    · left
      have : univ.filter (fun k => k ≠ j ∧ a k = a j) = ∅ :=
        filter_eq_empty_iff.2 fun k _ hk => h ⟨k, hk⟩
      simp only [hm, hm', this, sum_empty, and_self]
  by_cases h0 : v j = 0
  · have hr' := hhigh (by rw [h0]; exact hNj.ne)
    rcases hcases with ⟨h, -⟩ | h | h
    · rw [h0, max_eq_left]; exact (min_le_right _ _).trans (by linarith)
    · rw [h0, max_eq_left]; exact (min_le_right _ _).trans (by linarith)
    · exfalso; linarith
  · have hp' := hlow h0
    have hjpos : 0 < v j := lt_of_le_of_ne hj0 (Ne.symm h0)
    by_cases h1 : v j = N j
    · rw [min_eq_left (by linarith), max_eq_right hNj.le, h1]
    · have hr' := hhigh h1
      have hlt : v j < N j := lt_of_le_of_ne hj1 h1
      rcases hcases with ⟨h, -⟩ | h | h
      · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; linarith
      · exfalso; linarith
      · exfalso; linarith

/-- A feasible allocation that fills by levels of `a` maximises every linear form
`∑ j, v j * c j` whose coefficients are ordered against `a`. -/
lemma linear_le_of_fillsByLevels {c u : ι → ℝ} (hc : ∀ i k, c k < c i → a i < a k)
    (hv : v ∈ feasibleAllocations N V) (hu : u ∈ feasibleAllocations N V)
    (hf : FillsByLevels N a v) : ∑ j, u j * c j ≤ ∑ j, v j * c j := by
  classical
  by_cases hne : (univ.filter fun j => v j ≠ 0).Nonempty
  · obtain ⟨m, hm, hmin⟩ := exists_min_image _ c hne
    have hm' : v m ≠ 0 := (mem_filter.1 hm).2
    have key : ∀ j, 0 ≤ (v j - u j) * (c j - c m) := by
      intro j
      rcases lt_trichotomy (c j) (c m) with h | h | h
      · have : v j = 0 := by
          by_contra h'
          exact absurd (hmin j (mem_filter.2 ⟨mem_univ j, h'⟩)) (not_le.2 h)
        rw [this]; nlinarith [(hu.1 j).1]
      · rw [h, sub_self, mul_zero]
      · have := (hf j m (hc j m h)).resolve_right hm'
        rw [this]; exact mul_nonneg (sub_nonneg.2 (hu.1 j).2) (sub_nonneg.2 h.le)
    have h1 := sum_nonneg fun j (_ : j ∈ univ) => key j
    have h2 : ∑ j, (v j - u j) * (c j - c m)
        = ∑ j, v j * c j - ∑ j, u j * c j - (∑ j, v j - ∑ j, u j) * c m := by
      rw [← sum_sub_distrib, ← sum_sub_distrib, sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [h2, hv.2, hu.2] at h1
    linarith
  · have hv0 : ∀ j, v j = 0 := fun j => by
      by_contra h; exact hne ⟨j, mem_filter.2 ⟨mem_univ j, h⟩⟩
    have hV : V = 0 := by rw [← hv.2]; exact sum_eq_zero fun j _ => hv0 j
    have hu0 : ∀ j, u j = 0 := fun j =>
      (sum_eq_zero_iff_of_nonneg fun j _ => (hu.1 j).1).1 (hu.2.trans hV) j (mem_univ j)
    simp [hv0, hu0]

/-- The greedy allocation depends only on the order of the index. -/
lemma greedy_congr {a' : ι → ℝ} (h : ∀ i k, a i < a k ↔ a' i < a' k) :
    greedyAllocation N a V = greedyAllocation N a' V := by
  funext j; simp only [greedyAllocation, h]

end greedy

/-! ## Main theorems -/

section main
variable {N : ι → ℝ} {D : Matrix ι ι ℝ}

/-- **Target 1.** There is `b0 > 0` such that for all `b ≥ b0` and every allocation `v` in the box
the final size equations have exactly one solution with all `z j > 0`. (The factors `eps j` may
depend on the group.) -/
theorem existsUnique_positiveSolution {eps : ι → ℝ} (M : IsModel N D eps) :
    ∃ b0 > 0, ∀ b ≥ b0, ∀ v ∈ allocationBox N, ∃! z, IsPositiveSolution N D eps b v z := by
  obtain ⟨b0, h⟩ := exists_threshold M
  refine ⟨max b0 1, by positivity, fun b hb v hv => ?_⟩
  have B := (h b (le_trans (le_max_left _ _) hb)).1
  obtain ⟨z, hz, -⟩ := exists_solution_halfBox M B.b_pos hv B.half
  exact ⟨z, hz, fun y hy => positiveSolution_unique M B.b_pos hv hy hz⟩

/-- **Target 2, general form** with factors `eps j` that may depend on the group: the order is then
the order of `eps j * e j`. The threshold `b0` does not depend on `V` or `v`. -/
theorem optimal_fillsByLevels_general {eps : ι → ℝ} (M : IsModel N D eps) :
    ∃ b0 > 0, ∀ b ≥ b0, ∀ V v, IsOptimalAllocation N D eps b V v →
      ∀ i k, eps i * exposureIndex N D i < eps k * exposureIndex N D k → v i = N i ∨ v k = 0 := by
  obtain ⟨b0, h⟩ := exists_threshold M
  refine ⟨max b0 1, by positivity, fun b hb V v hv => ?_⟩
  obtain ⟨B, hgap⟩ := h b (le_trans (le_max_left _ _) hb)
  exact optimal_fillsByLevels M B hgap hv

/-- **Target 2.** There is `b0`, depending on `N`, `D`, `ε` only, such that for all `b ≥ b0`, every
supply `V` and every optimal allocation `v`: if `e i < e k` then `v i = N i` or `v k = 0`. -/
theorem optimal_fills_by_levels {ε : ℝ} (M : IsModel N D fun _ => ε) :
    ∃ b0 > 0, ∀ b ≥ b0, ∀ V v, IsOptimalAllocation N D (fun _ => ε) b V v →
      ∀ i k, exposureIndex N D i < exposureIndex N D k → v i = N i ∨ v k = 0 := by
  obtain ⟨b0, h0, h⟩ := optimal_fillsByLevels_general M
  exact ⟨b0, h0, fun b hb V v hv i k hik =>
    h b hb V v hv i k (mul_lt_mul_of_pos_left hik (M.eps_pos i))⟩

/-- **Target 3, general form**, with factors `eps j` that may depend on the group. -/
theorem optimal_iff_greedy_general {eps : ι → ℝ} (M : IsModel N D eps) :
    ∃ b0 > 0, ∀ b ≥ b0, ∀ V, 0 < V → V < ∑ j, N j →
      NoTieAtPartialLevel N (fun j => eps j * exposureIndex N D j) V →
      ∀ v, IsOptimalAllocation N D eps b V v ↔
        v = greedyAllocation N (fun j => eps j * exposureIndex N D j) V := by
  obtain ⟨b0, h⟩ := exists_threshold M
  refine ⟨max b0 1, by positivity, fun b hb V hV0 hV1 hT v => ?_⟩
  obtain ⟨B, hgap⟩ := h b (le_trans (le_max_left _ _) hb)
  have key : ∀ w, IsOptimalAllocation N D eps b V w →
      w = greedyAllocation N (fun j => eps j * exposureIndex N D j) V := fun w hw =>
    eq_greedy_of_fillsByLevels M.N_pos hw.1 (optimal_fillsByLevels M B hgap hw) hT
  refine ⟨key v, ?_⟩
  rintro rfl
  obtain ⟨w, hw⟩ := exists_optimalAllocation M B.b_pos B.half hV0.le hV1.le
  rw [← key w hw]; exact hw

/-- **Target 3, one group in the partly filled level.** There is `b0`, depending on `N`, `D`, `ε`
only, such that for all `b ≥ b0` and all `0 < V < ∑ N j` for which no level of `e` with two or more
groups is partly filled, the greedy allocation is an optimal allocation, and the only one. -/
theorem optimal_iff_greedy {ε : ℝ} (M : IsModel N D fun _ => ε) :
    ∃ b0 > 0, ∀ b ≥ b0, ∀ V, 0 < V → V < ∑ j, N j →
      NoTieAtPartialLevel N (exposureIndex N D) V →
      ∀ v, IsOptimalAllocation N D (fun _ => ε) b V v ↔
        v = greedyAllocation N (exposureIndex N D) V := by
  obtain ⟨b0, h0, h⟩ := optimal_iff_greedy_general M
  refine ⟨b0, h0, fun b hb V hV0 hV1 hT v => ?_⟩
  have hε : 0 < ε := by
    by_contra hcon
    have : IsEmpty ι := ⟨fun j => hcon (M.eps_pos j)⟩
    simp at hV1; linarith
  have hlt : ∀ i k, ε * exposureIndex N D i < ε * exposureIndex N D k ↔
      exposureIndex N D i < exposureIndex N D k := fun i k => mul_lt_mul_iff_right₀ hε
  have hle : ∀ i k, ε * exposureIndex N D i ≤ ε * exposureIndex N D k ↔
      exposureIndex N D i ≤ exposureIndex N D k := fun i k => mul_le_mul_iff_right₀ hε
  rw [← greedy_congr (N := N) (V := V) hlt]
  refine h b hb V hV0 hV1 (fun i j hij he => ?_) v
  have := hT i j hij (mul_left_cancel₀ hε.ne' he)
  simpa only [hlt, hle] using this

/-- **Target 3, distinct indices.** If the exposure indices `e j` are pairwise distinct, there is
`b0`, depending on `N`, `D`, `ε` only, such that for all `b ≥ b0` and all `0 < V < ∑ N j` the greedy
allocation (lowest `e j` first) is an optimal allocation, and the only one. -/
theorem optimal_iff_greedy_of_injective {ε : ℝ} (M : IsModel N D fun _ => ε)
    (hinj : Function.Injective (exposureIndex N D)) :
    ∃ b0 > 0, ∀ b ≥ b0, ∀ V, 0 < V → V < ∑ j, N j →
      ∀ v, IsOptimalAllocation N D (fun _ => ε) b V v ↔
        v = greedyAllocation N (exposureIndex N D) V := by
  obtain ⟨b0, h0, h⟩ := optimal_iff_greedy M
  exact ⟨b0, h0, fun b hb V hV0 hV1 => h b hb V hV0 hV1 fun i j hij he => absurd (hinj he) hij⟩

/-- **Target 3, spelled out**: under the same assumptions the greedy allocation is feasible and has
a positive solution, and its total is strictly smaller than the total of every positive solution
of every other feasible allocation. -/
theorem greedy_strictly_best_of_injective {ε : ℝ} (M : IsModel N D fun _ => ε)
    (hinj : Function.Injective (exposureIndex N D)) :
    ∃ b0 > 0, ∀ b ≥ b0, ∀ V, 0 < V → V < ∑ j, N j →
      greedyAllocation N (exposureIndex N D) V ∈ feasibleAllocations N V ∧
      ∃ z, IsPositiveSolution N D (fun _ => ε) b (greedyAllocation N (exposureIndex N D) V) z ∧
        ∀ v' ∈ feasibleAllocations N V, v' ≠ greedyAllocation N (exposureIndex N D) V →
          ∀ z', IsPositiveSolution N D (fun _ => ε) b v' z' → ∑ j, z j < ∑ j, z' j := by
  obtain ⟨b0, h0, h⟩ := optimal_iff_greedy_of_injective M hinj
  refine ⟨b0, h0, fun b hb V hV0 hV1 => ?_⟩
  obtain ⟨hfeas, z, hz, hopt⟩ := (h b hb V hV0 hV1 _).2 rfl
  refine ⟨hfeas, z, hz, fun v' hv' hne z' hz' => ?_⟩
  refine lt_of_le_of_ne (hopt v' hv' z' hz') fun heq => hne ((h b hb V hV0 hV1 v').1 ?_)
  exact ⟨hv', z', hz', fun w hw y hy => heq ▸ hopt w hw y hy⟩

/-- **Every optimum solves the linear problem, ties allowed.** For all `b ≥ b0` every optimal
allocation maximises the linear form `∑ j, v j * exp(-ε b e_j)` over the feasible allocations. -/
theorem optimal_maximises_linear {ε : ℝ} (M : IsModel N D fun _ => ε) :
    ∃ b0 > 0, ∀ b ≥ b0, ∀ V v, IsOptimalAllocation N D (fun _ => ε) b V v →
      ∀ u ∈ feasibleAllocations N V,
        ∑ j, u j * Real.exp (-(ε * b * exposureIndex N D j))
          ≤ ∑ j, v j * Real.exp (-(ε * b * exposureIndex N D j)) := by
  obtain ⟨b0, h0, h⟩ := optimal_fills_by_levels M
  refine ⟨b0, h0, fun b hb V v hv u hu => ?_⟩
  refine linear_le_of_fillsByLevels (fun i k hik => ?_) hv.1 hu (h b hb V v hv)
  have h1 := neg_lt_neg_iff.1 (Real.exp_lt_exp.1 hik)
  exact lt_of_mul_lt_mul_left h1 (mul_pos (M.eps_pos i) (h0.trans_le hb)).le

/-- For groups numbered in strictly increasing order of the index, the greedy allocation is the
usual formula: group `j` gets `V - (N_1 + ... + N_{j-1})`, cut off at `0` and at `N j`. -/
theorem greedyAllocation_fin {n : ℕ} (N a : Fin n → ℝ) (ha : StrictMono a) (V : ℝ) (j : Fin n) :
    greedyAllocation N a V j = max 0 (min (N j) (V - ∑ k ∈ univ.filter (· < j), N k)) := by
  simp only [greedyAllocation, ha.lt_iff_lt]

end main

/-! ## The tie example -/

section tie

/-- Two groups of size `1/2`. -/
noncomputable def tieN : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Each group has contact with the other one only. -/
def tieD : Matrix (Fin 2) (Fin 2) ℝ := !![0, 2; 2, 0]

/-- The common factor `ε = 1/5`. -/
noncomputable def tieEps : Fin 2 → ℝ := fun _ => 1 / 5

lemma tie_exposure_zero (z : Fin 2 → ℝ) : exposure tieD z 0 = 2 * z 1 := by
  simp [exposure, tieD, Fin.sum_univ_two]

lemma tie_exposure_one (z : Fin 2 → ℝ) : exposure tieD z 1 = 2 * z 0 := by
  simp [exposure, tieD, Fin.sum_univ_two]

/-- Both exposure indices are equal to `1`: a tie. -/
theorem tie_index (j : Fin 2) : exposureIndex tieN tieD j = 1 := by
  fin_cases j
  · simp [exposureIndex, tie_exposure_zero, tieN]
  · simp [exposureIndex, tie_exposure_one, tieN]

theorem tie_isModel : IsModel tieN tieD tieEps where
  N_pos j := by fin_cases j <;> norm_num [tieN]
  D_nonneg j k := by fin_cases j <;> fin_cases k <;> norm_num [tieD]
  index_pos j := by rw [tie_index]; norm_num
  eps_pos j := by norm_num [tieEps]
  eps_lt_one j := by norm_num [tieEps]

/-- `exp t ≤ 1 + 2 t` on `[0, 1]`. -/
lemma exp_le_one_add_two_mul {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : Real.exp t ≤ 1 + 2 * t := by
  have h := convexOn_exp.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ 0) h0 (by linarith : 0 ≤ 1 - t)
    (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  nlinarith [Real.exp_one_lt_d9]

/-- `b exp(-b/10) ≤ 1` for `b ≥ 36`. -/
lemma tie_decay {b : ℝ} (hb : 36 ≤ b) : b * Real.exp (-(b / 10)) ≤ 1 := by
  have h1 : (36 : ℝ) ≤ Real.exp (18 / 5) := by
    have h2 : (36 : ℝ) ^ 5 ≤ Real.exp (18 / 5) ^ 5 := by
      rw [← Real.exp_nat_mul, show ((5 : ℕ) : ℝ) * (18 / 5) = ((18 : ℕ) : ℝ) * 1 by norm_num,
        Real.exp_nat_mul]
      calc (36 : ℝ) ^ 5 ≤ 2.7182818283 ^ 18 := by norm_num
        _ ≤ Real.exp 1 ^ 18 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 18
    exact le_of_pow_le_pow_left₀ (by norm_num) (Real.exp_pos _).le h2
  have h3 : b ≤ Real.exp (b / 10) := by
    have h4 : Real.exp (b / 10) = Real.exp (18 / 5) * Real.exp ((b - 36) / 10) := by
      rw [← Real.exp_add]; congr 1; ring
    have h5 := Real.add_one_le_exp ((b - 36) / 10)
    rw [h4]
    nlinarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; exact h3

lemma tie_halfBox {b : ℝ} (hb : 36 ≤ b) : HalfBoxCondition tieN tieD tieEps b := by
  intro j
  rw [tie_index, show tieEps j * b * (1 / 2) = b / 10 by simp only [tieEps]; ring]
  have := tie_decay hb
  have := Real.exp_pos (-(b / 10))
  nlinarith

/-- Existence and uniqueness in the example with the explicit threshold `36`. -/
theorem tie_existsUnique {b : ℝ} (hb : 36 ≤ b) {v : Fin 2 → ℝ} (hv : v ∈ allocationBox tieN) :
    ∃! z, IsPositiveSolution tieN tieD tieEps b v z := by
  have hb0 : 0 < b := by linarith
  obtain ⟨z, hz, -⟩ := exists_solution_halfBox tie_isModel hb0 hv (tie_halfBox hb)
  exact ⟨z, hz, fun y hy => positiveSolution_unique tie_isModel hb0 hv hy hz⟩

/-- The equations of the example in the survivors `S = 1/2 - z`. -/
lemma tie_equations {b : ℝ} {v z : Fin 2 → ℝ}
    (hz : IsPositiveSolution tieN tieD tieEps b v z) :
    1 / 2 - z 0 = (1 / 2 - v 0) * (Real.exp (-b) * Real.exp (2 * b * (1 / 2 - z 1)))
        + v 0 * (Real.exp (-(b / 5)) * Real.exp (2 * b / 5 * (1 / 2 - z 1))) ∧
    1 / 2 - z 1 = (1 / 2 - v 1) * (Real.exp (-b) * Real.exp (2 * b * (1 / 2 - z 0)))
        + v 1 * (Real.exp (-(b / 5)) * Real.exp (2 * b / 5 * (1 / 2 - z 0))) := by
  have h0 := hz.1 0
  have h1 := hz.1 1
  rw [tie_exposure_zero] at h0
  rw [tie_exposure_one] at h1
  have n0 : tieN 0 = 1 / 2 := rfl
  have n1 : tieN 1 = 1 / 2 := rfl
  rw [n0] at h0
  rw [n1] at h1
  constructor
  · rw [h0, ← Real.exp_add, ← Real.exp_add]; simp only [tieEps]; congr 3 <;> ring
  · rw [h1, ← Real.exp_add, ← Real.exp_add]; simp only [tieEps]; congr 3 <;> ring

/-- Lower bound for the survivors of the equal split. -/
lemma tie_lower {b x y S T : ℝ} (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (h1 : S = 1 / 4 * (x * Real.exp (2 * b * T)) + 1 / 4 * (y * Real.exp (2 * b / 5 * T)))
    (h2 : T = 1 / 4 * (x * Real.exp (2 * b * S)) + 1 / 4 * (y * Real.exp (2 * b / 5 * S))) :
    (x + y) / 2 + b / 20 * y ^ 2 ≤ S + T := by
  have low : ∀ U : ℝ, 0 ≤ U → (x + y) / 4 + b / 10 * y * U
      ≤ 1 / 4 * (x * Real.exp (2 * b * U)) + 1 / 4 * (y * Real.exp (2 * b / 5 * U)) := by
    intro U hU
    have a1 : 1 ≤ Real.exp (2 * b * U) := Real.one_le_exp (by positivity)
    have a2 := Real.add_one_le_exp (2 * b / 5 * U)
    have a3 := mul_le_mul_of_nonneg_left a1 hx.le
    have a4 := mul_le_mul_of_nonneg_left a2 hy.le
    nlinarith
  have l1 := low T hT
  have l2 := low S hS
  rw [← h1] at l1
  rw [← h2] at l2
  have hby : 0 < b / 10 * y := by positivity
  have k1 : y / 4 ≤ S := by nlinarith [mul_nonneg hby.le hT]
  have k2 : y / 4 ≤ T := by nlinarith [mul_nonneg hby.le hS]
  nlinarith [mul_le_mul_of_nonneg_left k1 hby.le, mul_le_mul_of_nonneg_left k2 hby.le]

/-- Upper bound for the survivors when one group gets everything; `S` is that group. -/
lemma tie_upper {b x y S T : ℝ} (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hS1 : 2 * b * S ≤ 1) (hT1 : 2 * b * T ≤ 1)
    (h1 : S = 1 / 2 * (y * Real.exp (2 * b / 5 * T)))
    (h2 : T = 1 / 2 * (x * Real.exp (2 * b * S))) :
    S + T ≤ (x + y) / 2 + 8 * b * x * y := by
  have hbT : 0 ≤ b * T := by positivity
  have hbS : 0 ≤ b * S := by positivity
  have a1 := exp_le_one_add_two_mul (t := 2 * b / 5 * T) (by positivity) (by linarith)
  have a2 := exp_le_one_add_two_mul (t := 2 * b * S) (by positivity) hS1
  have b1 := mul_le_mul_of_nonneg_left a1 hy.le
  have b2 := mul_le_mul_of_nonneg_left a2 hx.le
  have c1 : S ≤ 3 / 2 * y := by nlinarith
  have c2 : T ≤ 3 / 2 * x := by nlinarith
  have d1 : b * y * T ≤ b * y * (3 / 2 * x) := mul_le_mul_of_nonneg_left c2 (by positivity)
  have d2 : b * x * S ≤ b * x * (3 / 2 * y) := mul_le_mul_of_nonneg_left c1 (by positivity)
  have : 0 < b * x * y := by positivity
  nlinarith

/-- **Target 4, the tie example.** `N = (1/2, 1/2)`, `D = [[0,2],[2,0]]`, `V = 1/2`, `ε = 1/5`.
For every `b ≥ 36` the equal split `(1/4, 1/4)` has a strictly smaller total of the final sizes
than `(1/2, 0)` and than `(0, 1/2)`. -/
theorem tie_equal_split_better {b : ℝ} (hb : 36 ≤ b) {z z₁ z₂ : Fin 2 → ℝ}
    (hz : IsPositiveSolution tieN tieD tieEps b ![1 / 4, 1 / 4] z)
    (hz₁ : IsPositiveSolution tieN tieD tieEps b ![1 / 2, 0] z₁)
    (hz₂ : IsPositiveSolution tieN tieD tieEps b ![0, 1 / 2] z₂) :
    ∑ j, z j < ∑ j, z₁ j ∧ ∑ j, z j < ∑ j, z₂ j := by
  have hb0 : 0 < b := by linarith
  have hh := tie_halfBox hb
  have box0 : (![1 / 4, 1 / 4] : Fin 2 → ℝ) ∈ allocationBox tieN := by
    intro j; fin_cases j <;> norm_num [tieN]
  have box1 : (![1 / 2, 0] : Fin 2 → ℝ) ∈ allocationBox tieN := by
    intro j; fin_cases j <;> norm_num [tieN]
  have box2 : (![0, 1 / 2] : Fin 2 → ℝ) ∈ allocationBox tieN := by
    intro j; fin_cases j <;> norm_num [tieN]
  -- all survivors lie between `0` and `1 / (2 b)`
  have small : ∀ {v y : Fin 2 → ℝ}, v ∈ allocationBox tieN →
      IsPositiveSolution tieN tieD tieEps b v y → ∀ j,
      0 ≤ 1 / 2 - y j ∧ 2 * b * (1 / 2 - y j) ≤ 1 := by
    intro v y hv hy j
    have n : tieN j = 1 / 2 := by fin_cases j <;> rfl
    have h1 := (positiveSolution_halfBox tie_isModel hb0 hv hh hy j).2
    have h2 := survivors_le tie_isModel hb0 hv hh hy j
    rw [tie_index, n, show tieEps j * b * (1 / 2) = b / 10 by simp only [tieEps]; ring] at h2
    rw [n] at h1
    have h3 := tie_decay hb
    exact ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_left h2 hb0.le]⟩
  have hx := Real.exp_pos (-b)
  have hy := Real.exp_pos (-(b / 5))
  -- `160 exp(-b) < exp(-b/5)`
  have hxy : 160 * Real.exp (-b) < Real.exp (-(b / 5)) := by
    have h1 : Real.exp (-(b / 5)) = Real.exp (-b) * Real.exp (4 * b / 5) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ 4 * b / 5)
    have h3 : 160 < Real.exp (4 * b / 5) := by nlinarith
    rw [h1]; nlinarith
  obtain ⟨e0, e1⟩ := tie_equations hz
  obtain ⟨f0, f1⟩ := tie_equations hz₁
  obtain ⟨g0, g1⟩ := tie_equations hz₂
  norm_num at e0 e1 f0 f1 g0 g1
  have L := tie_lower hb0 hx hy (small box0 hz 0).1 (small box0 hz 1).1
    (by linarith) (by linarith)
  have U1 := tie_upper hb0 hx hy (small box1 hz₁ 0).1 (small box1 hz₁ 1).1
    (small box1 hz₁ 0).2 (small box1 hz₁ 1).2 (by linarith) (by linarith)
  have U2 := tie_upper hb0 hx hy (small box2 hz₂ 1).1 (small box2 hz₂ 0).1
    (small box2 hz₂ 1).2 (small box2 hz₂ 0).2 (by linarith) (by linarith)
  have hby : 0 < b * Real.exp (-(b / 5)) := mul_pos hb0 hy
  have gap := mul_lt_mul_of_pos_left hxy hby
  simp only [Fin.sum_univ_two]
  constructor <;> nlinarith

/-- In the example neither of the two allocations that fill one group first is optimal, for every
`b ≥ 36`. -/
theorem tie_corners_not_optimal {b : ℝ} (hb : 36 ≤ b) :
    ¬ IsOptimalAllocation tieN tieD tieEps b (1 / 2) ![1 / 2, 0] ∧
    ¬ IsOptimalAllocation tieN tieD tieEps b (1 / 2) ![0, 1 / 2] := by
  have box0 : (![1 / 4, 1 / 4] : Fin 2 → ℝ) ∈ allocationBox tieN := by
    intro j; fin_cases j <;> norm_num [tieN]
  have box1 : (![1 / 2, 0] : Fin 2 → ℝ) ∈ allocationBox tieN := by
    intro j; fin_cases j <;> norm_num [tieN]
  have box2 : (![0, 1 / 2] : Fin 2 → ℝ) ∈ allocationBox tieN := by
    intro j; fin_cases j <;> norm_num [tieN]
  have feas : (![1 / 4, 1 / 4] : Fin 2 → ℝ) ∈ feasibleAllocations tieN (1 / 2) :=
    ⟨box0, by norm_num [Fin.sum_univ_two]⟩
  obtain ⟨z, hz, -⟩ := tie_existsUnique hb box0
  obtain ⟨z₁, hz₁, -⟩ := tie_existsUnique hb box1
  obtain ⟨z₂, hz₂, -⟩ := tie_existsUnique hb box2
  constructor
  · rintro ⟨-, y, hy, hopt⟩
    exact absurd (hopt _ feas z hz) (not_le.2 (tie_equal_split_better hb hz hy hz₂).1)
  · rintro ⟨-, y, hy, hopt⟩
    exact absurd (hopt _ feas z hz) (not_le.2 (tie_equal_split_better hb hz hz₁ hy).2)

end tie

end LeakyAllocation

#print axioms LeakyAllocation.positiveSolution_unique
#print axioms LeakyAllocation.existsUnique_positiveSolution
#print axioms LeakyAllocation.exchange_strict
#print axioms LeakyAllocation.optimal_fillsByLevels_general
#print axioms LeakyAllocation.optimal_fills_by_levels
#print axioms LeakyAllocation.optimal_iff_greedy_general
#print axioms LeakyAllocation.optimal_iff_greedy
#print axioms LeakyAllocation.optimal_iff_greedy_of_injective
#print axioms LeakyAllocation.greedy_strictly_best_of_injective
#print axioms LeakyAllocation.optimal_maximises_linear
#print axioms LeakyAllocation.greedyAllocation_fin
#print axioms LeakyAllocation.tie_index
#print axioms LeakyAllocation.tie_isModel
#print axioms LeakyAllocation.tie_existsUnique
#print axioms LeakyAllocation.tie_equal_split_better
#print axioms LeakyAllocation.tie_corners_not_optimal
