import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Filter Matrix Topology
namespace SquareOctagon
noncomputable section

section Finite
variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℝ}

theorem moment (h : T.IsHermitian) {k : ℕ} (hk : Even k) :
    (T ^ k).trace = ∑ i, |h.eigenvalues i| ^ k := by
  conv_lhs =>
    rw [h.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
        trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, diagonal_pow, trace_diagonal]
  simp only [RCLike.ofReal_real_eq_id, Function.comp_apply, id_eq, Pi.pow_apply, hk.pow_abs]

theorem finiteStrip (h : T.IsHermitian) (r : ℝ)
    (dom : ∀ i, |h.eigenvalues i| ≤ r)
    (att : ∃ i, |h.eigenvalues i| = r) :
    0 ≤ (T^22).trace ∧ r^24 ≤ (T^24).trace ∧
      (T^24).trace ≤ r^2 * (T^22).trace := by
  rw [moment h (show Even 22 from ⟨11,rfl⟩), moment h (show Even 24 from ⟨12,rfl⟩)]
  obtain ⟨j,hj⟩ := att
  refine ⟨Finset.sum_nonneg (fun i _ => by positivity), ?_, ?_⟩
  · rw [← hj]
    exact Finset.single_le_sum (f := fun i => |h.eigenvalues i|^24)
      (fun i _ => by positivity) (Finset.mem_univ j)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [show 24 = 2 + 22 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (dom i) 2)
      (by positivity)

def total (B : Matrix ι ι ℝ) (m : ℕ) : ℝ := ∑ i, ((B ^ m) *ᵥ (1 : ι → ℝ)) i

omit [DecidableEq ι] in
theorem positive_mono (B : Matrix ι ι ℝ) (hB : ∀ i j, 0 ≤ B i j)
    {x y : ι → ℝ} (hxy : x ≤ y) : B *ᵥ x ≤ B *ᵥ y := by
  intro i
  simp only [mulVec_apply, dotProduct]
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hxy j) (hB i j))

theorem majorize [Nonempty ι] (B : Matrix ι ι ℝ) (hB : ∀ i j, 0 ≤ B i j)
    (v : ι → ℝ) (hv : ∀ i, 0 < v i) (a : ℝ) (ha : 0 ≤ a)
    (h : B *ᵥ v ≤ a • v) :
    ∃ C : ℝ, 0 < C ∧ ∀ m, total B m ≤ a^m * C := by
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  let u := (v j)⁻¹ • v
  have hu : ∀ i, 1 ≤ u i := by
    intro i
    change 1 ≤ (v j)⁻¹ * v i
    rw [inv_mul_eq_div]
    exact (one_le_div (hv j)).mpr (hj i (Finset.mem_univ i))
  have step : B *ᵥ u ≤ a • u := by
    unfold u
    rw [mulVec_smul, smul_comm a]
    intro i
    exact mul_le_mul_of_nonneg_left (h i) (inv_nonneg.mpr (hv j).le)
  have aux (m : ℕ) : (B^m) *ᵥ (1 : ι → ℝ) ≤ a^m • u := by
    induction m with
    | zero => simpa only [pow_zero, one_mulVec, one_smul] using (show (1 : ι → ℝ) ≤ u from hu)
    | succ m ih =>
      rw [pow_succ' B, ← mulVec_mulVec, pow_succ, mul_smul]
      refine le_trans (positive_mono B hB ih) ?_
      rw [mulVec_smul]
      exact fun i => mul_le_mul_of_nonneg_left (step i) (pow_nonneg ha m)
  refine ⟨∑ i, u i, Finset.sum_pos (fun i _ => lt_of_lt_of_le zero_lt_one (hu i))
    Finset.univ_nonempty, fun m => ?_⟩
  rw [total, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => aux m i)

theorem minorize [Nonempty ι] (B : Matrix ι ι ℝ) (hB : ∀ i j, 0 ≤ B i j)
    (v : ι → ℝ) (hv : ∀ i, 0 < v i) (a : ℝ) (ha : 0 ≤ a)
    (h : a • v ≤ B *ᵥ v) (m : ℕ) : a^m ≤ total B m := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  let u := (v j)⁻¹ • v
  have hu : ∀ i, u i ≤ 1 := by
    intro i
    change (v j)⁻¹ * v i ≤ 1
    rw [inv_mul_eq_div]
    exact (div_le_one (hv j)).mpr (hj i (Finset.mem_univ i))
  have step : a • u ≤ B *ᵥ u := by
    unfold u
    rw [mulVec_smul, smul_comm a]
    exact fun i => mul_le_mul_of_nonneg_left (h i) (inv_nonneg.mpr (hv j).le)
  have aux : a^m • u ≤ (B^m) *ᵥ (1 : ι → ℝ) := by
    induction m with
    | zero => simpa only [pow_zero, one_mulVec, one_smul] using (show u ≤ (1 : ι → ℝ) from hu)
    | succ m ih =>
      rw [pow_succ' B, ← mulVec_mulVec, pow_succ, mul_smul]
      refine le_trans ?_ (positive_mono B hB ih)
      rw [mulVec_smul]
      exact fun i => mul_le_mul_of_nonneg_left (step i) (pow_nonneg ha m)
  have hj' : u j = 1 := inv_mul_cancel₀ (hv j).ne'
  calc
    a^m = a^m * u j := by rw [hj', mul_one]
    _ ≤ ∑ i, a^m * u i := by
      apply Finset.single_le_sum (f := fun i => a^m * u i) _ (Finset.mem_univ j)
      exact fun i _ => mul_nonneg (pow_nonneg ha m)
        (mul_nonneg (inv_nonneg.mpr (hv j).le) (hv i).le)
    _ ≤ total B m := Finset.sum_le_sum (fun i _ => aux i)

end Finite

def root (x : ℝ) (m : ℕ) := x ^ (m : ℝ)⁻¹

theorem vanish (C : ℝ) (hC : 0 < C) :
    Tendsto (fun m => root C m) atTop (𝓝 1) := by
  have h : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa only [root, Real.rpow_zero] using
    (tendsto_const_nhds (x := C)).rpow h (Or.inl hC.ne')

theorem limiting {a b c η : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (r : ℕ → ℝ) (hr : ∀ m, 0 ≤ r m)
    (lim : Tendsto (fun m => root (r m) m) atTop (𝓝 (η^4)))
    (x y : ℕ → ℝ)
    (hx : ∃ C : ℝ, 0 < C ∧ ∀ m, x m ≤ a^m * C)
    (hy : ∃ C : ℝ, 0 < C ∧ ∀ m, y m ≤ c^m * C)
    (hz : ∀ m, b^m ≤ y m)
    (hs : ∀ m, 0 < m → 0 ≤ x m ∧ r m ^ 24 ≤ y m ∧ y m ≤ r m ^ 2 * x m) :
    b ≤ η^8 * a ∧ η^96 ≤ c := by
  obtain ⟨C,hC,hx⟩ := hx
  obtain ⟨D,hD,hy⟩ := hy
  constructor
  · have H := ((lim.pow 2).mul (tendsto_const_nhds (x:=a))).mul (vanish C hC)
    rw [mul_one, ← pow_mul] at H
    refine ge_of_tendsto H (eventually_atTop.2 ⟨1, fun m hm => ?_⟩)
    have h := (hs m hm).2.2
    have k := (hz m).trans (h.trans (mul_le_mul_of_nonneg_left (hx m) (sq_nonneg _)))
    rw [← mul_assoc] at k
    have L := Real.rpow_le_rpow (pow_nonneg hb m) k (show 0 ≤ (m:ℝ)⁻¹ by positivity)
    rw [Real.pow_rpow_inv_natCast hb (Nat.ne_of_gt hm),
        Real.mul_rpow (by positivity) hC.le, Real.mul_rpow (sq_nonneg _) (pow_nonneg ha _),
        Real.pow_rpow_inv_natCast ha (Nat.ne_of_gt hm),
        ← Real.rpow_natCast_mul (hr m), mul_comm (↑(2:ℕ) : ℝ),
        Real.rpow_mul_natCast (hr m)] at L
    exact L
  · have H := (tendsto_const_nhds (x:=c)).mul (vanish D hD)
    rw [mul_one] at H
    have J := lim.pow 24
    rw [← pow_mul] at J
    refine le_of_tendsto_of_tendsto J H (eventually_atTop.2 ⟨1, fun m hm => ?_⟩)
    have k := (hs m hm).2.1.trans (hy m)
    have L := Real.rpow_le_rpow (pow_nonneg (hr m) 24) k (show 0 ≤ (m:ℝ)⁻¹ by positivity)
    rw [Real.mul_rpow (pow_nonneg hc _) hD.le, Real.pow_rpow_inv_natCast hc (Nat.ne_of_gt hm),
        ← Real.rpow_natCast_mul (hr m), mul_comm (↑(24:ℕ) : ℝ),
        Real.rpow_mul_natCast (hr m)] at L
    exact L

def A : ℕ := 5474461953031890405055583220621941215
def B : ℕ := 181973792224554447125250674890650949927
def C : ℕ := 181973792224554447125250674890738092641
def L : ℕ := 1549560101335769447091537724760
def U : ℕ := 1549560101335769447091538174606
def D : ℕ := 10^30
def S : ℕ := 10^20

theorem lowInt : L^8 * A < B * D^8 := by decide +kernel
theorem highInt : C * D^96 < U^96 * S := by decide +kernel

theorem endpoints (η : ℝ) (hη : 0 ≤ η)
    (lo : (B : ℝ) / S ≤ η^8 * (A / (S : ℝ))) (hi : η^96 ≤ (C : ℝ) / S) :
    (L : ℝ) / D < η ∧ η < (U : ℝ) / D := by
  have hD : (0:ℝ) < D := Nat.cast_pos.mpr (by decide +kernel)
  have hS : (0:ℝ) < S := Nat.cast_pos.mpr (by decide +kernel)
  constructor
  · refine lt_of_pow_lt_pow_left₀ 8 hη ?_
    have hA : (0:ℝ) ≤ A / (S : ℝ) := by positivity
    refine lt_of_mul_lt_mul_right (lt_of_lt_of_le ?_ lo) hA
    rw [div_pow, ← mul_div_assoc, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hS,
      div_lt_iff₀ (pow_pos hD 8)]
    simpa only [Nat.cast_mul, Nat.cast_pow] using (Nat.cast_lt (α := ℝ)).mpr lowInt
  · refine lt_of_pow_lt_pow_left₀ 96 (by positivity) (lt_of_le_of_lt hi ?_)
    rw [div_pow, div_lt_div_iff₀ hS (pow_pos hD 96)]
    simpa only [Nat.cast_mul, Nat.cast_pow] using (Nat.cast_lt (α := ℝ)).mpr highInt

/-- The finite hypotheses supplied by each closed strip. -/
structure Witness (ι : Type) [Fintype ι] [DecidableEq ι] (z : ℕ → ℝ) where
  M : Matrix ι ι ℝ
  nonneg : ∀ i j, 0 ≤ M i j
  v : ι → ℝ
  pos : ∀ i, 0 < v i
  count : ∀ m, 0 < m → z m = total M m

/-- Trace identity and spectral radius data on the free side. -/
def Free (r x y : ℝ) : Prop :=
  ∃ (n : ℕ) (T : Matrix (Fin n) (Fin n) ℝ) (h : T.IsHermitian),
    (∀ i, |h.eigenvalues i| ≤ r) ∧ (∃ i, |h.eigenvalues i| = r) ∧
    x = (T^22).trace ∧ y = (T^24).trace

theorem certified
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (η : ℝ) (hη : 0 ≤ η) (r x y : ℕ → ℝ) (hr : ∀ m, 0 ≤ r m)
    (lim : Tendsto (fun m => root (r m) m) atTop (𝓝 (η^4)))
    (free : ∀ m, 0 < m → Free (r m) (x m) (y m))
    (p : Witness ι x) (q : Witness κ y)
    (p22 : p.M *ᵥ p.v ≤ ((A : ℝ)/S) • p.v)
    (q24 : ((B : ℝ)/S) • q.v ≤ q.M *ᵥ q.v)
    (p24 : q.M *ᵥ q.v ≤ ((C : ℝ)/S) • q.v) :
    (L : ℝ) / D < η ∧ η < (U : ℝ) / D := by
  have hx := majorize p.M p.nonneg p.v p.pos _ (by positivity) p22
  have hy := majorize q.M q.nonneg q.v q.pos _ (by positivity) p24
  have hz := minorize q.M q.nonneg q.v q.pos _ (by positivity) q24
  have hs (m : ℕ) (hm : 0 < m) := free m hm
  have hs' (m : ℕ) (hm : 0 < m) :
      0 ≤ total p.M m ∧ r m ^ 24 ≤ total q.M m ∧ total q.M m ≤ r m ^ 2 * total p.M m := by
    obtain ⟨n,T,h,h₁,h₂,h₃,h₄⟩ := hs m hm
    rw [← p.count m hm, ← q.count m hm, h₃,h₄]
    exact finiteStrip h (r m) h₁ h₂
  have H := limiting (by positivity) (by positivity) (by positivity) r hr lim
    (total p.M) (total q.M) hx hy hz hs'
  exact endpoints η hη H.1 H.2

#print axioms lowInt
#print axioms highInt
#print axioms certified

section Rectangles
variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℝ}

theorem powers_nonneg (hT : ∀ i j, 0 ≤ T i j) (n : ℕ) (i j : ι) :
    0 ≤ (T^n) i j := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split <;> simp
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hT i k) (ih k)

theorem rectangle (h : T.IsHermitian) (hT : ∀ i j, 0 ≤ T i j)
    (r : ℝ) (hr : 0 ≤ r) (dom : ∀ i, |h.eigenvalues i| ≤ r)
    (att : ∃ i, |h.eigenvalues i| = r) (n : ℕ) :
    r ^ n ≤ total T n ∧ total T n ≤ (Fintype.card ι : ℝ)^2 * r^n := by
  let d := (Fintype.card ι : ℝ)
  let a := fun ij : ι × ι => (T^n) ij.1 ij.2
  have ha (ij) : 0 ≤ a ij := powers_nonneg hT n _ _
  have ti : total T n = ∑ ij, a ij := by
    rw [Fintype.sum_prod_type]
    simp only [total, mulVec_apply, dotProduct, row_apply, Pi.one_apply, mul_one, a]
  have sqi : ∑ ij, a ij ^ 2 = ∑ i, |h.eigenvalues i| ^ (n+n) := by
    rw [← moment h (show Even (n+n) from ⟨n,rfl⟩), pow_add, Fintype.sum_prod_type]
    simp only [trace, diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have symm : (T^n) j i = (T^n) i j := (h.pow n).apply i j
    simp only [a, sq, symm]
  have hn : 0 ≤ ∑ ij, a ij := Finset.sum_nonneg (fun ij _ => ha ij)
  rw [ti]
  constructor
  · apply (pow_le_pow_iff_left₀ (pow_nonneg hr n) hn (show 2 ≠ 0 by decide)).mp
    refine le_trans ?_ (Finset.sum_sq_le_sq_sum_of_nonneg (fun ij _ => ha ij))
    rw [sqi, sq, ← pow_add]
    obtain ⟨j,hj⟩ := att
    rw [← hj]
    exact Finset.single_le_sum (f := fun i => |h.eigenvalues i| ^ (n+n))
      (fun i _ => by positivity) (Finset.mem_univ j)
  · have hd : 1 ≤ d := by
      obtain ⟨i,_⟩ := att
      unfold d
      exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (Nonempty.intro i)))
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι × ι => (1:ℝ)) a
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Fintype.card_prod, Nat.cast_mul] at cs
    rw [sqi] at cs
    have e : ∑ i, |h.eigenvalues i| ^ (n+n) ≤ d * r^(n+n) := by
      simpa only [d, Finset.card_univ, nsmul_eq_mul] using
        (Finset.sum_le_card_nsmul Finset.univ (fun i => |h.eigenvalues i| ^ (n+n)) (r^(n+n))
          (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (dom i) _))
    apply (pow_le_pow_iff_left₀ hn (by positivity) (show 2 ≠ 0 by decide)).mp
    refine cs.trans ((mul_le_mul_of_nonneg_left e (by positivity)).trans ?_)
    rw [pow_add]
    change d * d * (d * (r^n * r^n)) ≤ (d^2 * r^n)^2
    calc
      _ ≤ d * d * (d * (r^n * r^n)) * d := le_mul_of_one_le_right (by positivity) hd
      _ = _ := by ring

end Rectangles

/-- All the graph identities needed on the free side, including state dimension. -/
structure Family (f : ℕ → ℕ → ℝ) (r x y : ℕ → ℝ) : Prop where
  rot : ∀ m n, 0 < m → 0 < n → f m n = f n m
  pos : ∀ m, 0 < r m
  strip : ∀ m, 0 < m → ∃ (T : Matrix (Fin (3^m)) (Fin (3^m)) ℝ)
      (h : T.IsHermitian), (∀ i j, 0 ≤ T i j) ∧
      (∀ i, |h.eigenvalues i| ≤ r m) ∧ (∃ i, |h.eigenvalues i| = r m) ∧
      x m = (T^22).trace ∧ y m = (T^24).trace ∧ ∀ n, 0 < n → f m n = total T n

def rate (r : ℕ → ℝ) (m : ℕ) := Real.log (r m) / m
def perCell (f : ℕ → ℕ → ℝ) (m n : ℕ) := Real.log (f m n) / (m * (n : ℝ))
def err (n : ℕ) := 2 * Real.log 3 / n

variable {f : ℕ → ℕ → ℝ} {r x y : ℕ → ℝ}

theorem logBounds (h : Family f r x y) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    0 < f m n ∧ rate r m ≤ perCell f m n ∧ perCell f m n ≤ rate r m + err n := by
  obtain ⟨T,ht,hT,dom,att,_,_,hf⟩ := h.strip m hm
  have H := rectangle ht hT (r m) (h.pos m).le dom att n
  rw [← hf n hn, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at H
  have hp := lt_of_lt_of_le (pow_pos (h.pos m) n) H.1
  have hl := Real.log_le_log (pow_pos (h.pos m) n) H.1
  have hu := Real.log_le_log hp H.2
  rw [Real.log_pow] at hl
  rw [Real.log_mul (by positivity) (by exact (pow_pos (h.pos m) n).ne'),
    Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hu
  refine ⟨hp,?_,?_⟩
  · unfold perCell rate
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) hl
    field_simp
  · unfold perCell rate err
    rw [div_le_iff₀ (by positivity)]
    refine le_trans hu (le_of_eq ?_)
    field_simp
    ring

theorem decay : Tendsto err atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem stripConverges (h : Family f r x y) :
    ∃ p : ℝ, Tendsto (rate r) atTop (𝓝 p) := by
  have cross (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
      rate r m ≤ rate r n + err m := by
    have H := (logBounds h hm hn).2.1
    unfold perCell at H
    rw [h.rot m n hm hn, mul_comm] at H
    exact H.trans (logBounds h hn hm).2.2
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((decay.eventually (gt_mem_nhds hε)).and
    (eventually_gt_atTop 0))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨ha,hb⟩ := hN N le_rfl
  obtain ⟨hc,hd⟩ := hN n hn
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith only [cross N n hb hd, ha]
  · linarith only [cross n N hd hb, hc]


def perVertex (f : ℕ → ℕ → ℝ) (mn : ℕ × ℕ) :=
  let m : ℝ := mn.1
  let n : ℝ := mn.2
  (f mn.1 mn.2) ^ (4*m*n + 2*m + 2*n)⁻¹

theorem vertexLimit (h : Family f r x y) {p : ℝ}
    (lim : Tendsto (rate r) atTop (𝓝 p)) :
    Tendsto (perVertex f) atTop (𝓝 (Real.exp (p/4))) := by
  have t₁ : Tendsto (@Prod.fst ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have t₂ : Tendsto (@Prod.snd ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have he : ∀ᶠ mn : ℕ × ℕ in atTop, 0 < mn.1 ∧ 0 < mn.2 :=
    (t₁.eventually (eventually_gt_atTop 0)).and (t₂.eventually (eventually_gt_atTop 0))
  have hc : Tendsto (fun mn : ℕ × ℕ => perCell f mn.1 mn.2) atTop (𝓝 p) := by
    have hu := (lim.comp t₁).add (decay.comp t₂)
    rw [add_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim.comp t₁) hu
      (he.mono fun _ hh => (logBounds h hh.1 hh.2).2.1)
      (he.mono fun _ hh => (logBounds h hh.1 hh.2).2.2)
  have z : Tendsto (fun n : ℕ => (2:ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have den := ((tendsto_const_nhds (x:=(4:ℝ))).add (z.comp t₂)).add (z.comp t₁)
  rw [add_zero,add_zero] at den
  refine (Real.continuous_exp.continuousAt.tendsto.comp
    (hc.div den (by norm_num))).congr' ?_
  refine he.mono (fun mn hh => ?_)
  obtain ⟨hm,hn⟩ := hh
  simp only [Function.comp_apply, Pi.div_apply, perVertex, perCell, Real.rpow_def_of_pos (logBounds h hm hn).1]
  congr 1
  field_simp

theorem rootLimit (h : Family f r x y) {p : ℝ}
    (lim : Tendsto (rate r) atTop (𝓝 p)) :
    Tendsto (fun m => root (r m) m) atTop (𝓝 (Real.exp (p/4)^4)) := by
  rw [← Real.exp_nat_mul, show (↑(4:ℕ):ℝ) * (p/4) = p by push_cast; ring]
  refine (Real.continuous_exp.continuousAt.tendsto.comp lim).congr' ?_
  exact Eventually.of_forall fun m => by
    simp only [root, Real.rpow_def_of_pos (h.pos m), Function.comp_apply, rate, div_eq_mul_inv]

/-- Conditional only on graph and finite comparison data. -/
theorem result {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (h : Family f r x y) (s : Witness ι x) (t : Witness κ y)
    (p22 : s.M *ᵥ s.v ≤ ((A : ℝ)/S) • s.v)
    (q24 : ((B : ℝ)/S) • t.v ≤ t.M *ᵥ t.v)
    (p24 : t.M *ᵥ t.v ≤ ((C : ℝ)/S) • t.v) :
    ∃ η : ℝ, Tendsto (perVertex f) atTop (𝓝 η) ∧
      (L : ℝ) / D < η ∧ η < (U : ℝ) / D := by
  obtain ⟨p,hp⟩ := stripConverges h
  refine ⟨_,vertexLimit h hp,certified _ (Real.exp_pos _).le r x y
    (fun i => (h.pos i).le) (rootLimit h hp) ?_ s t p22 q24 p24⟩
  intro m hm
  obtain ⟨T,ht,_,dom,att,hx,hy,_⟩ := h.strip m hm
  exact ⟨_,T,ht,dom,att,hx,hy⟩

#print axioms result
end
end SquareOctagon
