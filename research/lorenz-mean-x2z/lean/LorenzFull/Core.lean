import Mathlib

set_option maxHeartbeats 1000000
open Filter Topology MeasureTheory Set

namespace LorenzMean

/-- `x, y, z` solve the Lorenz system with σ = 10, β = 8/3 and Rayleigh parameter `r` for all
times `t ≥ 0` (one-sided derivative at `t = 0`). -/
structure IsLorenzSolution (r : ℝ) (x y z : ℝ → ℝ) : Prop where
  hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (10 * (y t - x t)) (Ici 0) t
  hy : ∀ t, 0 ≤ t → HasDerivWithinAt y (r * x t - y t - x t * z t) (Ici 0) t
  hz : ∀ t, 0 ≤ t → HasDerivWithinAt z (x t * y t - 8 / 3 * z t) (Ici 0) t

/-- The long-time mean `limsup_{T → ∞} (1/T) ∫₀ᵀ x² z dt`, as an extended real number. -/
noncomputable def meanX2Z (x z : ℝ → ℝ) : EReal :=
  limsup (fun T : ℝ => (((1 / T) * ∫ t in (0 : ℝ)..T, x t ^ 2 * z t : ℝ) : EReal)) atTop

namespace IsLorenzSolution
variable {r : ℝ} {x y z : ℝ → ℝ}

lemma contx (h : IsLorenzSolution r x y z) : ContinuousOn x (Ici 0) :=
  fun t ht => (h.hx t ht).continuousWithinAt
lemma conty (h : IsLorenzSolution r x y z) : ContinuousOn y (Ici 0) :=
  fun t ht => (h.hy t ht).continuousWithinAt
lemma contz (h : IsLorenzSolution r x y z) : ContinuousOn z (Ici 0) :=
  fun t ht => (h.hz t ht).continuousWithinAt

/-- Solutions are bounded. -/
lemma bounded (h : IsLorenzSolution r x y z) (hr : 1 < r) :
    ∃ B : ℝ, ∀ t, 0 ≤ t → |x t| ≤ B ∧ |y t| ≤ B ∧ |z t| ≤ B := by
  set W : ℝ → ℝ := fun t => r / 10 * x t ^ 2 + y t ^ 2 + (z t - 2 * r) ^ 2 with hW
  set u : ℝ → ℝ := fun t => Real.exp (2 * t) * (W t - 5 * r ^ 2) with hu
  have hd : ∀ t, 0 < t → HasDerivAt u (Real.exp (2 * t) * 2 * (W t - 5 * r ^ 2) +
      Real.exp (2 * t) * (r / 10 * (2 * x t * (10 * (y t - x t)))
        + 2 * y t * (r * x t - y t - x t * z t)
        + 2 * (z t - 2 * r) * (x t * y t - 8 / 3 * z t))) t := by
    intro t ht
    have n := Ici_mem_nhds ht
    have a := (h.hx t ht.le).hasDerivAt n
    have b := (h.hy t ht.le).hasDerivAt n
    have c := (h.hz t ht.le).hasDerivAt n
    have e : HasDerivAt (fun t : ℝ => Real.exp (2 * t)) (Real.exp (2 * t) * 2) t := by
      simpa using ((hasDerivAt_id t).const_mul 2).exp
    have w : HasDerivAt W (r / 10 * (2 * x t * (10 * (y t - x t)))
        + 2 * y t * (r * x t - y t - x t * z t)
        + 2 * (z t - 2 * r) * (x t * y t - 8 / 3 * z t)) t := by
      have := (((a.pow 2).const_mul (r / 10)).add (b.pow 2)).add ((c.sub_const (2 * r)).pow 2)
      refine this.congr_deriv ?_
      simp
    exact e.mul (w.sub_const _)
  have hcont : ContinuousOn u (Ici 0) := by
    have := h.contx; have := h.conty; have := h.contz
    simp only [hu, hW]; fun_prop
  have hanti : AntitoneOn u (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont
    · intro t ht; rw [interior_Ici] at ht; exact (hd t ht).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ici] at ht; rw [(hd t ht).deriv]
      have : Real.exp (2 * t) * 2 * (W t - 5 * r ^ 2) +
        Real.exp (2 * t) * (r / 10 * (2 * x t * (10 * (y t - x t)))
        + 2 * y t * (r * x t - y t - x t * z t)
        + 2 * (z t - 2 * r) * (x t * y t - 8 / 3 * z t)) =
        - (Real.exp (2 * t) * (9 / 5 * (r * x t ^ 2) + 10 / 3 * (z t - 2 / 5 * r) ^ 2
          + 22 / 15 * r ^ 2)) := by
        simp only [hW]; ring
      rw [this, neg_nonpos]
      have : 0 ≤ r := by linarith
      positivity
  have hWb : ∀ t, 0 ≤ t → W t ≤ 5 * r ^ 2 + |W 0 - 5 * r ^ 2| := by
    intro t ht
    have h1 : u t ≤ u 0 := hanti (mem_Ici.2 le_rfl) ht ht
    have h2 : u 0 = W 0 - 5 * r ^ 2 := by simp [hu]
    rw [h2] at h1
    by_contra hc
    rw [not_le] at hc
    have h3 : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
    have h4 : 0 ≤ |W 0 - 5 * r ^ 2| := abs_nonneg _
    have h5 : W 0 - 5 * r ^ 2 ≤ |W 0 - 5 * r ^ 2| := le_abs_self _
    have h6 : W t - 5 * r ^ 2 ≤ u t := by
      simp only [hu]; nlinarith
    linarith
  set M := 5 * r ^ 2 + |W 0 - 5 * r ^ 2| with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨10 * M + 1 + 2 * r, fun t ht => ?_⟩
  have hw := hWb t ht
  simp only [hW] at hw
  have a1 : 0 ≤ x t ^ 2 := sq_nonneg _
  have a2 : 0 ≤ y t ^ 2 := sq_nonneg _
  have a3 : 0 ≤ (z t - 2 * r) ^ 2 := sq_nonneg _
  have a4 : 0 ≤ (r - 1) * x t ^ 2 := mul_nonneg (by linarith) a1
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;>
    nlinarith [sq_nonneg (x t - 1), sq_nonneg (x t + 1), sq_nonneg (y t - 1), sq_nonneg (y t + 1),
      sq_nonneg (z t - 2 * r - 1), sq_nonneg (z t - 2 * r + 1)]

/-- An auxiliary function proves the upper bound. -/
theorem mean_le_of_certificate (h : IsLorenzSolution r x y z) (hr : 1 < r)
    (V VX VY VZ : ℝ → ℝ → ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hVc : Continuous fun p : ℝ × ℝ × ℝ => V p.1 p.2.1 p.2.2)
    (hV : ∀ (X Y Z : ℝ → ℝ) (X' Y' Z' t : ℝ), HasDerivAt X X' t → HasDerivAt Y Y' t →
      HasDerivAt Z Z' t → HasDerivAt (fun s => V (X s) (Y s) (Z s))
        (VX (X t) (Y t) (Z t) * X' + VY (X t) (Y t) (Z t) * Y' + VZ (X t) (Y t) (Z t) * Z') t)
    (key : ∀ X Y Z : ℝ, VX X Y Z * (10 * (Y - X)) + VY X Y Z * ((r - 1 + 1) * X - Y - (r - 1) * X * Z)
      + VZ X Y Z * (8 / 3 * (X * Y - Z)) ≤ c * (1 - X ^ 2 * Z)) :
    meanX2Z x z ≤ ((8 / 3 * (r - 1) ^ 2 : ℝ) : EReal) := by
  have hq : 0 < r - 1 := by linarith
  set q := r - 1 with hqd
  set s := √(8 / 3 * q) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = 8 / 3 * q := Real.sq_sqrt (by positivity)
  obtain ⟨B, hB⟩ := h.bounded hr
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 le_rfl).1
  set U : ℝ → ℝ := fun t => V (x t / s) (y t / s) (z t / q) with hU
  -- `U` is bounded below
  obtain ⟨m, hm⟩ : ∃ m, ∀ t, 0 ≤ t → m ≤ U t := by
    have hK : IsCompact (Icc (-B) B ×ˢ (Icc (-B) B ×ˢ Icc (-B) B) : Set (ℝ × ℝ × ℝ)) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hf : Continuous fun p : ℝ × ℝ × ℝ => V (p.1 / s) (p.2.1 / s) (p.2.2 / q) :=
      hVc.comp (f := fun p : ℝ × ℝ × ℝ => (p.1 / s, p.2.1 / s, p.2.2 / q)) (by fun_prop)
    obtain ⟨m, hm⟩ := (hK.image hf).bddBelow
    refine ⟨m, fun t ht => hm ⟨(x t, y t, z t), ?_, rfl⟩⟩
    obtain ⟨b1, b2, b3⟩ := hB t ht
    exact ⟨abs_le.1 b1, abs_le.1 b2, abs_le.1 b3⟩
  -- the derivative of `U` is at most `c (1 - x² z / (β q²))`
  have hder : ∀ t, 0 < t → ∃ d, HasDerivAt U d t ∧ d ≤ c * (1 - x t ^ 2 * z t / (8 / 3 * q ^ 2)) := by
    intro t ht
    have n := Ici_mem_nhds ht
    have a := ((h.hx t ht.le).hasDerivAt n).div_const s
    have b := ((h.hy t ht.le).hasDerivAt n).div_const s
    have e := ((h.hz t ht.le).hasDerivAt n).div_const q
    refine ⟨_, hV _ _ _ _ _ _ t a b e, ?_⟩
    have k := key (x t / s) (y t / s) (z t / q)
    have e1 : 10 * (y t - x t) / s = 10 * (y t / s - x t / s) := by ring
    have e2 : (r * x t - y t - x t * z t) / s
        = (q + 1) * (x t / s) - y t / s - q * (x t / s) * (z t / q) := by
      have : r = q + 1 := by rw [hqd]; ring
      rw [this]; field_simp
    have e3 : (x t * y t - 8 / 3 * z t) / q = 8 / 3 * (x t / s * (y t / s) - z t / q) := by
      have : x t / s * (y t / s) = x t * y t / s ^ 2 := by field_simp
      rw [this, hs2]; field_simp
    have e4 : (x t / s) ^ 2 * (z t / q) = x t ^ 2 * z t / (8 / 3 * q ^ 2) := by
      rw [div_pow, hs2]; field_simp
    rw [e1, e2, e3, ← e4]
    exact k
  have hUc : ContinuousOn U (Ici 0) := by
    have := h.contx; have := h.conty; have := h.contz
    exact hVc.comp_continuousOn (f := fun t => (x t / s, y t / s, z t / q)) (by fun_prop)
  have hgc : ContinuousOn (fun t => x t ^ 2 * z t) (Ici 0) := by
    have := h.contx; have := h.contz; fun_prop
  -- integrate
  have hint : ∀ T, 0 < T →
      (1 / T) * ∫ t in (0 : ℝ)..T, x t ^ 2 * z t ≤
        8 / 3 * q ^ 2 + (8 / 3 * q ^ 2 * ((U 0 - m) / c)) * T⁻¹ := by
    intro T hT
    have sub : Icc 0 T ⊆ Ici (0 : ℝ) := Icc_subset_Ici_self
    set g : ℝ → ℝ := fun t => c * (1 - x t ^ 2 * z t / (8 / 3 * q ^ 2)) with hg
    have hgcont : ContinuousOn g (Icc 0 T) := by
      have := hgc.mono sub; simp only [hg]; fun_prop
    have i0 : IntervalIntegrable (fun t => x t ^ 2 * z t) volume 0 T :=
      ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hT.le]; exact hgc.mono sub)
    have h1 : U T - U 0 ≤ ∫ t in (0 : ℝ)..T, g t := by
      choose! d hd1 hd2 using hder
      exact intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hT.le (hUc.mono sub)
        (fun t ht => (hd1 t ht.1).hasDerivWithinAt) hgcont.integrableOn_Icc
        (fun t ht => hd2 t ht.1)
    have h2 : ∫ t in (0 : ℝ)..T, g t
        = c * (T - (∫ t in (0 : ℝ)..T, x t ^ 2 * z t) / (8 / 3 * q ^ 2)) := by
      simp only [hg]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by simp)
        (i0.div_const _), intervalIntegral.integral_div]
      simp
    have h3 := hm T hT.le
    rw [h2] at h1
    set J := ∫ t in (0 : ℝ)..T, x t ^ 2 * z t
    have h4 : J / (8 / 3 * q ^ 2) ≤ T + (U 0 - m) / c := by
      have : -((U 0 - m) / c) ≤ T - J / (8 / 3 * q ^ 2) := by
        rw [← neg_div, div_le_iff₀ hc]; nlinarith
      linarith
    rw [div_le_iff₀ (by positivity)] at h4
    calc 1 / T * J ≤ 1 / T * ((T + (U 0 - m) / c) * (8 / 3 * q ^ 2)) := by gcongr
      _ = _ := by field_simp
  -- pass to the limit
  have hlim : Tendsto (fun T : ℝ => ((8 / 3 * q ^ 2 + (8 / 3 * q ^ 2 * ((U 0 - m) / c)) * T⁻¹ : ℝ) : EReal))
      atTop (𝓝 ((8 / 3 * q ^ 2 : ℝ) : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto _).comp ?_
    have := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (8 / 3 * q ^ 2 * ((U 0 - m) / c))).const_add (8 / 3 * q ^ 2)
    rwa [mul_zero, add_zero] at this
  rw [← hlim.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  exact EReal.coe_le_coe_iff.2 (hint T hT)

end IsLorenzSolution

/-- The nonzero equilibrium is a solution. -/
lemma equilibrium_isSolution {r : ℝ} (hr : 1 < r) :
    IsLorenzSolution r (fun _ => √(8 / 3 * (r - 1))) (fun _ => √(8 / 3 * (r - 1))) (fun _ => r - 1) := by
  have h : √(8 / 3 * (r - 1)) * √(8 / 3 * (r - 1)) = 8 / 3 * (r - 1) :=
    Real.mul_self_sqrt (by linarith)
  refine ⟨fun t _ => ?_, fun t _ => ?_, fun t _ => ?_⟩
  · refine (hasDerivWithinAt_const t _ _).congr_deriv ?_; ring
  · refine (hasDerivWithinAt_const t _ _).congr_deriv ?_; ring
  · refine (hasDerivWithinAt_const t _ _).congr_deriv ?_; rw [h]; ring

lemma equilibrium_mean {r : ℝ} (hr : 1 < r) :
    meanX2Z (fun _ => √(8 / 3 * (r - 1))) (fun _ => r - 1) = ((8 / 3 * (r - 1) ^ 2 : ℝ) : EReal) := by
  have h : √(8 / 3 * (r - 1)) ^ 2 = 8 / 3 * (r - 1) := Real.sq_sqrt (by linarith)
  unfold meanX2Z
  refine Tendsto.limsup_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with T hT
  congr 1
  rw [h, intervalIntegral.integral_const]
  simp only [smul_eq_mul, sub_zero]
  field_simp

/-! ### Polynomials in three variables given by a list of terms -/

/-- One term `c X^a Y^b Z^d` is stored as `(c, a, b, d)`. -/
abbrev Terms := List (ℝ × ℕ × ℕ × ℕ)

noncomputable def ev : Terms → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | (c, a, b, d) :: L, X, Y, Z => c * X ^ a * Y ^ b * Z ^ d + ev L X Y Z
noncomputable def evX : Terms → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | (c, a, b, d) :: L, X, Y, Z => c * (a * X ^ (a - 1)) * Y ^ b * Z ^ d + evX L X Y Z
noncomputable def evY : Terms → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | (c, a, b, d) :: L, X, Y, Z => c * X ^ a * (b * Y ^ (b - 1)) * Z ^ d + evY L X Y Z
noncomputable def evZ : Terms → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | (c, a, b, d) :: L, X, Y, Z => c * X ^ a * Y ^ b * (d * Z ^ (d - 1)) + evZ L X Y Z

lemma ev_continuous (L : Terms) : Continuous fun p : ℝ × ℝ × ℝ => ev L p.1 p.2.1 p.2.2 := by
  induction L with
  | nil => exact continuous_const
  | cons t L ih => obtain ⟨c, a, b, d⟩ := t; simp only [ev]; fun_prop

lemma ev_hasDerivAt (L : Terms) (X Y Z : ℝ → ℝ) (X' Y' Z' t : ℝ) (hX : HasDerivAt X X' t)
    (hY : HasDerivAt Y Y' t) (hZ : HasDerivAt Z Z' t) :
    HasDerivAt (fun s => ev L (X s) (Y s) (Z s))
      (evX L (X t) (Y t) (Z t) * X' + evY L (X t) (Y t) (Z t) * Y'
        + evZ L (X t) (Y t) (Z t) * Z') t := by
  induction L with
  | nil => simpa [ev, evX, evY, evZ] using hasDerivAt_const t (0 : ℝ)
  | cons u L ih =>
    obtain ⟨c, a, b, d⟩ := u
    simp only [ev, evX, evY, evZ]
    refine (((((hX.pow a).const_mul c).mul (hY.pow b)).mul (hZ.pow d)).add ih).congr_deriv ?_
    simp only [Pi.pow_apply, Pi.mul_apply]; ring


/-! ### A verified certificate checker (integer arithmetic, evaluated by the Lean kernel)

A polynomial in `X, Y, Z, q` is a list of terms `(n, c)`; the monomial is stored in one natural
number `n = a + 32 b + 1024 d + 32768 e`, meaning `c X^a Y^b Z^d q^e`. -/

abbrev P := List (ℕ × ℤ)

noncomputable def mon (X Y Z q : ℝ) (n : ℕ) : ℝ :=
  X ^ (n % 32) * Y ^ (n / 32 % 32) * Z ^ (n / 1024 % 32) * q ^ (n / 32768)

noncomputable def pev (X Y Z q : ℝ) : P → ℝ
  | [] => 0
  | (n, c) :: p => c * mon X Y Z q n + pev X Y Z q p

def okN (n : ℕ) : Bool :=
  Nat.blt (n % 32) 16 && Nat.blt (n / 32 % 32) 16 && Nat.blt (n / 1024 % 32) 16

def okP : P → Bool
  | [] => true
  | (n, _) :: p => okN n && okP p

def ins (m : ℕ) (c : ℤ) (f : P → P) : P → P
  | [] => (m, c) :: f []
  | (n, d) :: q => bif Nat.blt m n then (m, c) :: f ((n, d) :: q)
      else bif Nat.beq m n then (m, c + d) :: f q else (n, d) :: ins m c f q

def add : P → P → P
  | [] => fun q => q
  | (m, c) :: p => ins m c (add p)

def smul (c : ℤ) : P → P
  | [] => []
  | (n, d) :: p => (n, c * d) :: smul c p

def mulT (m : ℕ) (c : ℤ) : P → P
  | [] => []
  | (n, d) :: p => (m + n, c * d) :: mulT m c p

def mul : P → P → P
  | [], _ => []
  | (m, c) :: p, q => add (mulT m c q) (mul p q)

def allZero : P → Bool
  | [] => true
  | (_, c) :: p => Nat.beq c.natAbs 0 && allZero p

def dX : P → P
  | [] => []
  | (n, c) :: p => bif Nat.beq (n % 32) 0 then dX p else (n - 1, c * Int.ofNat (n % 32)) :: dX p
def dY : P → P
  | [] => []
  | (n, c) :: p => bif Nat.beq (n / 32 % 32) 0 then dY p
      else (n - 32, c * Int.ofNat (n / 32 % 32)) :: dY p
def dZ : P → P
  | [] => []
  | (n, c) :: p => bif Nat.beq (n / 1024 % 32) 0 then dZ p
      else (n - 1024, c * Int.ofNat (n / 1024 % 32)) :: dZ p

section sound
variable (X Y Z q : ℝ)

lemma mon_add {m n : ℕ} (hm : okN m = true) (hn : okN n = true) :
    mon X Y Z q (m + n) = mon X Y Z q m * mon X Y Z q n := by
  simp only [okN, Bool.and_eq_true, Nat.blt_eq] at hm hn
  obtain ⟨⟨h1, h2⟩, h3⟩ := hm
  obtain ⟨⟨k1, k2⟩, k3⟩ := hn
  have e1 : (m + n) % 32 = m % 32 + n % 32 := by omega
  have f1 : (m + n) / 32 = m / 32 + n / 32 := by omega
  have g1 : ∀ k : ℕ, k / 1024 = k / 32 / 32 := fun k => by omega
  have g2 : ∀ k : ℕ, k / 32768 = k / 32 / 32 / 32 := fun k => by omega
  rw [g1] at h3 k3
  have e2 : (m + n) / 32 % 32 = m / 32 % 32 + n / 32 % 32 := by rw [f1]; omega
  have f2 : (m + n) / 32 / 32 = m / 32 / 32 + n / 32 / 32 := by rw [f1]; omega
  have e3 : (m + n) / 1024 % 32 = m / 1024 % 32 + n / 1024 % 32 := by
    rw [g1, g1, g1, f2]; omega
  have e4 : (m + n) / 32768 = m / 32768 + n / 32768 := by
    rw [g2, g2, g2, f2]; omega
  simp only [mon, e1, e2, e3, e4, pow_add]; ring

lemma pev_ins (m : ℕ) (c : ℤ) (f : P → P) (p : P)
    (hf : ∀ r, pev X Y Z q (f r) = pev X Y Z q p + pev X Y Z q r) (r : P) :
    pev X Y Z q (ins m c f r) = c * mon X Y Z q m + pev X Y Z q p + pev X Y Z q r := by
  induction r with
  | nil => simp [ins, pev, hf]
  | cons t r ih =>
    obtain ⟨n, d⟩ := t
    simp only [ins]
    cases h1 : Nat.blt m n
    · cases h2 : Nat.beq m n
      · simp only [cond_false, pev, ih]; ring
      · have : m = n := Nat.eq_of_beq_eq_true h2
        subst this
        simp only [cond_false, cond_true, pev, hf]; push_cast; ring
    · simp only [cond_true, pev, hf]; ring

lemma pev_add (p r : P) : pev X Y Z q (add p r) = pev X Y Z q p + pev X Y Z q r := by
  induction p generalizing r with
  | nil => simp [add, pev]
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    simp only [add, pev]
    exact pev_ins X Y Z q m c (add p) p ih r

lemma pev_smul (c : ℤ) (p : P) : pev X Y Z q (smul c p) = c * pev X Y Z q p := by
  induction p with
  | nil => simp [smul, pev]
  | cons t p ih => obtain ⟨m, d⟩ := t; simp only [smul, pev, ih]; push_cast; ring

lemma pev_mulT {m : ℕ} (hm : okN m = true) (c : ℤ) {p : P} (hp : okP p = true) :
    pev X Y Z q (mulT m c p) = c * mon X Y Z q m * pev X Y Z q p := by
  induction p with
  | nil => simp [mulT, pev]
  | cons t p ih =>
    obtain ⟨n, d⟩ := t
    simp only [okP, Bool.and_eq_true] at hp
    simp only [mulT, pev, ih hp.2, mon_add X Y Z q hm hp.1]; push_cast; ring

lemma pev_mul {p r : P} (hp : okP p = true) (hr : okP r = true) :
    pev X Y Z q (mul p r) = pev X Y Z q p * pev X Y Z q r := by
  induction p with
  | nil => simp [mul, pev]
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    simp only [okP, Bool.and_eq_true] at hp
    simp only [mul, pev_add, pev, ih hp.2, pev_mulT X Y Z q hp.1 c hr]; ring

lemma pev_allZero {p : P} (hp : allZero p = true) : pev X Y Z q p = 0 := by
  induction p with
  | nil => simp [pev]
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    simp only [allZero, Bool.and_eq_true] at hp
    have : c = 0 := Int.natAbs_eq_zero.1 (Nat.eq_of_beq_eq_true hp.1)
    simp [pev, ih hp.2, this]
end sound

lemma okP_ins (m : ℕ) (c : ℤ) (f : P → P) (hm : okN m = true)
    (hf : ∀ r, okP r = true → okP (f r) = true) (r : P) (hr : okP r = true) :
    okP (ins m c f r) = true := by
  induction r with
  | nil => have := hf [] rfl; simp [ins, okP, hm, this]
  | cons t r ih =>
    obtain ⟨n, d⟩ := t
    have hr' := hr
    simp only [okP, Bool.and_eq_true] at hr
    simp only [ins]
    cases h1 : Nat.blt m n
    · cases h2 : Nat.beq m n
      · simp [okP, ih hr.2, hr.1]
      · simp [okP, hm, hf _ hr.2]
    · simp only [cond_true, okP, hm, hf _ hr', Bool.and_self]

lemma okP_add {p r : P} (hp : okP p = true) (hr : okP r = true) : okP (add p r) = true := by
  induction p generalizing r with
  | nil => simpa [add] using hr
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    simp only [okP, Bool.and_eq_true] at hp
    exact okP_ins m c (add p) hp.1 (fun r hr => ih hp.2 hr) r hr

lemma okP_smul (c : ℤ) {p : P} (hp : okP p = true) : okP (smul c p) = true := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨m, d⟩ := t
    simp only [okP, Bool.and_eq_true] at hp
    simp only [smul, okP, hp.1, ih hp.2, Bool.and_self]

lemma pev_continuous (p : P) (q : ℝ) :
    Continuous fun v : ℝ × ℝ × ℝ => pev v.1 v.2.1 v.2.2 q p := by
  induction p with
  | nil => exact continuous_const
  | cons t p ih => obtain ⟨n, c⟩ := t; simp only [pev, mon]; fun_prop

lemma pev_hasDerivAt (p : P) (q : ℝ) (X Y Z : ℝ → ℝ) (X' Y' Z' t : ℝ) (hX : HasDerivAt X X' t)
    (hY : HasDerivAt Y Y' t) (hZ : HasDerivAt Z Z' t) :
    HasDerivAt (fun s => pev (X s) (Y s) (Z s) q p)
      (pev (X t) (Y t) (Z t) q (dX p) * X' + pev (X t) (Y t) (Z t) q (dY p) * Y'
        + pev (X t) (Y t) (Z t) q (dZ p) * Z') t := by
  induction p with
  | nil => simpa [pev, dX, dY, dZ] using hasDerivAt_const t (0 : ℝ)
  | cons u p ih =>
    obtain ⟨n, c⟩ := u
    have a1 : pev (X t) (Y t) (Z t) q (dX ((n, c) :: p)) = c * (((n % 32 : ℕ) : ℝ) *
        X t ^ (n % 32 - 1) * Y t ^ (n / 32 % 32) * Z t ^ (n / 1024 % 32) * q ^ (n / 32768))
        + pev (X t) (Y t) (Z t) q (dX p) := by
      simp only [dX]
      cases h : Nat.beq (n % 32) 0
      · have h' : n % 32 ≠ 0 := Nat.ne_of_beq_eq_false h
        have e1 : (n - 1) % 32 = n % 32 - 1 := by omega
        have e2 : (n - 1) / 32 % 32 = n / 32 % 32 := by omega
        have e3 : (n - 1) / 1024 % 32 = n / 1024 % 32 := by omega
        have e4 : (n - 1) / 32768 = n / 32768 := by omega
        simp only [cond_false, pev, mon, e1, e2, e3, e4, Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast]; ring
      · have h' : n % 32 = 0 := Nat.eq_of_beq_eq_true h
        simp [h']
    have a2 : pev (X t) (Y t) (Z t) q (dY ((n, c) :: p)) = c * (X t ^ (n % 32) *
        (((n / 32 % 32 : ℕ) : ℝ) * Y t ^ (n / 32 % 32 - 1)) * Z t ^ (n / 1024 % 32) * q ^ (n / 32768))
        + pev (X t) (Y t) (Z t) q (dY p) := by
      simp only [dY]
      cases h : Nat.beq (n / 32 % 32) 0
      · have h' : n / 32 % 32 ≠ 0 := Nat.ne_of_beq_eq_false h
        have e1 : (n - 32) % 32 = n % 32 := by omega
        have e2 : (n - 32) / 32 % 32 = n / 32 % 32 - 1 := by omega
        have e3 : (n - 32) / 1024 % 32 = n / 1024 % 32 := by omega
        have e4 : (n - 32) / 32768 = n / 32768 := by omega
        simp only [cond_false, pev, mon, e1, e2, e3, e4, Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast]; ring
      · have h' : n / 32 % 32 = 0 := Nat.eq_of_beq_eq_true h
        simp [h']
    have a3 : pev (X t) (Y t) (Z t) q (dZ ((n, c) :: p)) = c * (X t ^ (n % 32) *
        Y t ^ (n / 32 % 32) * (((n / 1024 % 32 : ℕ) : ℝ) * Z t ^ (n / 1024 % 32 - 1)) * q ^ (n / 32768))
        + pev (X t) (Y t) (Z t) q (dZ p) := by
      simp only [dZ]
      cases h : Nat.beq (n / 1024 % 32) 0
      · have h' : n / 1024 % 32 ≠ 0 := Nat.ne_of_beq_eq_false h
        have e1 : (n - 1024) % 32 = n % 32 := by omega
        have e2 : (n - 1024) / 32 % 32 = n / 32 % 32 := by omega
        have e3 : (n - 1024) / 1024 % 32 = n / 1024 % 32 - 1 := by omega
        have e4 : (n - 1024) / 32768 = n / 32768 := by omega
        simp only [cond_false, pev, mon, e1, e2, e3, e4, Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast]; ring
      · have h' : n / 1024 % 32 = 0 := Nat.eq_of_beq_eq_true h
        simp [h']
    rw [a1, a2, a3]
    simp only [pev, mon]
    refine (((((hX.pow (n % 32)).mul (hY.pow (n / 32 % 32))).mul
      (hZ.pow (n / 1024 % 32))).mul_const (q ^ (n / 32768))).const_mul (c : ℝ) |>.add ih).congr_deriv ?_
    simp only [Pi.pow_apply, Pi.mul_apply]; ring

/-! #### Positive semidefinite integer matrices -/

noncomputable def lin : List ℤ → List ℝ → ℝ
  | c :: r, x :: v => c * x + lin r v
  | [], _ => 0
  | _ :: _, [] => 0

noncomputable def quad : List (List ℤ) → List ℝ → List ℝ → ℝ
  | r :: G, y :: w, x => y * lin r x + quad G w x
  | [], _, _ => 0
  | _ :: _, [], _ => 0

def subS (a : ℤ) : List ℤ → List ℤ → List ℤ
  | rs, [] => rs
  | [], l :: ls => (-(a * l)) :: subS a [] ls
  | r :: rs, l :: ls => (r - a * l) :: subS a rs ls

def subO (v : List ℤ) : List (List ℤ) → List ℤ → List (List ℤ)
  | G, [] => G
  | [], a :: as => subS a [] v :: subO v [] as
  | r :: G, a :: as => subS a r v :: subO v G as

lemma lin_nil (x : List ℝ) : lin [] x = 0 := by simp [lin]

lemma lin_subS (a : ℤ) (r l : List ℤ) (x : List ℝ) :
    lin (subS a r l) x = lin r x - a * lin l x := by
  induction l generalizing r x with
  | nil => simp [subS, lin]
  | cons c l ih =>
    cases r with
    | nil => cases x with
      | nil => simp [subS, lin]
      | cons y x => simp only [subS, lin, ih]; push_cast; ring
    | cons d r => cases x with
      | nil => simp [subS, lin]
      | cons y x => simp only [subS, lin, ih]; push_cast; ring

lemma quad_subO (v : List ℤ) (G : List (List ℤ)) (l : List ℤ) (w x : List ℝ) :
    quad (subO v G l) w x = quad G w x - lin l w * lin v x := by
  induction l generalizing G w with
  | nil => simp [subO, lin]
  | cons c l ih =>
    cases G with
    | nil => cases w with
      | nil => simp [subO, lin, quad]
      | cons y w => simp only [subO, lin, quad, ih, lin_subS]; ring
    | cons d r => cases w with
      | nil => simp [subO, lin, quad]
      | cons y w => simp only [subO, lin, quad, ih, lin_subS]; ring

def small (η : ℕ) : List ℤ → Bool
  | [] => true
  | c :: r => Nat.ble c.natAbs η && small η r

/-- row `k` is within `η` of `δ e_k` -/
def rowOK (δ : ℤ) (η : ℕ) : ℕ → List ℤ → Bool
  | _, [] => false
  | 0, c :: r => Nat.ble (c - δ).natAbs η && small η r
  | k + 1, c :: r => Nat.ble c.natAbs η && rowOK δ η k r

def rowsOK (δ : ℤ) (η : ℕ) : ℕ → List (List ℤ) → Bool
  | _, [] => true
  | k, r :: G => rowOK δ η k r && rowsOK δ η (k + 1) G

noncomputable def s1 : List ℝ → ℝ
  | [] => 0
  | x :: v => |x| + s1 v
noncomputable def s2 : List ℝ → ℝ
  | [] => 0
  | x :: v => x ^ 2 + s2 v

lemma s1_nonneg (v : List ℝ) : 0 ≤ s1 v := by
  induction v with
  | nil => simp [s1]
  | cons x v ih => simp only [s1]; positivity
lemma s2_nonneg (v : List ℝ) : 0 ≤ s2 v := by
  induction v with
  | nil => simp [s2]
  | cons x v ih => simp only [s2]; positivity

lemma s1_sq (v : List ℝ) : s1 v ^ 2 ≤ v.length * s2 v := by
  induction v with
  | nil => simp [s1, s2]
  | cons x v ih =>
    simp only [s1, s2, List.length_cons]
    push_cast
    have h1 := s1_nonneg v
    have h2 := s2_nonneg v
    have hx : |x| ^ 2 = x ^ 2 := sq_abs x
    have h0 := abs_nonneg x
    set n : ℝ := (v.length : ℝ)
    have hn : 0 ≤ n := Nat.cast_nonneg _
    have key : 2 * |x| * s1 v ≤ s2 v + n * x ^ 2 := by
      rcases hn.eq_or_lt with h | h
      · rw [← h] at ih ⊢
        have : s1 v = 0 := by nlinarith
        rw [this]; nlinarith
      · by_contra hc
        rw [not_le, ← hx] at hc
        have := mul_lt_mul_of_pos_left hc h
        nlinarith [sq_nonneg (s1 v - n * |x|)]
    nlinarith

lemma natAbs_le {c : ℤ} {η : ℕ} (h : Nat.ble c.natAbs η = true) : |(c : ℝ)| ≤ η := by
  have h := Nat.le_of_ble_eq_true h
  rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h

lemma small_bound {η : ℕ} {r : List ℤ} (h : small η r = true) (x : List ℝ) :
    |lin r x| ≤ η * s1 x := by
  induction r generalizing x with
  | nil => simp only [lin, abs_zero]; exact mul_nonneg (Nat.cast_nonneg _) (s1_nonneg _)
  | cons c r ih =>
    cases x with
    | nil => simp [lin, s1]
    | cons y x =>
      simp only [small, Bool.and_eq_true] at h
      simp only [lin, s1]
      calc |(c : ℝ) * y + lin r x| ≤ |(c : ℝ) * y| + |lin r x| := abs_add_le _ _
        _ ≤ η * |y| + η * s1 x := by
            rw [abs_mul]
            exact add_le_add (mul_le_mul_of_nonneg_right (natAbs_le h.1) (abs_nonneg _)) (ih h.2 x)
        _ = _ := by ring

lemma rowOK_bound {δ : ℤ} {η : ℕ} {r : List ℤ} {k : ℕ} (h : rowOK δ η k r = true) (x : List ℝ) :
    |lin r x - δ * x.getD k 0| ≤ η * s1 x := by
  induction r generalizing x k with
  | nil => simp [rowOK] at h
  | cons c r ih =>
    cases x with
    | nil => simp [lin, s1]
    | cons y x =>
      cases k with
      | zero =>
        simp only [rowOK, Bool.and_eq_true] at h
        have h1 := natAbs_le h.1
        have h2 := small_bound h.2 x
        simp only [lin, s1, List.getD_cons_zero]
        have e : (c : ℝ) * y + lin r x - δ * y = ((c - δ : ℤ) : ℝ) * y + lin r x := by
          push_cast; ring
        rw [e]
        calc _ ≤ |((c - δ : ℤ) : ℝ) * y| + |lin r x| := abs_add_le _ _
          _ ≤ η * |y| + η * s1 x := by
            rw [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) h2
          _ = _ := by ring
      | succ k =>
        simp only [rowOK, Bool.and_eq_true] at h
        have h1 := natAbs_le h.1
        have h2 := ih h.2 x
        simp only [lin, s1, List.getD_cons_succ]
        have e : (c : ℝ) * y + lin r x - δ * x.getD k 0 = c * y + (lin r x - δ * x.getD k 0) := by
          ring
        rw [e]
        calc _ ≤ |(c : ℝ) * y| + |lin r x - δ * x.getD k 0| := abs_add_le _ _
          _ ≤ η * |y| + η * s1 x := by
            rw [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) h2
          _ = _ := by ring

lemma rowsOK_bound {δ : ℤ} {η : ℕ} (G : List (List ℤ)) (k : ℕ) (h : rowsOK δ η k G = true)
    (x w : List ℝ) (hw : w = x.drop k) (hl : G.length = w.length) :
    δ * s2 w - η * s1 x * s1 w ≤ quad G w x := by
  induction G generalizing k w with
  | nil =>
    have : w = [] := List.length_eq_zero_iff.1 (by simpa using hl.symm)
    subst this; simp [quad, s1, s2]
  | cons r G ih =>
    cases w with
    | nil => simp at hl
    | cons y w =>
      simp only [rowsOK, Bool.and_eq_true] at h
      have hy : x.getD k 0 = y := by
        have := congrArg (fun l : List ℝ => l.getD 0 0) hw
        simpa [List.getD, List.getElem?_drop] using this.symm
      have hw' : w = x.drop (k + 1) := by
        have := congrArg List.tail hw
        simpa [List.tail_drop] using this
      have h1 := ih (k + 1) h.2 w hw' (by simpa using hl)
      have h2 := rowOK_bound h.1 x
      rw [hy] at h2
      simp only [quad, s1, s2]
      have h3 : |y * (lin r x - δ * y)| ≤ |y| * (η * s1 x) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      have h4 := (abs_le.1 h3).1
      nlinarith

/-- `G = Σ v vᵀ + E` with `v` in `Ls` and `E` (of size `n`) close to `δ` times the identity. -/
def psd (n δ η : ℕ) : List (List ℤ) → List (List ℤ) → Bool
  | G, [] => rowsOK δ η 0 G && Nat.beq G.length n && Nat.ble (η * n) δ
  | G, v :: Ls => psd n δ η (subO v G v) Ls

lemma quad_nonneg (n δ η : ℕ) (G Ls : List (List ℤ)) (h : psd n δ η G Ls = true) (x : List ℝ)
    (hl : n = x.length) : 0 ≤ quad G x x := by
  induction Ls generalizing G with
  | nil =>
    simp only [psd, Bool.and_eq_true] at h
    have h0 := Nat.eq_of_beq_eq_true h.1.2
    have h1 := rowsOK_bound G 0 h.1.1 x x (by simp) (h0.trans hl)
    have h2 := s1_sq x
    have h3 : ((η * n : ℕ) : ℝ) ≤ (δ : ℕ) := Nat.cast_le.2 (Nat.le_of_ble_eq_true h.2)
    rw [hl] at h3
    push_cast at h3 h1
    have h4 := s2_nonneg x
    have h5 : (0 : ℝ) ≤ η := Nat.cast_nonneg _
    have h6 := mul_le_mul_of_nonneg_left h2 h5
    have h7 := mul_le_mul_of_nonneg_right h3 h4
    nlinarith
  | cons v Ls ih =>
    simp only [psd] at h
    have := ih (subO v G v) h
    rw [quad_subO] at this
    nlinarith [mul_self_nonneg (lin v x)]

/-! #### Certificates -/

/-- The quadratic form with Gram matrix `G` in the polynomials `F`; `L, δ, η` witness that `G`
is positive semidefinite. -/
structure Block where
  F : List P
  G : List (List ℤ)
  L : List (List ℤ)
  δ : ℕ
  η : ℕ

/-- Blocks multiplied by the weight `c u^e v^f`. -/
structure Idx where
  c : ℕ
  e : ℕ
  f : ℕ
  blocks : List Block

/-- Certificate for `a ≤ h q ≤ b`; here `u = h q - a` and `v = b - h q`. -/
structure Cert where
  a : ℕ
  b : ℕ
  h : ℕ
  K : ℕ
  V : P
  S : List Idx

def lc : List ℤ → List P → P
  | c :: r, f :: F => add (smul c f) (lc r F)
  | [], _ => []
  | _ :: _, [] => []

def qf : List (List ℤ) → List P → List P → P
  | r :: G, f :: W, F => add (mul f (lc r F)) (qf G W F)
  | [], _, _ => []
  | _ :: _, [], _ => []

def okF : List P → Bool
  | [] => true
  | f :: F => okP f && okF F

def Block.ok (B : Block) : Bool := okF B.F && psd B.F.length B.δ B.η B.G B.L

def sumB : List Block → P
  | [] => []
  | B :: l => add (qf B.G B.F B.F) (sumB l)

def okB : List Block → Bool
  | [] => true
  | B :: l => B.ok && okB l

def ppow (p : P) : ℕ → P
  | 0 => [(0, 1)]
  | n + 1 => mul p (ppow p n)

def okPow (p : P) : ℕ → Bool
  | 0 => true
  | n + 1 => okP (ppow p n) && okPow p n

def uP (C : Cert) : P := [(0, -(C.a : ℤ)), (32768, (C.h : ℤ))]
def vP (C : Cert) : P := [(0, (C.b : ℤ)), (32768, -(C.h : ℤ))]

def wt (C : Cert) (I : Idx) : P := smul I.c (mul (ppow (uP C) I.e) (ppow (vP C) I.f))

def okI (C : Cert) (I : Idx) : Bool :=
  okB I.blocks && okP (sumB I.blocks) && okPow (uP C) I.e && okPow (vP C) I.f &&
    okP (ppow (uP C) I.e) && okP (ppow (vP C) I.f) && okP (wt C I)

def okS (C : Cert) : List Idx → Bool
  | [] => true
  | I :: l => okI C I && okS C l

def rhs (C : Cert) : List Idx → P
  | [] => []
  | I :: l => add (mul (wt C I) (sumB I.blocks)) (rhs C l)

def vx : P := [(1, -30), (32, 30)]
def vy : P := [(1, 3), (32, -3), (32769, 3), (33793, -3)]
def vz : P := [(33, 8), (1024, -8)]

/-- `K q (1 - X² Z) - 3 dV/dt` -/
def lhs (C : Cert) : P :=
  add [(32768, (C.K : ℤ)), (33794, -(C.K : ℤ))]
    (smul (-1) (add (mul vx (dX C.V)) (add (mul vy (dY C.V)) (mul vz (dZ C.V)))))

def Cert.check (C : Cert) : Bool :=
  okP (dX C.V) && okP (dY C.V) && okP (dZ C.V) && okS C C.S && Nat.blt 0 C.K &&
    allZero (add (lhs C) (smul (-1) (rhs C C.S)))

section
variable (X Y Z q : ℝ)

lemma okF_lc (r : List ℤ) {F : List P} (h : okF F = true) : okP (lc r F) = true := by
  induction F generalizing r with
  | nil => cases r <;> rfl
  | cons f F ih =>
    simp only [okF, Bool.and_eq_true] at h
    cases r with
    | nil => rfl
    | cons c r => exact okP_add (okP_smul c h.1) (ih r h.2)

lemma pev_lc (r : List ℤ) (F : List P) :
    pev X Y Z q (lc r F) = lin r (F.map (pev X Y Z q)) := by
  induction F generalizing r with
  | nil => cases r <;> simp [lc, lin, pev]
  | cons f F ih =>
    cases r with
    | nil => simp [lc, lin, pev]
    | cons c r => simp only [lc, List.map, lin, pev_add, pev_smul, ih]

lemma pev_qf (G : List (List ℤ)) {W F : List P} (hW : okF W = true) (hF : okF F = true) :
    pev X Y Z q (qf G W F) = quad G (W.map (pev X Y Z q)) (F.map (pev X Y Z q)) := by
  induction W generalizing G with
  | nil => cases G <;> simp [qf, quad, pev]
  | cons f W ih =>
    simp only [okF, Bool.and_eq_true] at hW
    cases G with
    | nil => simp [qf, quad, pev]
    | cons r G =>
      simp only [qf, List.map, quad, pev_add, pev_mul X Y Z q hW.1 (okF_lc r hF), pev_lc, ih G hW.2]

lemma sumB_nonneg {l : List Block} (h : okB l = true) : 0 ≤ pev X Y Z q (sumB l) := by
  induction l with
  | nil => simp [sumB, pev]
  | cons B l ih =>
    simp only [okB, Block.ok, Bool.and_eq_true] at h
    simp only [sumB, pev_add, pev_qf X Y Z q B.G h.1.1 h.1.1]
    exact add_nonneg (quad_nonneg _ _ _ _ _ h.1.2 _ (by simp)) (ih h.2)

lemma pev_ppow {p : P} (hp : okP p = true) {n : ℕ} (h : okPow p n = true) :
    pev X Y Z q (ppow p n) = pev X Y Z q p ^ n := by
  induction n with
  | zero => simp [ppow, pev, mon]
  | succ n ih =>
    simp only [okPow, Bool.and_eq_true] at h
    rw [ppow, pev_mul X Y Z q hp h.1, ih h.2, pow_succ]; ring

lemma rhs_nonneg (C : Cert) {l : List Idx} (h : okS C l = true)
    (h1 : (C.a : ℝ) ≤ C.h * q) (h2 : (C.h : ℝ) * q ≤ C.b) : 0 ≤ pev X Y Z q (rhs C l) := by
  have hu : 0 ≤ pev X Y Z q (uP C) := by simp [uP, pev, mon]; linarith
  have hv : 0 ≤ pev X Y Z q (vP C) := by simp [vP, pev, mon]; linarith
  have ou : okP (uP C) = true := rfl
  have ov : okP (vP C) = true := rfl
  induction l with
  | nil => simp [rhs, pev]
  | cons I l ih =>
    simp only [okS, okI, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ := h
    rw [rhs, pev_add, pev_mul X Y Z q a7 a2]
    refine add_nonneg (mul_nonneg ?_ (sumB_nonneg X Y Z q a1)) (ih a8)
    rw [wt, pev_smul, pev_mul X Y Z q a5 a6, pev_ppow X Y Z q ou a3, pev_ppow X Y Z q ov a4]
    push_cast
    positivity

theorem Cert.sound (C : Cert) (h : C.check = true)
    (h1 : (C.a : ℝ) ≤ C.h * q) (h2 : (C.h : ℝ) * q ≤ C.b) :
    pev X Y Z q (dX C.V) * (10 * (Y - X)) + pev X Y Z q (dY C.V) * ((q + 1) * X - Y - q * X * Z)
      + pev X Y Z q (dZ C.V) * (8 / 3 * (X * Y - Z)) ≤ C.K * q / 3 * (1 - X ^ 2 * Z) := by
  simp only [Cert.check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := h
  have e := pev_allZero X Y Z q a6
  have p := rhs_nonneg X Y Z q C a4 h1 h2
  have ox : okP vx = true := rfl
  have oy : okP vy = true := rfl
  have oz : okP vz = true := rfl
  have ex : pev X Y Z q vx = 30 * (Y - X) := by simp [vx, pev, mon]; ring
  have ey : pev X Y Z q vy = 3 * ((q + 1) * X - Y - q * X * Z) := by simp [vy, pev, mon]; ring
  have ez : pev X Y Z q vz = 8 * (X * Y - Z) := by simp [vz, pev, mon]; ring
  have ek : pev X Y Z q [(32768, (C.K : ℤ)), (33794, -(C.K : ℤ))] = C.K * q * (1 - X ^ 2 * Z) := by
    simp [pev, mon]; ring
  rw [pev_add, pev_smul, lhs, pev_add, pev_smul, pev_add, pev_add, pev_mul X Y Z q ox a1,
    pev_mul X Y Z q oy a2, pev_mul X Y Z q oz a3, ex, ey, ez, ek] at e
  push_cast at e
  linarith
end

/-- A checked certificate gives the sharp upper bound for `1 + a/h ≤ r ≤ 1 + b/h`. -/
theorem mean_le_of_check (C : Cert) (h : C.check = true) {r : ℝ} (hr : 1 < r)
    (h1 : (C.a : ℝ) ≤ C.h * (r - 1)) (h2 : (C.h : ℝ) * (r - 1) ≤ C.b) {x y z : ℝ → ℝ}
    (hs : IsLorenzSolution r x y z) : meanX2Z x z ≤ ((8 / 3 * (r - 1) ^ 2 : ℝ) : EReal) := by
  have hK : 0 < (C.K : ℝ) := by
    have := h
    simp only [Cert.check, Bool.and_eq_true, Nat.blt_eq] at this
    exact_mod_cast this.1.2
  have hq : 0 < r - 1 := by linarith
  exact hs.mean_le_of_certificate hr (fun X Y Z => pev X Y Z (r - 1) C.V)
    (fun X Y Z => pev X Y Z (r - 1) (dX C.V)) (fun X Y Z => pev X Y Z (r - 1) (dY C.V))
    (fun X Y Z => pev X Y Z (r - 1) (dZ C.V)) (C.K * (r - 1) / 3) (by positivity)
    (pev_continuous C.V (r - 1)) (pev_hasDerivAt C.V (r - 1))
    (fun X Y Z => C.sound X Y Z (r - 1) h h1 h2)

end LorenzMean
