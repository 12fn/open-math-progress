import Geom
open Finset

namespace Ico
noncomputable section
open Classical

/-! ## Definitions (see faithfulness.md) -/

/-- the set of bond angles of `X` -/
def angles (X : Finset V) : Finset ℝ :=
  X.offDiag.image fun p => InnerProductGeometry.angle p.1 p.2

/-- the number of unordered pairs of distinct points of `X` at angle `θ` -/
def mult (X : Finset V) (θ : ℝ) : ℕ :=
  #{s ∈ X.powersetCard 2 | ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ InnerProductGeometry.angle x y = θ}

/-- the extracopularity parameter, equation (15) of arXiv:2602.10779 -/
def E (X : Finset V) : ℝ :=
  (∑ θ ∈ angles X, (mult X θ : ℝ) * Real.logb 2 (mult X θ)) / ((#X).choose 2 : ℝ)

/-- the value of the regular icosahedron, multiplicities 30, 30, 6 -/
def Eico : ℝ := (60 * Real.logb 2 30 + 6 * Real.logb 2 6) / 66

/-! ## Unordered and ordered counts -/

lemma mult_two (X : Finset V) (θ : ℝ) :
    2 * mult X θ = #{p ∈ X.offDiag | InnerProductGeometry.angle p.1 p.2 = θ} := by
  let S := {s ∈ X.powersetCard 2 | ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ InnerProductGeometry.angle x y = θ}
  let P := {p ∈ X.offDiag | InnerProductGeometry.angle p.1 p.2 = θ}
  have hmap : ∀ p ∈ P, ({p.1, p.2} : Finset V) ∈ S := by
    intro p hp
    simp only [P, mem_filter, mem_offDiag] at hp
    simp only [S, mem_filter, mem_powersetCard]
    refine ⟨⟨?_, card_pair hp.1.2.2⟩, p.1, by simp, p.2, by simp, hp.1.2.2, hp.2⟩
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact hp.1.1
    · rw [mem_singleton.1 hz]; exact hp.1.2.1
  have hfib : ∀ s ∈ S, #{p ∈ P | ({p.1, p.2} : Finset V) = s} = 2 := by
    intro s hs
    simp only [S, mem_filter, mem_powersetCard] at hs
    obtain ⟨⟨hsX, hs2⟩, x, hx, y, hy, hxy, hθ⟩ := hs
    have hse : s = {x, y} := by
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · exact hx
        · rw [mem_singleton.1 hz]; exact hy
      · rw [hs2, card_pair hxy]
    have : {p ∈ P | ({p.1, p.2} : Finset V) = s} = {(x, y), (y, x)} := by
      ext ⟨u, v⟩
      simp only [P, mem_filter, mem_offDiag, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨_, _, huv⟩, _⟩, he⟩
        have hu : u ∈ ({x, y} : Finset V) := by rw [← hse, ← he]; simp
        have hv : v ∈ ({x, y} : Finset V) := by rw [← hse, ← he]; simp
        simp only [mem_insert, mem_singleton] at hu hv
        rcases hu with hu | hu <;> rcases hv with hv | hv
        · exact absurd (hu.trans hv.symm) huv
        · exact Or.inl ⟨hu, hv⟩
        · exact Or.inr ⟨hu, hv⟩
        · exact absurd (hu.trans hv.symm) huv
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨⟨hsX hx, hsX hy, hxy⟩, hθ⟩, hse.symm⟩
        · refine ⟨⟨⟨hsX hy, hsX hx, hxy.symm⟩, ?_⟩, ?_⟩
          · rw [InnerProductGeometry.angle_comm]; exact hθ
          · rw [hse, pair_comm]
    rw [this, card_pair]
    intro e; exact hxy (Prod.mk.injEq .. ▸ e).1
  have := card_eq_sum_card_fiberwise (f := fun p : V × V => ({p.1, p.2} : Finset V))
    (s := P) (t := S) hmap
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul] at this
  change 2 * #S = #P
  omega

lemma sum_mult (X : Finset V) : ∑ θ ∈ angles X, mult X θ = (#X).choose 2 := by
  have h : ∑ θ ∈ angles X, 2 * mult X θ = #X.offDiag := by
    rw [card_eq_sum_card_image (fun p : V × V => InnerProductGeometry.angle p.1 p.2) X.offDiag]
    exact sum_congr rfl fun θ _ => mult_two X θ
  rw [← mul_sum, offDiag_card] at h
  have h2 : 2 * (#X).choose 2 = #X * #X - #X := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd,
      Nat.mul_sub, mul_one]
  omega

lemma mult_cap (X : Finset V) {ρ : ℝ} (hρ : 0 < ρ) (hX : ∀ x ∈ X, ‖x‖ = ρ) (hk : #X ≤ 12)
    {θ : ℝ} (hθ : θ ∈ angles X) : 2 * mult X θ ≤ cap #X := by
  have hin : ∀ x ∈ X, ∀ y ∈ X, inner ℝ x y = ρ^2 * Real.cos (InnerProductGeometry.angle x y) := by
    intro x hx y hy
    have := InnerProductGeometry.cos_angle_mul_norm_mul_norm x y
    rw [hX x hx, hX y hy] at this
    rw [← this]; ring
  have hXr : ∀ x ∈ X, inner ℝ x x = ρ^2 := fun x hx => by
    rw [real_inner_self_eq_norm_sq, hX x hx]
  obtain ⟨⟨a, b⟩, hab, habθ⟩ := mem_image.1 hθ
  rw [mem_offDiag] at hab
  simp only at hab habθ
  have hcne : ρ^2 * Real.cos θ ≠ ρ^2 := by
    intro h
    rw [← habθ, ← hin a hab.1 b hab.2.1] at h
    have : inner ℝ (a - b) (a - b) = (0:ℝ) := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hXr a hab.1, hXr b hab.2.1,
        real_inner_comm a b, h]; ring
    exact hab.2.2 (sub_eq_zero.1 (inner_self_eq_zero.1 this))
  refine le_trans ?_ (all_cap X (by positivity : 0 < ρ^2) hXr hk hcne)
  rw [mult_two, adjS]
  have : ∑ x ∈ X, #{y ∈ X | Adj (ρ^2 * Real.cos θ) x y}
      = #((X ×ˢ X).filter fun p => Adj (ρ^2 * Real.cos θ) p.1 p.2) := by
    rw [card_filter, sum_product]
    exact sum_congr rfl fun x _ => by rw [card_filter]
  rw [this]
  refine card_le_card fun p hp => ?_
  rw [mem_filter, mem_offDiag] at hp
  rw [mem_filter, mem_product]
  exact ⟨⟨hp.1.1, hp.1.2.1⟩, by rw [← hp.2]; exact hin _ hp.1.1 _ hp.1.2.1⟩

/-! ## The analytic step -/

lemma lg_mono {m n : ℕ} (h : m ≤ n) : Real.logb 2 m ≤ Real.logb 2 n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, Real.logb_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  · exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hm) (by exact_mod_cast h)

lemma two_largest {ι : Type*} (T : Finset ι) (n : ι → ℕ) (C ν : ℕ) (hn : ∀ i ∈ T, n i ≤ C)
    (hs : ∑ i ∈ T, n i = ν) (hν : 0 < ν) :
    ∃ a b : ℕ, a ≤ C ∧ b ≤ a ∧ a + b ≤ ν ∧ (b = 0 → a = ν) ∧
      ∑ i ∈ T, (n i : ℝ) * Real.logb 2 (n i) ≤ a * Real.logb 2 a + b * Real.logb 2 b
        + ((ν - a - b : ℕ) : ℝ) * Real.logb 2 ((min b (ν - a - b) : ℕ) : ℝ) := by
  have hT : T.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl; simp at hs; omega
  obtain ⟨i, hi, him⟩ := exists_max_image T n hT
  have hs1 : n i + ∑ x ∈ T.erase i, n x = ν := by rw [add_sum_erase _ _ hi, hs]
  rw [← add_sum_erase _ _ hi]
  rcases (T.erase i).eq_empty_or_nonempty with h0 | h0
  · rw [h0, sum_empty] at hs1 ⊢
    refine ⟨n i, 0, hn i hi, by omega, by omega, fun _ => by omega, ?_⟩
    simp
  · obtain ⟨j, hj, hjm⟩ := exists_max_image (T.erase i) n h0
    have hs2 : n j + ∑ x ∈ (T.erase i).erase j, n x = ∑ x ∈ T.erase i, n x := add_sum_erase _ _ hj
    rw [← add_sum_erase _ _ hj]
    have hR : ∑ x ∈ (T.erase i).erase j, n x = ν - n i - n j := by omega
    refine ⟨n i, n j, hn i hi, him j (mem_of_mem_erase hj), by omega, ?_, ?_⟩
    · intro h
      have : ∑ x ∈ T.erase i, n x = 0 := sum_eq_zero fun x hx => by have := hjm x hx; omega
      omega
    · have : ∑ x ∈ (T.erase i).erase j, (n x : ℝ) * Real.logb 2 (n x) ≤
          ∑ x ∈ (T.erase i).erase j, (n x : ℝ) *
            Real.logb 2 ((min (n j) (ν - n i - n j) : ℕ) : ℝ) := by
        refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (lg_mono ?_) (Nat.cast_nonneg _)
        refine le_min (hjm x (mem_of_mem_erase hx)) ?_
        rw [← hR]; exact single_le_sum (fun _ _ => Nat.zero_le _) hx
      rw [← sum_mul, ← Nat.cast_sum, hR] at this
      linarith

def chk (ν C p q : ℕ) : Bool :=
  (List.range (C+1)).all fun a => (List.range (a+1)).all fun b =>
    !(decide (a + b ≤ ν) && (b != 0 || a == ν)) ||
      decide ((a^a * b^b * (min b (ν - a - b))^(ν - a - b))^p ≤ (30^60 * 6^6)^q)

lemma chk12 : chk 66 30 1 1 = true := by decide +kernel
lemma chk11 : chk 55 27 66 55 = true := by decide +kernel

lemma lg_self (a : ℕ) : (a : ℝ) * Real.logb 2 a = Real.logb 2 ((a^a : ℕ) : ℝ) := by
  push_cast; rw [Real.logb_pow]

lemma Eico_eq : (66 : ℝ) * Eico = Real.logb 2 ((30^60 * 6^6 : ℕ) : ℝ) := by
  rw [Eico, Nat.cast_mul, Real.logb_mul (by exact_mod_cast (by norm_num : (30^60 : ℕ) ≠ 0))
    (by exact_mod_cast (by norm_num : (6^6 : ℕ) ≠ 0)), Nat.cast_pow, Nat.cast_pow,
    Real.logb_pow, Real.logb_pow]
  simp only [Nat.cast_ofNat]; ring

lemma entropy_bound {ι : Type*} (T : Finset ι) (n : ι → ℕ) (C ν p q : ℕ)
    (hn : ∀ i ∈ T, n i ≤ C) (hs : ∑ i ∈ T, n i = ν) (hν : 0 < ν) (hp : 0 < p)
    (hc : chk ν C p q = true) :
    (p : ℝ) * ∑ i ∈ T, (n i : ℝ) * Real.logb 2 (n i) ≤ q * (66 * Eico) := by
  obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := two_largest T n C ν hn hs hν
  have hc' := hc
  simp only [chk, List.all_eq_true, List.mem_range] at hc'
  have h6 := hc' a (by omega) b (by omega)
  have hcond : (decide (a + b ≤ ν) && (b != 0 || a == ν)) = true := by
    rw [Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨by simpa using h3, ?_⟩
    by_cases hb : b = 0
    · right; simpa using h4 hb
    · left; simpa using hb
  rw [hcond] at h6
  simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at h6
  have hpos : ∀ m : ℕ, 0 < m^m := fun m => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · norm_num
    · exact pow_pos hm m
  have hmin : 0 < (min b (ν - a - b))^(ν - a - b) := by
    rcases Nat.eq_zero_or_pos (ν - a - b) with h | h
    · rw [h]; simp
    · refine pow_pos (lt_min ?_ h) _
      by_contra hb
      have := h4 (by omega); omega
  have key : (a : ℝ) * Real.logb 2 a + b * Real.logb 2 b
        + ((ν - a - b : ℕ) : ℝ) * Real.logb 2 ((min b (ν - a - b) : ℕ) : ℝ)
      = Real.logb 2 ((a^a * b^b * (min b (ν - a - b))^(ν - a - b) : ℕ) : ℝ) := by
    rw [lg_self, lg_self, ← Real.logb_pow, ← Nat.cast_pow, Nat.cast_mul, Nat.cast_mul,
      Real.logb_mul, Real.logb_mul]
    · exact_mod_cast (hpos a).ne'
    · exact_mod_cast (hpos b).ne'
    · exact_mod_cast (Nat.mul_pos (hpos a) (hpos b)).ne'
    · exact_mod_cast hmin.ne'
  have hR : (66 : ℝ) * Eico = Real.logb 2 ((30^60 * 6^6 : ℕ) : ℝ) := Eico_eq
  calc (p : ℝ) * ∑ i ∈ T, (n i : ℝ) * Real.logb 2 (n i)
      ≤ p * Real.logb 2 ((a^a * b^b * (min b (ν - a - b))^(ν - a - b) : ℕ) : ℝ) := by
        rw [← key]; exact mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)
    _ = Real.logb 2 (((a^a * b^b * (min b (ν - a - b))^(ν - a - b))^p : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Real.logb_pow]
    _ ≤ Real.logb 2 (((30^60 * 6^6)^q : ℕ) : ℝ) := lg_mono h6
    _ = q * (66 * Eico) := by rw [hR, Nat.cast_pow, Real.logb_pow]

lemma lg25 : Real.logb 2 (25:ℕ) ≤ Eico := by
  have : (66 : ℝ) * Real.logb 2 (25:ℕ) ≤ 66 * Eico := by
    have hR : (66 : ℝ) * Eico = Real.logb 2 ((30^60 * 6^6 : ℕ) : ℝ) := Eico_eq
    rw [hR]
    calc (66 : ℝ) * Real.logb 2 (25:ℕ) = Real.logb 2 ((25^66 : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Real.logb_pow]; norm_num
      _ ≤ _ := lg_mono (by norm_num)
  linarith

/-! ## The theorem -/

/-- **Theorem.** A set of at most 12 vectors of equal length in `ℝ³` has extracopularity
parameter at most that of the regular icosahedron. -/
theorem extracopularity_le (X : Finset V) (ρ : ℝ) (hρ : 0 < ρ) (hX : ∀ x ∈ X, ‖x‖ = ρ)
    (hk : #X ≤ 12) : E X ≤ Eico := by
  have hcap : ∀ θ ∈ angles X, 2 * mult X θ ≤ cap #X := fun θ hθ => mult_cap X hρ hX hk hθ
  have hsum := sum_mult X
  have h25 := lg25
  have h0 : (0:ℝ) ≤ Eico :=
    le_trans (Real.logb_nonneg (by norm_num) (by norm_num)) h25
  rcases le_or_gt #X 10 with h | h
  · have hb : ∑ θ ∈ angles X, (mult X θ : ℝ) * Real.logb 2 (mult X θ)
        ≤ ((#X).choose 2 : ℝ) * Eico := by
      rw [← hsum, Nat.cast_sum, sum_mul]
      refine sum_le_sum fun θ hθ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have := hcap θ hθ
      rw [cap, if_pos h] at this
      exact (lg_mono (by omega)).trans h25
    rw [E]
    rcases (Nat.cast_nonneg ((#X).choose 2) : (0:ℝ) ≤ _).eq_or_lt with hz | hz
    · rw [← hz, div_zero]; exact h0
    · rw [div_le_iff₀ hz, mul_comm]; exact hb
  · rcases (by omega : #X = 11 ∨ #X = 12) with h' | h'
    · have hh := entropy_bound (angles X) (mult X) 27 55 66 55
        (fun θ hθ => by
          have := hcap θ hθ
          rw [cap, h'] at this; norm_num at this; omega)
        (by rw [hsum, h']; rfl) (by norm_num) (by norm_num) chk11
      rw [E, h', show (Nat.choose 11 2 : ℕ) = 55 from rfl]
      rw [div_le_iff₀ (by norm_num)]
      push_cast at hh ⊢; linarith
    · have hh := entropy_bound (angles X) (mult X) 30 66 1 1
        (fun θ hθ => by
          have := hcap θ hθ
          rw [cap, h'] at this; norm_num at this; omega)
        (by rw [hsum, h']; rfl) (by norm_num) (by norm_num) chk12
      rw [E, h', show (Nat.choose 12 2 : ℕ) = 66 from rfl]
      rw [div_le_iff₀ (by norm_num)]
      push_cast at hh ⊢; linarith
/-! ## The icosahedron attains the value -/

/-- integers `m + n φ` -/
def zmul (a b : ℤ × ℤ) : ℤ × ℤ := (a.1*b.1 + a.2*b.2, a.1*b.2 + a.2*b.1 + a.2*b.2)
def ev (a : ℤ × ℤ) : ℝ := a.1 + a.2 * Real.goldenRatio

lemma ev_mul (a b : ℤ × ℤ) : ev a * ev b = ev (zmul a b) := by
  simp only [ev, zmul]; push_cast
  linear_combination (a.2 * b.2 : ℝ) * Real.goldenRatio_sq
lemma ev_add (a b : ℤ × ℤ) : ev a + ev b = ev (a + b) := by
  simp only [ev, Prod.fst_add, Prod.snd_add]; push_cast; ring

/-- the vertices `(0, ±1, ±φ)` and their cyclic shifts -/
def pt : Fin 12 → Fin 3 → ℤ × ℤ :=
  ![![(0,0),(1,0),(0,1)], ![(0,0),(1,0),(0,-1)], ![(0,0),(-1,0),(0,1)], ![(0,0),(-1,0),(0,-1)],
    ![(1,0),(0,1),(0,0)], ![(1,0),(0,-1),(0,0)], ![(-1,0),(0,1),(0,0)], ![(-1,0),(0,-1),(0,0)],
    ![(0,1),(0,0),(1,0)], ![(0,-1),(0,0),(1,0)], ![(0,1),(0,0),(-1,0)], ![(0,-1),(0,0),(-1,0)]]

def zdot (i j : Fin 12) : ℤ × ℤ :=
  zmul (pt i 0) (pt j 0) + zmul (pt i 1) (pt j 1) + zmul (pt i 2) (pt j 2)

def vtx (i : Fin 12) : V := !₂[ev (pt i 0), ev (pt i 1), ev (pt i 2)]

/-- vertex set of a regular icosahedron -/
def icosahedron : Finset V := univ.image vtx

lemma inner_vtx (i j : Fin 12) : inner ℝ (vtx i) (vtx j) = ev (zdot i j) := by
  rw [inner_eq, zdot, ← ev_add, ← ev_add, ← ev_mul, ← ev_mul, ← ev_mul]
  simp [vtx]

lemma zdot_cases : ∀ i j : Fin 12, i ≠ j → zdot i j = (0,1) ∨ zdot i j = (0,-1) ∨
    zdot i j = (-2,-1) := by decide +kernel
lemma zdot_self : ∀ i : Fin 12, zdot i i = (2,1) := by decide +kernel

lemma phi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos

lemma vtx_inj : Function.Injective vtx := by
  intro i j h
  by_contra hne
  have h1 := inner_vtx i j
  rw [← h, inner_vtx, zdot_self] at h1
  have := phi_pos
  rcases zdot_cases i j hne with e | e | e <;> rw [e] at h1 <;> simp only [ev] at h1 <;>
    push_cast at h1 <;> linarith

lemma norm_vtx (i : Fin 12) : ‖vtx i‖ = Real.sqrt (2 + Real.goldenRatio) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_vtx, zdot_self]
  congr 1; simp [ev]

/-- angle belonging to an inner product -/
def ang (z : ℤ × ℤ) : ℝ := Real.arccos (ev z / (2 + Real.goldenRatio))

lemma angle_vtx (i j : Fin 12) : InnerProductGeometry.angle (vtx i) (vtx j) = ang (zdot i j) := by
  rw [InnerProductGeometry.angle, norm_vtx, norm_vtx, inner_vtx, Real.mul_self_sqrt, ang]
  have := phi_pos; linarith

lemma ang_inj {y z : ℤ × ℤ} (hy : y = (0,1) ∨ y = (0,-1) ∨ y = (-2,-1))
    (hz : z = (0,1) ∨ z = (0,-1) ∨ z = (-2,-1)) (h : ang y = ang z) : y = z := by
  have hp := phi_pos
  have hd : 0 < 2 + Real.goldenRatio := by linarith
  have hr : ∀ w : ℤ × ℤ, w = (0,1) ∨ w = (0,-1) ∨ w = (-2,-1) →
      -1 ≤ ev w / (2 + Real.goldenRatio) ∧ ev w / (2 + Real.goldenRatio) ≤ 1 := by
    intro w hw
    rw [le_div_iff₀ hd, div_le_iff₀ hd]
    rcases hw with rfl | rfl | rfl <;> simp only [ev] <;> push_cast <;> constructor <;> linarith
  have := Real.arccos_injOn (hr y hy) (hr z hz) h
  rw [div_left_inj' hd.ne'] at this
  rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;> first | rfl | skip
  all_goals exfalso; simp only [ev] at this; push_cast at this; linarith

lemma mult_ico (z : ℤ × ℤ) (hz : z = (0,1) ∨ z = (0,-1) ∨ z = (-2,-1)) :
    2 * mult icosahedron (ang z) = #{p : Fin 12 × Fin 12 | p.1 ≠ p.2 ∧ zdot p.1 p.2 = z} := by
  rw [mult_two]
  symm
  refine card_bij (fun p _ => (vtx p.1, vtx p.2)) ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp
    simp only [mem_filter, mem_univ, true_and] at hp
    rw [mem_filter, mem_offDiag]
    refine ⟨⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _),
      fun h => hp.1 (vtx_inj h)⟩, ?_⟩
    simp only [angle_vtx, hp.2]
  · rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨vtx_inj h.1, vtx_inj h.2⟩
  · rintro ⟨x, y⟩ hp
    rw [mem_filter, mem_offDiag] at hp
    obtain ⟨⟨hx, hy, hxy⟩, ha⟩ := hp
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    obtain ⟨j, _, rfl⟩ := mem_image.1 hy
    have hij : i ≠ j := fun h => hxy (by simp only [h])
    refine ⟨(i, j), ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    simp only [angle_vtx] at ha
    exact ⟨hij, ang_inj (zdot_cases i j hij) hz ha⟩

lemma angles_ico : angles icosahedron = {ang (0,1), ang (0,-1), ang (-2,-1)} := by
  ext θ
  simp only [angles, mem_image, mem_offDiag, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    obtain ⟨j, _, rfl⟩ := mem_image.1 hy
    have hij : i ≠ j := fun h => hxy (by simp only [h])
    simp only [angle_vtx]
    rcases zdot_cases i j hij with e | e | e <;> simp [e]
  · have mk : ∀ i j : Fin 12, i ≠ j → ∀ z, zdot i j = z → ∃ a : V × V,
        (a.1 ∈ icosahedron ∧ a.2 ∈ icosahedron ∧ a.1 ≠ a.2) ∧
          InnerProductGeometry.angle a.1 a.2 = ang z := by
      rintro i j hij z rfl
      exact ⟨(vtx i, vtx j), ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _),
        fun h => hij (vtx_inj h)⟩, angle_vtx i j⟩
    rintro (rfl | rfl | rfl)
    · exact mk 0 2 (by decide) _ (by decide +kernel)
    · exact mk 0 1 (by decide) _ (by decide +kernel)
    · exact mk 0 3 (by decide) _ (by decide +kernel)

lemma card_ico : #icosahedron = 12 := by
  rw [icosahedron, card_image_of_injective _ vtx_inj]; rfl

lemma cnt1 : #{p : Fin 12 × Fin 12 | p.1 ≠ p.2 ∧ zdot p.1 p.2 = (0,1)} = 60 := by decide +kernel
lemma cnt2 : #{p : Fin 12 × Fin 12 | p.1 ≠ p.2 ∧ zdot p.1 p.2 = (0,-1)} = 60 := by decide +kernel
lemma cnt3 : #{p : Fin 12 × Fin 12 | p.1 ≠ p.2 ∧ zdot p.1 p.2 = (-2,-1)} = 12 := by decide +kernel

/-- The regular icosahedron has 12 vertices of equal length and attains the bound. -/
theorem icosahedron_attains : #icosahedron = 12 ∧
    (∀ x ∈ icosahedron, ‖x‖ = Real.sqrt (2 + Real.goldenRatio)) ∧ E icosahedron = Eico := by
  refine ⟨card_ico, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    exact norm_vtx i
  · have m1 : mult icosahedron (ang (0,1)) = 30 := by
      have := mult_ico (0,1) (by simp); rw [cnt1] at this; omega
    have m2 : mult icosahedron (ang (0,-1)) = 30 := by
      have := mult_ico (0,-1) (by simp); rw [cnt2] at this; omega
    have m3 : mult icosahedron (ang (-2,-1)) = 6 := by
      have := mult_ico (-2,-1) (by simp); rw [cnt3] at this; omega
    have n1 : ang (0,1) ≠ ang (0,-1) := fun h => by
      have := ang_inj (by simp) (by simp) h; revert this; decide
    have n2 : ang (0,1) ≠ ang (-2,-1) := fun h => by
      have := ang_inj (by simp) (by simp) h; revert this; decide
    have n3 : ang (0,-1) ≠ ang (-2,-1) := fun h => by
      have := ang_inj (by simp) (by simp) h; revert this; decide
    rw [E, angles_ico, card_ico, sum_insert (by simp [n1, n2]), sum_insert (by simp [n3]),
      sum_singleton, m1, m2, m3, Eico, show (Nat.choose 12 2 : ℕ) = 66 from rfl]
    push_cast; ring

/-- **The conjecture.** Among sets of at most 12 vectors of equal positive length in `ℝ³`, the
icosahedron maximises the extracopularity parameter. -/
theorem icosahedron_maximises (X : Finset V) (ρ : ℝ) (hρ : 0 < ρ) (hX : ∀ x ∈ X, ‖x‖ = ρ)
    (hk : #X ≤ 12) : E X ≤ E icosahedron :=
  icosahedron_attains.2.2 ▸ extracopularity_le X ρ hρ hX hk
end
end Ico

#print axioms Ico.extracopularity_le
#print axioms Ico.icosahedron_attains
#print axioms Ico.icosahedron_maximises
