import Main
import Struct
set_option linter.unusedSectionVars false
open Finset

namespace Ico
noncomputable section
open Classical

/-! ## From the inner product table to the icosahedron -/

lemma frame_s {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {x y z w w' w'' : V}
    (F : Frame r s x y z w w' w'') (h1 : x ≠ y) (h2 : x ≠ -y) :
    r = (2 * Real.goldenRatio - 1) * s := by
  have hp := nn_pos F.xx F.yy h1 h2
  obtain ⟨t, t0, t1, t2⟩ := perp (w := w - z) hp
    (by rw [inner_sub_left, real_inner_comm x w, real_inner_comm x z, F.xw, F.xz, sub_self])
    (by rw [inner_sub_left, real_inner_comm y w, real_inner_comm y z, F.yw, F.yz, sub_self])
  simp only [PiLp.sub_apply] at t0 t1 t2
  have xx := F.xx; have yy := F.yy; have zz := F.zz
  have xy := F.xy; have xz := F.xz; have yz := F.yz
  have ww := F.ww; have zw := F.zw
  rw [inner_eq] at xx yy zz xy xz yz ww zw
  have w0 : w 0 = z 0 + t * crs x y 0 := by linarith
  have w1 : w 1 = z 1 + t * crs x y 1 := by linarith
  have w2 : w 2 = z 2 + t * crs x y 2 := by linarith
  set d := z 0 * crs x y 0 + z 1 * crs x y 1 + z 2 * crs x y 2 with hd
  have e1 : t * d = -(r + s) := by
    rw [w0, w1, w2] at zw; rw [hd]; linear_combination zw - zz
  have e2 : t^2 * nn x y = 2 * (r + s) := by
    rw [w0, w1, w2] at ww
    have : t^2 * nn x y = -2 * (t * d) := by
      rw [hd]; simp only [nn]; linear_combination ww - zz
    rw [this, e1]; ring
  have e3 : nn x y = r^2 - s^2 := by
    have : nn x y = (x 0 * x 0 + x 1 * x 1 + x 2 * x 2) * (y 0 * y 0 + y 1 * y 1 + y 2 * y 2)
        - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2)^2 := by
      simp [nn, crs]; ring
    rw [this, xx, yy, xy]; ring
  have e4 : d^2 = r^3 + 2 * s^3 - 3 * r * s^2 := by
    have : d^2 = (x 0 * x 0 + x 1 * x 1 + x 2 * x 2) * (y 0 * y 0 + y 1 * y 1 + y 2 * y 2)
          * (z 0 * z 0 + z 1 * z 1 + z 2 * z 2)
        + 2 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) * (x 0 * z 0 + x 1 * z 1 + x 2 * z 2)
          * (y 0 * z 0 + y 1 * z 1 + y 2 * z 2)
        - (x 0 * x 0 + x 1 * x 1 + x 2 * x 2) * (y 0 * z 0 + y 1 * z 1 + y 2 * z 2)^2
        - (y 0 * y 0 + y 1 * y 1 + y 2 * y 2) * (x 0 * z 0 + x 1 * z 1 + x 2 * z 2)^2
        - (z 0 * z 0 + z 1 * z 1 + z 2 * z 2) * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2)^2 := by
      rw [hd]; simp [crs]; ring
    rw [this, xx, yy, zz, xy, xz, yz]; ring
  rw [e3] at hp e2
  have hrs : 0 < r - s := by
    have : 0 < (r - s) * (r + s) := by linarith
    exact (pos_iff_pos_of_mul_pos this).2 (by linarith)
  have e5 : (r + s) * (r - s) * (r^2 - 5 * s^2) = 0 := by
    have h : (t * d)^2 * (r^2 - s^2) = 2 * (r + s) * d^2 := by rw [← e2]; ring
    rw [e1, e4] at h
    linear_combination -h
  have e6 : r^2 - 5 * s^2 = 0 := (mul_eq_zero.1 e5).resolve_left (by positivity)
  have hg := Real.goldenRatio_sq
  have h1g := Real.one_lt_goldenRatio
  have hq : (2 * Real.goldenRatio - 1)^2 = 5 := by linear_combination 4 * hg
  have hpos : 0 < (2 * Real.goldenRatio - 1) * s := mul_pos (by linarith) hs
  have : (r - (2 * Real.goldenRatio - 1) * s) * (r + (2 * Real.goldenRatio - 1) * s) = 0 := by
    linear_combination e6 - s^2 * hq
  rcases mul_eq_zero.1 this with h | h <;> linarith

/-- the fourth vertex is determined by the other three -/
lemma fourth {s g : ℝ} (hg : g^2 = g + 1) {x y z w : V}
    (xx : inner ℝ x x = (2*g-1)*s) (yy : inner ℝ y y = (2*g-1)*s) (zz : inner ℝ z z = (2*g-1)*s)
    (ww : inner ℝ w w = (2*g-1)*s) (xy : inner ℝ x y = s) (xz : inner ℝ x z = s)
    (yz : inner ℝ y z = s) (xw : inner ℝ x w = s) (yw : inner ℝ y w = s)
    (zw : inner ℝ z w = -s) : w = (g-1) • (x + y) - z := by
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  rw [inner_eq] at *
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination ww + (g-1)^2 * (xx + yy + 2 * xy) + zz - 2 * (g-1) * (xw + yw) + 2 * zw
    - 2 * (g-1) * (xz + yz) + (4 * s * g - 4 * s) * hg

lemma cross_term {s g : ℝ} (hg : g^2 = g + 1) {x y z : V}
    (xx : inner ℝ x x = (2*g-1)*s) (yy : inner ℝ y y = (2*g-1)*s) (zz : inner ℝ z z = (2*g-1)*s)
    (xy : inner ℝ x y = s) (xz : inner ℝ x z = s) (yz : inner ℝ y z = s) :
    inner ℝ ((g-1) • (x + y) - z) ((g-1) • (x + z) - y) = -s := by
  rw [inner_eq] at *
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (g-1)^2 * (xx + xy + xz + yz) - (g-1) * (xy + yy) - (g-1) * (xz + zz) + yz
    + (2 * s * g - 4 * s) * hg

/-- `X` is the vertex set of a regular icosahedron: it can be labelled by the twelve vertices
`(0, ±1, ±φ)` (and cyclic shifts) so that all distances are multiplied by one constant. -/
def IsRegularIcosahedron (X : Finset V) : Prop :=
  ∃ v : Fin 12 → V, X = univ.image v ∧ Similar v vtx

def ax : Fin 12 → Fin 6 := ![0, 1, 1, 0, 4, 5, 5, 4, 2, 3, 3, 2]
def sg : Fin 12 → ℤ := ![1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1]
def G : Fin 6 → Fin 6 → ℤ × ℤ :=
  ![![(2,1),(0,1),(0,1),(0,1),(0,1),(0,-1)], ![(0,1),(2,1),(0,1),(0,1),(0,-1),(0,1)],
    ![(0,1),(0,1),(2,1),(0,-1),(0,1),(0,1)], ![(0,1),(0,1),(0,-1),(2,1),(0,-1),(0,-1)],
    ![(0,1),(0,-1),(0,1),(0,-1),(2,1),(0,-1)], ![(0,-1),(0,1),(0,1),(0,-1),(0,-1),(2,1)]]

lemma zdot_G : ∀ i j, zdot i j = (sg i * sg j * (G (ax i) (ax j)).1,
    sg i * sg j * (G (ax i) (ax j)).2) := by decide +kernel
lemma ax_surj : ∀ a, ∃ i, ax i = a ∧ sg i = 1 := by decide
lemma ax_surj' : ∀ a, ∃ i, ax i = a ∧ sg i = -1 := by decide

lemma frame_ico {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {x y z w w' w'' : V}
    (F : Frame r s x y z w w' w'') (h1 : x ≠ y) (h2 : x ≠ -y) (X : Finset V)
    (hX : ∀ u, u ∈ X ↔ (u = x ∨ u = y ∨ u = z ∨ u = w ∨ u = w' ∨ u = w'') ∨
        (-u = x ∨ -u = y ∨ -u = z ∨ -u = w ∨ -u = w' ∨ -u = w'')) : IsRegularIcosahedron X := by
  have hrs := frame_s hr hs F h1 h2
  have hg := Real.goldenRatio_sq
  have hp := phi_pos
  have sy : ∀ {a b : V} {c : ℝ}, inner ℝ a b = c → inner ℝ b a = c := fun h => by
    rw [real_inner_comm]; exact h
  have xx := F.xx; have yy := F.yy; have zz := F.zz
  have ww := F.ww
  have w'w' : inner ℝ w' w' = r := F.n1
  have w''w'' : inner ℝ w'' w'' = r := F.n2
  rw [hrs] at xx yy zz ww w'w' w''w''
  have e1 := fourth hg xx yy zz ww F.xy F.xz F.yz F.xw F.yw F.zw
  have e2 := fourth hg xx zz yy w'w' F.xz F.xy (sy F.yz) F.xw' F.zw' F.yw'
  have e3 := fourth hg yy zz xx w''w'' F.yz (sy F.xy) (sy F.xz) F.yw'' F.zw'' F.xw''
  have c1 : inner ℝ w w' = -s := by
    rw [e1, e2]; exact cross_term hg xx yy zz F.xy F.xz F.yz
  have c2 : inner ℝ w w'' = -s := by
    rw [e1, e3, add_comm x y]; exact cross_term hg yy xx zz (sy F.xy) F.yz F.xz
  have c3 : inner ℝ w' w'' = -s := by
    rw [e2, e3, add_comm x z, add_comm y z]
    exact cross_term hg zz xx yy (sy F.xz) (sy F.yz) F.xy
  set f : Fin 6 → V := ![x, y, z, w, w', w''] with hf
  have hG : ∀ a b, inner ℝ (f a) (f b) = s / Real.goldenRatio * ev (G a b) := by
    have k1 : s / Real.goldenRatio * ev (2,1) = (2 * Real.goldenRatio - 1) * s := by
      simp only [ev]; rw [div_mul_eq_mul_div, div_eq_iff hp.ne']; push_cast
      linear_combination (-2 * s) * hg
    have k2 : s / Real.goldenRatio * ev (0,1) = s := by
      simp only [ev]; field_simp; push_cast; ring
    have k3 : s / Real.goldenRatio * ev (0,-1) = -s := by
      simp only [ev]; field_simp; push_cast; ring
    intro a b
    fin_cases a <;> fin_cases b <;> simp only [f, G] <;>
      first
        | (refine Eq.trans ?_ k1.symm; first | exact xx | exact yy | exact zz | exact ww | exact w'w' | exact w''w'')
        | (refine Eq.trans ?_ k2.symm; first
            | exact F.xy | exact F.xz | exact F.yz | exact F.xw | exact F.yw | exact F.xw'
            | exact F.zw' | exact F.yw'' | exact F.zw'' | exact sy F.xy | exact sy F.xz
            | exact sy F.yz | exact sy F.xw | exact sy F.yw | exact sy F.xw' | exact sy F.zw'
            | exact sy F.yw'' | exact sy F.zw'')
        | (refine Eq.trans ?_ k3.symm; first
            | exact F.zw | exact F.yw' | exact F.xw'' | exact c1 | exact c2 | exact c3
            | exact sy F.zw | exact sy F.yw' | exact sy F.xw'' | exact sy c1 | exact sy c2
            | exact sy c3)
  let v : Fin 12 → V := fun i => (sg i : ℝ) • f (ax i)
  have hv : ∀ i j, inner ℝ (v i) (v j) = s / Real.goldenRatio * inner ℝ (vtx i) (vtx j) := by
    intro i j
    rw [inner_vtx, zdot_G]
    simp only [v]
    rw [real_inner_smul_left, real_inner_smul_right, hG]
    simp only [ev]; push_cast; ring
  refine ⟨v, ?_, ?_⟩
  · ext u
    rw [hX, mem_image]
    constructor
    · have pos : ∀ a, u = f a → ∃ i ∈ univ, v i = u := fun a h => by
        obtain ⟨i, h1, h2⟩ := ax_surj a
        exact ⟨i, mem_univ _, by simp only [v, h1, h2, h]; simp⟩
      have neg : ∀ a, -u = f a → ∃ i ∈ univ, v i = u := fun a h => by
        obtain ⟨i, h1, h2⟩ := ax_surj' a
        exact ⟨i, mem_univ _, by simp only [v, h1, h2, ← h]; simp⟩
      rintro ((h | h | h | h | h | h) | (h | h | h | h | h | h))
      exacts [pos 0 h, pos 1 h, pos 2 h, pos 3 h, pos 4 h, pos 5 h,
        neg 0 h, neg 1 h, neg 2 h, neg 3 h, neg 4 h, neg 5 h]
    · rintro ⟨i, _, rfl⟩
      fin_cases i <;> simp [v, sg, ax, f]
  · rw [similar_iff_exists_dist_eq]
    have hc : 0 < s / Real.goldenRatio := div_pos hs hp
    have hq := Real.sqrt_pos.2 hc
    refine ⟨Real.toNNReal (Real.sqrt (s / Real.goldenRatio)), (Real.toNNReal_pos.2 hq).ne',
      fun i j => ?_⟩
    · have n : ∀ p q : V, ‖p - q‖^2 = inner ℝ p p - 2 * inner ℝ p q + inner ℝ q q := by
        intro p q
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_comm p q]; ring
      rw [Real.coe_toNNReal _ hq.le]
      rw [dist_eq_norm, dist_eq_norm]
      refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [mul_pow, Real.sq_sqrt hc.le, n, n, hv, hv, hv]; ring

/-! ## The equality case of the analytic step -/

lemma two_largest' {ι : Type*} (T : Finset ι) (n : ι → ℕ) (C ν : ℕ) (hn : ∀ i ∈ T, n i ≤ C)
    (hs : ∑ i ∈ T, n i = ν) (hν : C < ν) :
    ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ n j ≤ n i ∧ n i + n j ≤ ν ∧ 0 < n j ∧
      ∑ i ∈ T, (n i : ℝ) * Real.logb 2 (n i) ≤ n i * Real.logb 2 (n i) + n j * Real.logb 2 (n j)
        + ((ν - n i - n j : ℕ) : ℝ) * Real.logb 2 ((min (n j) (ν - n i - n j) : ℕ) : ℝ) := by
  have hT : T.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl; simp at hs; omega
  obtain ⟨i, hi, him⟩ := exists_max_image T n hT
  have hs1 : n i + ∑ x ∈ T.erase i, n x = ν := by rw [add_sum_erase _ _ hi, hs]
  have hni := hn i hi
  rw [← add_sum_erase _ _ hi]
  rcases (T.erase i).eq_empty_or_nonempty with h0 | h0
  · rw [h0, sum_empty] at hs1; omega
  · obtain ⟨j, hj, hjm⟩ := exists_max_image (T.erase i) n h0
    have hs2 : n j + ∑ x ∈ (T.erase i).erase j, n x = ∑ x ∈ T.erase i, n x := add_sum_erase _ _ hj
    rw [← add_sum_erase _ _ hj]
    have hR : ∑ x ∈ (T.erase i).erase j, n x = ν - n i - n j := by omega
    refine ⟨i, hi, j, mem_of_mem_erase hj, (ne_of_mem_erase hj).symm,
      him j (mem_of_mem_erase hj), by omega, ?_, ?_⟩
    · by_contra h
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

/-- strict version of the finite check; the pair `(30, 30)` is excepted when `e = true` -/
def chkS (ν C p q : ℕ) (e : Bool) : Bool :=
  (List.range (C+1)).all fun a => (List.range (a+1)).all fun b =>
    !(decide (a + b ≤ ν) && b != 0 && !(e && a == 30 && b == 30)) ||
      decide ((a^a * b^b * (min b (ν - a - b))^(ν - a - b))^p < (30^60 * 6^6)^q)

lemma chkS12 : chkS 66 30 1 1 true = true := by decide +kernel
lemma chkS11 : chkS 55 27 66 55 false = true := by decide +kernel

lemma strict {ι : Type*} (T : Finset ι) (n : ι → ℕ) (C ν p q : ℕ) (e : Bool)
    (hn : ∀ i ∈ T, n i ≤ C) (hs : ∑ i ∈ T, n i = ν) (hν : C < ν)
    (hc : chkS ν C p q e = true)
    (heq : (q : ℝ) * (66 * Eico) ≤ (p : ℝ) * ∑ i ∈ T, (n i : ℝ) * Real.logb 2 (n i)) :
    e = true ∧ ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ n i = 30 ∧ n j = 30 := by
  obtain ⟨i, hi, j, hj, hij, h2, h3, h4, h5⟩ := two_largest' T n C ν hn hs hν
  simp only [chkS, List.all_eq_true, List.mem_range] at hc
  have hi' := hn i hi
  have h6 := hc (n i) (by omega) (n j) (by omega)
  by_cases hex : e = true ∧ n i = 30 ∧ n j = 30
  · exact ⟨hex.1, i, hi, j, hj, hij, hex.2.1, hex.2.2⟩
  exfalso
  generalize n i = a at *
  generalize n j = b at *
  have hcond : (decide (a + b ≤ ν) && b != 0 && !(e && a == 30 && b == 30)) = true := by
    have hb : b ≠ 0 := by omega
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true',
      Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨h3, hb⟩, ?_⟩
    by_contra hcon
    push Not at hcon
    exact hex ⟨by simpa using hcon.1.1, hcon.1.2, hcon.2⟩
  rw [hcond] at h6
  simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at h6
  have hpos : ∀ m : ℕ, 0 < m^m := fun m => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · norm_num
    · exact pow_pos hm m
  have hmin : 0 < (min b (ν - a - b))^(ν - a - b) := by
    rcases Nat.eq_zero_or_pos (ν - a - b) with h | h
    · rw [h]; simp
    · exact pow_pos (lt_min h4 h) _
  have key : (a : ℝ) * Real.logb 2 a + b * Real.logb 2 b
        + ((ν - a - b : ℕ) : ℝ) * Real.logb 2 ((min b (ν - a - b) : ℕ) : ℝ)
      = Real.logb 2 ((a^a * b^b * (min b (ν - a - b))^(ν - a - b) : ℕ) : ℝ) := by
    rw [lg_self, lg_self, ← Real.logb_pow, ← Nat.cast_pow, Nat.cast_mul, Nat.cast_mul,
      Real.logb_mul, Real.logb_mul]
    · exact_mod_cast (hpos a).ne'
    · exact_mod_cast (hpos b).ne'
    · exact_mod_cast (Nat.mul_pos (hpos a) (hpos b)).ne'
    · exact_mod_cast hmin.ne'
  have hlt : Real.logb 2 (((a^a * b^b * (min b (ν - a - b))^(ν - a - b))^p : ℕ) : ℝ)
      < Real.logb 2 (((30^60 * 6^6)^q : ℕ) : ℝ) :=
    Real.logb_lt_logb (by norm_num)
      (by exact_mod_cast pow_pos (Nat.mul_pos (Nat.mul_pos (hpos a) (hpos b)) hmin) p)
      (by exact_mod_cast h6)
  rw [Nat.cast_pow, Real.logb_pow, Nat.cast_pow, Real.logb_pow, ← Eico_eq, ← key] at hlt
  have := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg p : (0:ℝ) ≤ p)
  linarith

lemma lg25' : Real.logb 2 (25:ℕ) < Eico := by
  have : (66 : ℝ) * Real.logb 2 (25:ℕ) < 66 * Eico := by
    rw [Eico_eq]
    calc (66 : ℝ) * Real.logb 2 (25:ℕ) = Real.logb 2 ((25^66 : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Real.logb_pow]; norm_num
      _ < _ := Real.logb_lt_logb (by norm_num) (by norm_num) (by exact_mod_cast (by norm_num :
          (25^66 : ℕ) < 30^60 * 6^6))
  linarith

/-- equality forces twelve points and two angles of multiplicity 30 -/
lemma equality_mult (X : Finset V) (ρ : ℝ) (hρ : 0 < ρ) (hX : ∀ x ∈ X, ‖x‖ = ρ)
    (hk : #X ≤ 12) (hE : E X = Eico) : #X = 12 ∧ ∃ θ₁ ∈ angles X, ∃ θ₂ ∈ angles X, θ₁ ≠ θ₂ ∧
      mult X θ₁ = 30 ∧ mult X θ₂ = 30 := by
  have hcap : ∀ θ ∈ angles X, 2 * mult X θ ≤ cap #X := fun θ hθ => mult_cap X hρ hX hk hθ
  have hsum := sum_mult X
  have h25 := lg25'
  have h0 : (0:ℝ) < Eico :=
    lt_of_le_of_lt (Real.logb_nonneg (by norm_num) (by norm_num)) h25
  rcases le_or_gt #X 10 with h | h
  · exfalso
    have hb : ∑ θ ∈ angles X, (mult X θ : ℝ) * Real.logb 2 (mult X θ)
        ≤ ((#X).choose 2 : ℝ) * Real.logb 2 (25:ℕ) := by
      rw [← hsum, Nat.cast_sum, sum_mul]
      refine sum_le_sum fun θ hθ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have := hcap θ hθ
      rw [cap, if_pos h] at this
      exact lg_mono (by omega)
    rw [E] at hE
    rcases (Nat.cast_nonneg ((#X).choose 2) : (0:ℝ) ≤ _).eq_or_lt with hz | hz
    · rw [← hz, div_zero] at hE; exact h0.ne hE
    · rw [div_eq_iff hz.ne'] at hE
      rw [hE, mul_comm] at hb
      exact absurd (le_of_mul_le_mul_left hb hz) (not_le.2 h25)
  · rcases (by omega : #X = 11 ∨ #X = 12) with h' | h'
    · exfalso
      rw [E, h', show (Nat.choose 11 2 : ℕ) = 55 from rfl, div_eq_iff (by norm_num)] at hE
      have := (strict (angles X) (mult X) 27 55 66 55 false
        (fun θ hθ => by
          have := hcap θ hθ
          rw [cap, h'] at this; norm_num at this; omega)
        (by rw [hsum, h']; rfl) (by norm_num) chkS11 (by rw [hE]; push_cast; linarith)).1
      exact absurd this (by decide)
    · rw [E, h', show (Nat.choose 12 2 : ℕ) = 66 from rfl, div_eq_iff (by norm_num)] at hE
      exact ⟨h', (strict (angles X) (mult X) 30 66 1 1 true
        (fun θ hθ => by
          have := hcap θ hθ
          rw [cap, h'] at this; norm_num at this; omega)
        (by rw [hsum, h']; rfl) (by norm_num) chkS12 (by rw [hE]; push_cast; linarith)).2⟩

/-- **Uniqueness.** Equality holds only for the regular icosahedron. -/
theorem eq_of_max (X : Finset V) (ρ : ℝ) (hρ : 0 < ρ) (hX : ∀ x ∈ X, ‖x‖ = ρ)
    (hk : #X ≤ 12) (hE : E X = E icosahedron) : IsRegularIcosahedron X := by
  rw [icosahedron_attains.2.2] at hE
  obtain ⟨h12, θ₁, ht1, θ₂, ht2, hne, m1, m2⟩ := equality_mult X ρ hρ hX hk hE
  have hin : ∀ x ∈ X, ∀ y ∈ X, inner ℝ x y = ρ^2 * Real.cos (InnerProductGeometry.angle x y) := by
    intro x hx y hy
    have := InnerProductGeometry.cos_angle_mul_norm_mul_norm x y
    rw [hX x hx, hX y hy] at this
    rw [← this]; ring
  have hXr : ∀ x ∈ X, inner ℝ x x = ρ^2 := fun x hx => by
    rw [real_inner_self_eq_norm_sq, hX x hx]
  have hρ2 : 0 < ρ^2 := by positivity
  have rng : ∀ θ ∈ angles X, θ ∈ Set.Icc 0 Real.pi := by
    intro θ hθ
    obtain ⟨p, _, rfl⟩ := mem_image.1 hθ
    exact ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  have ceq : ∀ θ ∈ angles X, ∀ θ' ∈ angles X, ρ^2 * Real.cos θ = ρ^2 * Real.cos θ' → θ = θ' :=
    fun θ h θ' h' e => Real.injOn_cos (rng θ h) (rng θ' h') (mul_left_cancel₀ hρ2.ne' e)
  have hab : ρ^2 * Real.cos θ₁ ≠ ρ^2 * Real.cos θ₂ := fun e => hne (ceq _ ht1 _ ht2 e)
  -- the third class has twelve ordered pairs
  have hR : ∑ x ∈ X, #(R X (ρ^2 * Real.cos θ₁) (ρ^2 * Real.cos θ₂) x) = 12 := by
    have e1 : ∑ x ∈ X, #(R X (ρ^2 * Real.cos θ₁) (ρ^2 * Real.cos θ₂) x)
        = #{p ∈ X.offDiag | InnerProductGeometry.angle p.1 p.2 ≠ θ₁ ∧
            InnerProductGeometry.angle p.1 p.2 ≠ θ₂} := by
      have : {p ∈ X.offDiag | InnerProductGeometry.angle p.1 p.2 ≠ θ₁ ∧
            InnerProductGeometry.angle p.1 p.2 ≠ θ₂} = (X ×ˢ X).filter fun p => p.2 ≠ p.1 ∧
          inner ℝ p.1 p.2 ≠ ρ^2 * Real.cos θ₁ ∧ inner ℝ p.1 p.2 ≠ ρ^2 * Real.cos θ₂ := by
        ext ⟨x, y⟩
        simp only [mem_filter, mem_offDiag, mem_product]
        by_cases h : x ∈ X ∧ y ∈ X ∧ x ≠ y
        · have hm : InnerProductGeometry.angle x y ∈ angles X :=
            mem_image.2 ⟨(x, y), mem_offDiag.2 h, rfl⟩
          have k : ∀ θ ∈ angles X, InnerProductGeometry.angle x y = θ ↔
              inner ℝ x y = ρ^2 * Real.cos θ := fun θ hθ => by
            rw [hin x h.1 y h.2.1]
            exact ⟨fun e => by rw [e], ceq _ hm _ hθ⟩
          have k1 := k θ₁ ht1
          have k2 := k θ₂ ht2
          have := h.2.2.symm
          tauto
        · have : y ≠ x ↔ x ≠ y := ne_comm
          tauto
      rw [this, card_filter, sum_product]
      exact sum_congr rfl fun x _ => by rw [R, card_filter]
    have e2 := mult_two X θ₁
    have e3 := mult_two X θ₂
    have e4 : #X.offDiag = 132 := by rw [offDiag_card, h12]
    have e5 : #X.offDiag = #{p ∈ X.offDiag | InnerProductGeometry.angle p.1 p.2 = θ₁}
        + #{p ∈ X.offDiag | InnerProductGeometry.angle p.1 p.2 = θ₂}
        + #{p ∈ X.offDiag | InnerProductGeometry.angle p.1 p.2 ≠ θ₁ ∧
            InnerProductGeometry.angle p.1 p.2 ≠ θ₂} := by
      rw [card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib,
        card_eq_sum_ones]
      refine sum_congr rfl fun p _ => ?_
      by_cases a : InnerProductGeometry.angle p.1 p.2 = θ₁
      · have : InnerProductGeometry.angle p.1 p.2 ≠ θ₂ := fun e => hne (a.symm.trans e)
        simp [a, hne]
      · by_cases b : InnerProductGeometry.angle p.1 p.2 = θ₂
        · simp [b, hne.symm]
        · simp [a, b]
    rw [e1]; omega
  obtain ⟨s, hs, hn, hv, hP⟩ := sign_form X hρ2 hXr h12 hab hR
  obtain ⟨x, y, z, w, w', w'', F, hall⟩ := exists_frame X hρ2 hXr h12 hs hn hv hP
  have hxm : x ∈ X := (hall x).2 (by tauto)
  have hym : y ∈ X := (hall y).2 (by tauto)
  have h1 : x ≠ y := by
    rintro rfl
    have := F.xw''.symm.trans F.yw''; linarith
  have h2 : x ≠ -y := by
    rintro e
    have := F.xz; rw [e, inner_neg_left, F.yz] at this; linarith
  exact frame_ico hρ2 hs F h1 h2 X hall
end
end Ico
#print axioms Ico.eq_of_max
