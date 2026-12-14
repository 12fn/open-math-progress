import Unstable
namespace HeightSwitch.Tail
open Descent Set Filter Topology MeasureTheory
noncomputable section

lemma smooth_G (k : ℕ) : ContDiffOn ℝ 1 (G k) (Ioi 0) := by
  rw [show (1:WithTop ℕ∞) = 0+1 by simp,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun x hx => (G_deriv k hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
  rw [contDiffOn_zero]
  have h : ContinuousOn (fun x => -G (k+1) x) (Ioi 0) :=
    fun x hx => (G_deriv (k+1) hx).continuousAt.neg.continuousWithinAt
  exact h.congr (fun _ hx => (G_deriv k hx).deriv)

def I := Icc (1/3:ℝ) (1/2)
def f (a : ℝ) := -a * shiftQ a⁻¹

lemma smooth_f : ContDiffOn ℝ 1 f I := by
  have hg (k : ℕ) : ContDiffOn ℝ 1 (G k) (Icc 2 3) :=
    (smooth_G k).mono (fun _ hx => lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hx.1)
  have hc : ContDiffOn ℝ 1 curvature (Icc 2 3) := by unfold curvature; fun_prop
  have hb : ContDiffOn ℝ 1 bias (Icc 2 3) := by unfold bias; fun_prop
  have hq : ContDiffOn ℝ 1 shiftQ (Icc 2 3) :=
    (show ContDiffOn ℝ 1 (fun u : ℝ => 5*u/2) (Icc 2 3) by fun_prop).add
      (hb.div hc (fun x hx => (curvature_neg hx.1 hx.2).ne))
  have hp (a : ℝ) (ha : a ∈ I) : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
  have hi : ContDiffOn ℝ 1 (fun a : ℝ => a⁻¹) I :=
    contDiffOn_id.inv fun a ha => (hp a ha).ne'
  have he : MapsTo (fun a : ℝ => a⁻¹) I (Icc 2 3) := by
    intro a ha
    exact ⟨(le_inv_comm₀ (by norm_num) (hp a ha)).mpr (by simpa using ha.2),
      (inv_le_comm₀ (hp a ha) (by norm_num)).mpr (by simpa using ha.1)⟩
  exact contDiffOn_id.neg.mul (hq.comp hi he)
def cell (X c : ℝ) (z : ℕ) :=
  {a ∈ I | 0 < X*a+f a-z ∧ X*a+f a-z < c/X}

lemma cell_width {X c : ℝ} {z : ℕ} (hX : 0 < X)
    (hb : ∀ x ∈ I, ∀ y ∈ I, |f x-f y| ≤ X/2*|x-y|)
    {x y : ℝ} (hx : x ∈ cell X c z) (hy : y ∈ cell X c z) : x-y ≤ 2*c/X^2 := by
  rw [le_div_iff₀ (by positivity)]
  rcases le_total x y with h|h
  · have hp := (lt_trans hx.2.1 hx.2.2)
    rw [lt_div_iff₀ hX] at hp
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sq_nonneg _)).trans (by linarith)
  have hf := (abs_le.mp (hb x hx.1 y hy.1)).1
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at hf
  have hu : X/2*(x-y) ≤ c/X := by linarith only [hf,hx.2.2,hy.2.1]
  linarith only [(le_div_iff₀ hX).mp hu]

lemma cell_volume {X c : ℝ} (z : ℕ) (hX : 0 < X)
    (hb : ∀ x ∈ I, ∀ y ∈ I, |f x-f y| ≤ X/2*|x-y|) :
    volume (cell X c z) ≤ ENNReal.ofReal (4*c/X^2) := by
  rcases Set.eq_empty_or_nonempty (cell X c z) with he|⟨y,hy⟩
  · simp [he]
  have hsub : cell X c z ⊆ Icc (y-2*c/X^2) (y+2*c/X^2) := by
    intro x hx
    exact ⟨by linarith only [cell_width hX hb hy hx],by linarith only [cell_width hX hb hx hy]⟩
  refine (measure_mono hsub).trans ?_
  rw [Real.volume_Icc,show y+2*c/X^2-(y-2*c/X^2) = 4*c/X^2 by ring]

def block (c : ℝ) (L : ℕ) := ⋃ z ∈ Finset.range (L^2), cell ((L:ℝ)^2) c z

lemma block_volume {c : ℝ} (L : ℕ) (hL : 0 < L)
    (hb : ∀ x ∈ I, ∀ y ∈ I, |f x-f y| ≤ (L:ℝ)^2/2*|x-y|) :
    volume (block c L) ≤ ENNReal.ofReal (4*c/(L:ℝ)^2) := by
  unfold block
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (fun z _ =>
    cell_volume (c := c) z (by positivity : 0 < (L:ℝ)^2) hb)).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),Nat.cast_pow]
  exact le_of_eq (by congr 1; field_simp)

lemma square_tends : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop :=
  tendsto_atTop_mono (fun n => by
    exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) n)) tendsto_natCast_atTop_atTop

lemma few_blocks (c : ℝ) (hc : 0 ≤ c) :
    ∀ᵐ a : ℝ, ∀ᶠ L : ℕ in atTop, a ∉ block c L := by
  obtain ⟨B,hB⟩ := smooth_f.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((square_tends.eventually (eventually_ge_atTop (2*(B:ℝ)))).and (eventually_ge_atTop 1))
  let A (L : ℕ) := if N ≤ L then block c L else ∅
  have hb (L : ℕ) : volume (A L) ≤ ENNReal.ofReal (4*c*(1/(L:ℝ)^2)) := by
    unfold A
    split
    next hl =>
      rw [← mul_div_assoc,mul_one]
      apply block_volume L (hN L hl).2
      intro x hx y hy
      have hh := hB.dist_le_mul x hx y hy
      rw [Real.dist_eq,Real.dist_eq] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (by linarith only [(hN L hl).1]) (abs_nonneg _))
    next => simp
  have hs := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (4*c)
  have hsum := ENNReal.tsum_le_tsum hb
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs] at hsum
  have ha := ae_eventually_notMem (hsum.trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [ha] with a h
  filter_upwards [h,eventually_ge_atTop N] with L he hl
  simpa only [A,if_pos hl] using he

lemma witness {a c : ℝ} (ha : a ∈ I) {L : ℕ} (hL : 0 < L)
    (hb : 3*(|f a|+2) ≤ (L:ℝ)^2) (hc : (L:ℝ)^2*level a⁻¹ L < c) :
    a ∈ block c L := by
  let y := arg a⁻¹ L
  let z : ℤ := ⌈y⌉-1
  have he : level a⁻¹ L = y - z := by
    change y+1-⌈y⌉ = _
    unfold z; push_cast; ring
  have hy : y = (L:ℝ)^2*a + f a := by unfold y arg f; rw [div_inv_eq_mul]; ring
  have hr : 0 < y-z ∧ y-z ≤ 1 := by rw [← he]; exact frac_range _
  have hz : 0 ≤ z := by
    have ht : (0:ℝ) ≤ z := by
      linarith only [hr.2,hy,hb,neg_le_abs (f a),mul_le_mul_of_nonneg_left ha.1 (sq_nonneg (L:ℝ))]
    exact_mod_cast ht
  have hz' : z < (L:ℤ)^2 := by
    have ht : (z:ℝ) < (L:ℝ)^2 := by
      linarith only [sq_nonneg (L:ℝ),hr.1,hy,hb,le_abs_self (f a),mul_le_mul_of_nonneg_left ha.2 (sq_nonneg (L:ℝ))]
    exact_mod_cast ht
  rw [← Int.natCast_pow] at hz'
  refine mem_iUnion₂.mpr ⟨z.toNat,Finset.mem_range.mpr (by omega),ha,?_⟩
  rw [show (z.toNat:ℝ) = z by exact_mod_cast Int.toNat_of_nonneg hz,← hy]
  rw [he] at hc
  exact ⟨hr.1,(lt_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])⟩

theorem almost_all : ∀ᵐ a : ℝ, a ∈ I →
    Tendsto (fun L : ℕ => (L:ℝ)^2*level a⁻¹ L) atTop atTop := by
  have h : ∀ᵐ a : ℝ, ∀ c : ℕ, ∀ᶠ L : ℕ in atTop, a ∉ block c L :=
    ae_all_iff.mpr (fun c => few_blocks c (by positivity))
  filter_upwards [h] with a ha
  intro hi
  apply tendsto_atTop.2
  intro b
  obtain ⟨c,hc⟩ := exists_nat_gt b
  filter_upwards [ha c,eventually_ge_atTop 1,
    square_tends.eventually (eventually_ge_atTop (3*(|f a|+2)))] with L hL hl hb
  exact hc.le.trans (le_of_not_gt fun hf => hL (witness hi hl hb hf))

end
end HeightSwitch.Tail
