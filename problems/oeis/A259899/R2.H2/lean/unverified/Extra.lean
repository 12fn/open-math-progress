import salvage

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


namespace HeightSwitch.Last
open OMA.S_oeis_a259899 Descent Records Endpoints Threshold Rapid Rapid.Fast Rapid.Data
noncomputable section
attribute [local instance] High.config High.quality

def den := cut 19295
def top := (state 19294).num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma certificate :
    den.Coprime top ∧ 18*(10^200)^50 < den ∧ den < 19*(10^200)^50 ∧
    -(S:ℤ) ≤ 20*((10:ℤ)^200)^50*((top:ℤ)*sl-den*S) ∧
    20*((10:ℤ)^200)^50*((top:ℤ)*su-den*S) ≤ S ∧
    -(S:ℤ) ≤ (den:ℤ)*((top:ℤ)*sl-den*S) ∧
    (den:ℤ)*((top:ℤ)*su-den*S) ≤ S := by decide +kernel

variable {K : ℝ} {m j : ℕ}

lemma den_error (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    (den:ℝ)*|(top:ℝ)*K^2-den| ≤ 1 := by
  have hs := (Rapid.fine_bounds High.valid hk hm).1
  change (sl:ℝ) ≤ K^2*S ∧ K^2*(S:ℝ) ≤ su at hs
  obtain ⟨_,_,_,_,_,hl,hr⟩ := certificate
  have hl' : -(S:ℝ) ≤ (den:ℝ)*((top:ℝ)*sl-den*S) := by exact_mod_cast hl
  have hr' : (den:ℝ)*((top:ℝ)*su-den*S) ≤ S := by exact_mod_cast hr
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) den),← abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) den),abs_le]
  have hq : 0 ≤ (den:ℝ)*top := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  constructor
  · apply le_of_mul_le_mul_right _ S_pos
    linarith only [hl',mul_le_mul_of_nonneg_left hs.1 hq]
  · apply le_of_mul_le_mul_right _ S_pos
    linarith only [hr',mul_le_mul_of_nonneg_left hs.2 hq]
lemma lower {s : ℝ} {b a m Y : ℕ} (hs : 2 ≤ s) (hc : b.Coprime a)
    (ha : (b:ℝ)*|(a:ℝ)*s-b| ≤ 1) (hm : 0 < m)
    (hY : b ≤ Y) (he : (3*(Y:ℝ)+1)*err (1/s) m ≤ 1) :
    b ≤ m := by
  by_contra! hl
  have h : (0:ℝ) < s := by linarith
  let p := num (1/s) m
  have h1 : (b:ℝ)*|m*(1/s)-(p:ℝ)| ≤ 1/3 := by
    have h' : 3*(b:ℝ) ≤ 3*(Y:ℝ)+1 := by
      linarith only [show (b:ℝ) ≤ Y by exact_mod_cast hY]
    change (b:ℝ)*err (1/s) m ≤ 1/3
    have hn : 0 ≤ err (1/s) m := abs_nonneg _
    linarith only [he,mul_le_mul_of_nonneg_right h' hn]
  have h2 : (m:ℝ)*|b*(1/s)-(a:ℝ)| ≤ 1/2 := by
    rw [show b*(1/s)-(a:ℝ) = -(a*s-(b:ℝ))/s by field_simp; ring,
      abs_div,abs_neg,abs_of_pos h,← mul_div_assoc,div_le_iff₀ h]
    have ht : (m:ℝ) ≤ b := by exact_mod_cast hl.le
    linarith only [hs,ha,mul_le_mul_of_nonneg_right ht (abs_nonneg (a*s-(b:ℝ)))]
  have hb : |(m:ℝ)*a-b*(p:ℝ)| < 1 := by
    rw [show (m:ℝ)*a-b*(p:ℝ) =
        b*(m*(1/s)-(p:ℝ))-m*(b*(1/s)-(a:ℝ)) by ring]
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) b),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
    linarith only [h1,h2]
  have hz : |(m:ℤ)*a-b*p| < 1 := by exact_mod_cast hb
  have hf : (m:ℤ)*a=b*p := by rw [abs_lt] at hz; omega
  have hd := hc.dvd_of_dvd_mul_right
    (show b ∣ m*a by rw [← Int.natCast_dvd_natCast,Nat.cast_mul]; exact ⟨p,hf⟩)
  exact hl.not_ge (Nat.le_of_dvd hm hd)

def Keep (s : ℝ) (m h : ℕ) : Prop :=
  Required s m h ∧ den ≤ (h+2)^2 ∧ Minimum s (h+2) ∧ grid s h < cutoff 2

def EndCheck (s : ℝ) (m h : ℕ) : Prop :=
  Keep s m h ∧ ((∀ i, Keep s m i → h ≤ i) ∨ (∀ i, Keep s m i → i ≤ h))

lemma monotone_class (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hmp : 0 < m) (hd : 0 ≤ deviationAt (1/K^2) m) {i j : ℕ}
    (hi : Keep (K^2) m i) (hj : Keep (K^2) m j) (hij : i < j) : False := by
  have hi' := hi.1.1
  have hf := hj.2.2.1 (i+2) (by omega)
  rw [same_rem hk hm i (by omega),same_rem hk hm j (by omega)] at hf
  have hpos : (0:ℝ) < m := by exact_mod_cast hmp
  exact (mul_lt_mul_of_pos_left hf hpos).not_ge (by
    rw [class_eq hk hm hi.1,class_eq hk hm hj.1]
    exact add_le_add (mul_le_mul_of_nonneg_right (Xmono hij).le hd) le_rfl)

lemma restricted (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hr : Record (1/K^2) m) (hl : 10^198 < m)
    (ht : ∀ i, EndCheck (K^2) m i → lateTest (K^2) i)
    (hh : Keep (K^2) m j) : lateTest (K^2) j := by
  classical
  have hf : {i | Keep (K^2) m i}.Finite :=
    (finite_step hk hm m hr).subset fun _ h => h.1
  let T := hf.toFinset
  have mem (i) : i ∈ T ↔ Keep (K^2) m i := Set.Finite.mem_toFinset _
  have H : j ∈ T := (mem _).mpr hh
  have ht' : T.Nonempty := ⟨_,H⟩
  let i := T.min' ht'
  let k := T.max' ht'
  have hi : Keep (K^2) m i := (mem _).mp (T.min'_mem ht')
  have hk' : Keep (K^2) m k := (mem _).mp (T.max'_mem ht')
  have ti := ht i ⟨hi,.inl (fun j hj => T.min'_le _ ((mem j).mpr hj))⟩
  have tk := ht k ⟨hk',.inr (fun j hj => T.le_max' _ ((mem j).mpr hj))⟩
  rcases (T.min'_le _ H).eq_or_lt with he|he
  · exact he ▸ ti
  rcases (T.le_max' _ H).eq_or_lt with he'|he'
  · exact he'.symm ▸ tk
  exact interior hk hm hr hl hi.1 hh.1 hk'.1 he he' ti tk

theorem criterion (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    OMA.R_oeis_a259899_R2.H2 ↔
      ∀ m : ℕ, den ≤ m → Record (1/K^2) m →
        ∀ j, EndCheck (K^2) m j → lateTest (K^2) j := by
  constructor
  · intro h m _ _ j hj
    have := hj.1.1.1
    exact (law_iff_late hk hm).mp (law_iff_h2.mpr h) j (by omega)
  intro ht
  apply (h2_iff_minima hk hm).mpr
  intro j hj hmin
  by_cases hl : (j+2)^2 < den
  · apply (late_bounds hk hm (by omega : 100 < j)).2
    exact Rapid.Fast.grid_prefix High.valid 19295 pass19295 hk hm j (by omega) hl
  rcases lt_or_ge (grid (K^2) j) (cutoff 2) with hg|hg
  · have hb : grid (K^2) j < 0.11 := hg.trans (by linarith only [edge_bounds.2.2.2])
    obtain ⟨m,hm',hr,hc⟩ := candidate_exists hk hm hj hb
    have hden := lower (scale_bounds hk hm).1 certificate.1 (den_error hk hm) hr.1
      (le_of_not_gt hl) hc.2.1
    exact restricted hk hm hr hm' (ht _ hden hr) ⟨⟨hj,hc,hb⟩,le_of_not_gt hl,hmin,hg⟩
  · exact (sharp_late hk hm hj tight_cert).2 hg

theorem final_test (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    OMA.R_oeis_a259899_R2.H2 ↔
      ∀ t : ℕ, let m := ((1/K^2:ℝ).convergent t).den
        den ≤ m → Record (1/K^2) m → ∀ j : ℕ, EndCheck (K^2) m j →
          cutoff (-2) < grid (K^2) j ∧
          dyckHeightCount (previous (K^2) j) (j+1) ≤ dyckHeightCount (previous (K^2) j) j := by
  rw [criterion hk hm]
  constructor
  · intro h t m hl hr j hj
    have ht := h _ hl hr j hj
    have h₁ := hj.1.1.1
    exact ⟨(sharp_late hk hm h₁ tight_cert).1 ht,(late_iff hk hm (by omega : 100 < j)).mp ht⟩
  · intro h m hl hr j hj
    have h₁ := hj.1.1.1
    have hu : 1 < den := lt_trans (by decide +kernel : 1 < 18*(10^200)^50) certificate.2.1
    obtain ⟨t,he⟩ := record_convergent (hu.trans_le hl) hr
    have hh := h t
    dsimp only at hh
    rw [he] at hh
    exact (late_iff hk hm (by omega : 100 < j)).mpr (hh hl hr j hj).2

end
end HeightSwitch.Last

namespace HeightSwitch.Root
open OMA.S_oeis_a259899 Threshold Endpoints Descent Real
noncomputable section

def U (s : ℝ) (n : ℕ) (d : ℝ) :=
  let y := s*n+shiftQ s
  (y+√(y^2+4*s*d))/2

lemma compare {s d Z : ℝ} (hs : 0 < s) (hd : 0 < d) (n : ℕ) (hz : 0 < Z) :
    Z ≤ U s n d ↔ Z*(Z-s*n-shiftQ s) ≤ s*d := by
  let y := s*n+shiftQ s
  have hp : 0 < y^2+4*s*d := by positivity
  have hh := sq_sqrt hp.le
  have ht : 0 < √(y^2+4*s*d) := sqrt_pos.mpr hp
  have hq : y < √(y^2+4*s*d) := by nlinarith [mul_pos hs hd]
  have he : 0 < 2*Z-y+√(y^2+4*s*d) := by linarith
  change Z ≤ (y+√(y^2+4*s*d))/2 ↔ _
  have hf : (2*Z-y-√(y^2+4*s*d))*(2*Z-y+√(y^2+4*s*d)) =
      4*(Z*(Z-s*n-shiftQ s)-s*d) := by
    unfold y at *
    linear_combination -hh
  rw [show Z ≤ (y+√(y^2+4*s*d))/2 ↔ 2*Z-y-√(y^2+4*s*d) ≤ 0 by
    constructor <;> intro <;> linarith,← mul_le_mul_iff_left₀ he,zero_mul,hf]
  constructor <;> intro <;> linarith

lemma tiny_table : ∀ L : Fin 103, 3 ≤ L.val →
    267996987*3+20*L.val^2*(267996987*Descent.approx L) <
      20*L.val^2*(100000000*L.val^2+176650970) := by decide +kernel

variable {K : ℝ} {n h : ℕ}

lemma tiny_safe (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {L : ℕ} (hl : 3 ≤ L) (hu : L < 103) (hn : (n:ℝ) < arg (K^2) L) :
    K^2*(3/20) < (L:ℝ)^2*((L:ℝ)^2-K^2*n-shiftQ (K^2)) := by
  let w := Descent.approx L
  have ha : 267996987*3+20*(L:ℝ)^2*(267996987*w) <
      20*(L:ℝ)^2*(100000000*(L:ℝ)^2+176650970) := by
    exact_mod_cast tiny_table ⟨L,hu⟩ hl
  have hb : 100000000*(L:ℝ)^2+176653974 < 267996985*((w:ℝ)+1) :=
    by exact_mod_cast (small_table ⟨L,hu⟩).2
  obtain ⟨hs,hs'⟩ := precise_scale hk hm
  obtain ⟨hq,hq'⟩ := precise_shift hk hm
  unfold sLo at hs
  unfold sHi at hs'
  unfold qLo at hq
  unfold qHi at hq'
  have hi : arg (K^2) L < (w:ℝ)-1 := by
    rw [arg,div_lt_iff₀ (sq_pos_of_pos hk)]
    linarith only [hb,hs,hs',hq,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg w)]
  have he : (n:ℝ)+1 < (w:ℝ) := by linarith only [hn,hi]
  have he' : n+1 < w := by exact_mod_cast he
  have hw : (n:ℝ)+2 ≤ w := by exact_mod_cast (show n+2 ≤ w by omega)
  have hf : K^2*n+shiftQ (K^2) ≤ (267996987*(w:ℝ)-176650970)/100000000 := by
    linarith only [hw,mul_le_mul_of_nonneg_left hw (sq_nonneg K),hs,hq',
      mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg w)]
  linarith only [ha,hs',mul_le_mul_of_nonneg_left hf (sq_nonneg (L:ℝ))]

lemma previous_mul (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 2 ≤ h) :
    X h * (X h-K^2*previous (K^2) h-shiftQ (K^2)) = K^2 * grid (K^2) h := by
  change X h * residual (K^2) (previous (K^2) h) h = K^2 * (X h * remainder (K^2) h)
  rw [(grid_facts hk hm h hh).2.2.2.1]; ring

lemma lower_rad (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hn : 1 ≤ n) : U (K^2) n (cutoff (-2)) < X (modalHeight n) := by
  let s := K^2
  let h := modalHeight n
  have hs : 0 < s := sq_pos_of_pos hk
  have hq : 0 < shiftQ s := by have := shift_range hk hm; unfold s; linarith
  apply lt_of_not_ge
  rw [compare hs (by linarith only [edge_bounds.2.2.1]) n (Xpos _),not_le]
  have hn' : ¬ boundary s (shiftQ s) h ≤ n := by
    rw [floor_boundary hs _ _ (by positivity)]
    exact (all_rows hk hm n hn).1.not_gt
  have hc : cutoff (-2) < 0.15 := by linarith only [width_cutoff,edge_bounds.2.2.2]
  obtain ⟨ha,_,hmax⟩ := mode_spec n hn
  change 1 ≤ h at ha
  change s*cutoff (-2) < X h*(X h-s*n-shiftQ s)
  rcases le_or_gt h 100 with hh|hh
  · have he : (n:ℝ) < Descent.arg s (h+2) := by
      rw [boundary_le hs,not_le] at hn'
      rw [Descent.arg,lt_div_iff₀ hs]
      push_cast
      linarith
    have hf := tiny_safe hk hm (by omega : 3 ≤ h+2) (by omega) he
    rw [Nat.cast_add,Nat.cast_ofNat] at hf
    exact (mul_lt_mul_of_pos_left (by linarith : cutoff (-2) < 3/20) hs).trans hf
  have hp := (before_boundary hk hm hh).2
  have hnp : n ≤ previous s h := by unfold previous; omega
  have hgrid := previous_mul hk hm (by omega : 2 ≤ h)
  rcases hnp.eq_or_lt with h₁|h₁
  · have hl : lateTest (K^2) h := by
      apply (late_iff hk hm hh).mpr
      rw [← show n = previous (K^2) h from h₁]
      exact hmax _ (by omega) ((Nat.succ_le_of_lt (before_boundary hk hm hh).1).trans h₁.ge)
    have he : cutoff (-2) < grid s h := by
      rcases lt_or_ge (18*10^99) (h+2) with hg|hg
      · exact (sharp_late hk hm hg tight_cert).1 hl
      · exact lt_of_lt_of_le (by linarith only [hc] : cutoff (-2) < 0.18)
          (Lattice.grid_prefix hk hm h hh (hg.trans_lt Lattice.covered))
    rw [h₁]
    exact lt_of_lt_of_eq (mul_lt_mul_of_pos_left he hs) hgrid.symm
  · have hr : 0 ≤ grid (K^2) h := mul_nonneg (sq_nonneg _)
      (grid_facts hk hm h (by omega)).2.1.le
    have ht : s*cutoff (-2) < s*X h := mul_lt_mul_of_pos_left (by
      unfold X; nlinarith [Nat.cast_nonneg (α := ℝ) h]) hs
    have h₁' : (n:ℝ)+1 ≤ previous s h := by exact_mod_cast h₁
    change X h * (X h-s*previous s h-shiftQ s) = s*grid (K^2) h at hgrid
    linarith only [ht,hgrid,mul_nonneg hs.le hr,
      mul_le_mul_of_nonneg_left h₁' (mul_pos hs (Xpos h)).le]

lemma cutoff_pos : 0 < cutoff (-2) ∧ 0 < cutoff 2 := by
  constructor <;> linarith only [edge_bounds.2.2.1,width_cutoff]

lemma upper_rad (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hn : 1 ≤ n) :
    ((modalHeight n:ℝ)+1)^2 ≤ U (K^2) n (cutoff 2) := by
  have hs := sq_pos_of_pos hk
  have hq : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
  rw [compare hs cutoff_pos.2 n (by positivity)]
  by_cases he : (modalHeight n:ℤ) = guess (K^2) n
  · have ht := (Int.le_floor (a := Real.sqrt (K^2*n+shiftQ (K^2))-1)).mp he.le
    rw [Int.cast_natCast] at ht
    have hh : ((modalHeight n:ℝ)+1)^2 ≤ K^2*n+shiftQ (K^2) :=
      (le_sqrt (by positivity) (by positivity)).mp (by linarith only [ht])
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith only [hh]))
      (mul_pos hs cutoff_pos.2).le
  let h := modalHeight n-1
  obtain ⟨⟨hl,_⟩,hp⟩ := Isolation.miss_position hk hm hn he
  change 18*10^99 < h+2 at hl
  change n = previous (K^2) h at hp
  have hi : modalHeight n = h+1 := by unfold h at *; omega
  have hg : grid (K^2) h < cutoff 2 := by
    by_contra! hb
    have ht := (late_iff hk hm (by omega : 100 < h)).mp
      ((sharp_late hk hm hl tight_cert).2 hb)
    rw [← hp] at ht
    have hu := mode_strict n h hn (by omega) (by omega)
    rw [hi] at hu
    exact hu.not_ge ht
  have hsq : ((modalHeight n:ℝ)+1)^2 = X h := by rw [hi,Nat.cast_succ,X]; ring
  rw [hsq,hp,previous_mul hk hm (by omega)]
  exact (mul_lt_mul_of_pos_left hg hs).le

lemma U_ge {s d : ℝ} (hs : 0 < s) (hq : 0 < shiftQ s) (hd : 0 < d) (n : ℕ) :
    s*n+shiftQ s ≤ U s n d := by
  rw [compare hs hd n (by positivity)]
  have ht : s*n+shiftQ s-s*n-shiftQ s = 0 := by ring
  rw [ht,mul_zero]
  positivity

theorem sandwich (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) :
    ⌊√(U (K^2) n (cutoff (-2))) - 1⌋ ≤ (modalHeight n:ℤ) ∧
    (modalHeight n:ℤ) ≤ ⌊√(U (K^2) n (cutoff 2)) - 1⌋ := by
  have hq : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
  have hp : 0 < K^2*n+shiftQ (K^2) := by positivity
  constructor
  · have ht := (sqrt_lt (hp.le.trans (U_ge (sq_pos_of_pos hk) hq cutoff_pos.1 n))
      (show (0:ℝ) ≤ modalHeight n+2 by positivity)).mpr (lower_rad hk hm hn)
    rw [← Int.lt_add_one_iff,Int.floor_lt]
    push_cast
    linarith
  · have ht := (le_sqrt (by positivity : (0:ℝ) ≤ modalHeight n+1)
      (hp.le.trans (U_ge (sq_pos_of_pos hk) hq cutoff_pos.2 n))).mpr (upper_rad hk hm hn)
    rw [Int.le_floor,Int.cast_natCast]
    linarith

lemma U_eq {s d : ℝ} (hs : 0 < s) (hd : 0 < d) (n : ℕ) :
    (U s n d - (s*n+shiftQ s))*U s n d = s*d := by
  let y := s*n+shiftQ s
  change ((y+√(y^2+4*s*d))/2-y)*((y+√(y^2+4*s*d))/2) = s*d
  linear_combination sq_sqrt (by positivity : 0 ≤ y^2+4*s*d) / 4

lemma U_width (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {d : ℝ} (hd : 0 < d) (n : ℕ) :
    0 ≤ U (K^2) n d - (K^2*n+shiftQ (K^2)) ∧
    U (K^2) n d - (K^2*n+shiftQ (K^2)) ≤ d/((n:ℝ)+1) := by
  have hs := sq_pos_of_pos hk
  have hq : K^2 ≤ shiftQ (K^2) := by linarith [(scale_bounds hk hm).2,(shift_range hk hm).1]
  have ht := U_ge hs (hs.trans_le hq) hd n
  have he : K^2*(n+1:ℝ) ≤ U (K^2) n d := by linarith
  refine ⟨sub_nonneg.mpr ht,?_⟩
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hs
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr ht),U_eq hs hd n]

lemma radical_gap (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n : ℕ) :
    U (K^2) n (cutoff 2) - U (K^2) n (cutoff (-2)) ≤ (4/10^160)/((n:ℝ)+1) := by
  let a := U (K^2) n (cutoff (-2))
  let b := U (K^2) n (cutoff 2)
  let y := K^2*n + shiftQ (K^2)
  have hs := sq_pos_of_pos hk
  have hq : K^2 ≤ shiftQ (K^2) := by linarith [(scale_bounds hk hm).2,(shift_range hk hm).1]
  have ha : y ≤ a := U_ge hs (hs.trans_le hq) cutoff_pos.1 n
  have hb : y ≤ b := U_ge hs (hs.trans_le hq) cutoff_pos.2 n
  have he : K^2*(n+1:ℝ) ≤ b+a-y := by unfold y at *; linarith
  have h : (b-a)*(b+a-y) = K^2*(4/10^160) := by
    unfold a b y
    rw [← width_cutoff]
    linear_combination (U_eq hs cutoff_pos.2 n) - (U_eq hs cutoff_pos.1 n)
  have hab : 0 < b-a := pos_of_mul_pos_left (h.symm ▸ (by positivity : 0 < K^2*(4/10^160)))
    (le_trans (by positivity) he)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hs
  change K^2*((b-a)*(n+1:ℝ)) ≤ _
  linarith only [h,mul_le_mul_of_nonneg_left he hab.le]

theorem near_formula (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ cutoff 2 / ((max n (10^10000:ℕ):ℝ)+1) ∧
      (modalHeight n:ℤ) = ⌊√(K^2*n+shiftQ (K^2)+e) - 1⌋ := by
  by_cases he : (modalHeight n:ℤ) = guess (K^2) n
  · exact ⟨0,le_rfl,div_nonneg cutoff_pos.2.le (by positivity),by rw [add_zero]; exact he⟩
  have hbig : 10^10000 < n := by
    by_contra! hn'
    exact he (Rapid.Fast.certified_10000 hk hm n hn hn').2
  have hh : (modalHeight n:ℤ) = guess (K^2) (n+1) := by
    have ht := all_rows hk hm n hn
    have hg := guess_step hk hm n
    omega
  obtain ⟨hl,hu⟩ := U_width hk hm cutoff_pos.2 n
  rw [max_eq_left (Nat.cast_le (α := ℝ) |>.mpr hbig.le)]
  refine ⟨_,hl,hu,?_⟩
  rw [add_sub_cancel]
  refine le_antisymm (sandwich hk hm n hn).2 ?_
  rw [hh]
  apply Int.floor_mono
  apply sub_le_sub _ le_rfl
  apply Real.sqrt_le_sqrt
  have hd : cutoff 2/((n:ℝ)+1) ≤ 0.18 :=
    (div_le_self cutoff_pos.2.le (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans edge_bounds.1.le
  rw [Nat.cast_succ]
  linarith only [hu,hd,(scale_bounds hk hm).1]

theorem uniform_bracket (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) :
    guess (K^2) n ≤ (modalHeight n:ℤ) ∧ (modalHeight n:ℤ) ≤
      ⌊√(K^2*n+shiftQ (K^2)+cutoff 2/((10:ℝ)^10000+1)) - 1⌋ := by
  obtain ⟨e,_,he,hm'⟩ := near_formula hk hm n hn
  refine ⟨(all_rows hk hm n hn).1,?_⟩
  rw [hm']
  apply Int.floor_mono
  apply sub_le_sub _ le_rfl
  apply Real.sqrt_le_sqrt
  apply add_le_add le_rfl
  apply he.trans
  apply div_le_div_of_nonneg_left cutoff_pos.2.le (by positivity)
  apply add_le_add _ le_rfl
  exact_mod_cast le_max_right n (10^10000:ℕ)

end
end HeightSwitch.Root
