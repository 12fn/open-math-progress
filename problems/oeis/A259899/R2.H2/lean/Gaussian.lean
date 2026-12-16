import Generic
namespace HeightSwitch.Extend
open Real Finset OMA.S_oeis_a259899 Data
noncomputable section
variable [Data] [Precision]

lemma far_terms {s : ℝ} (hs : 8/3 ≤ s) (j : ℕ) :
    1000*(((j:ℝ)+(A+1))^10*exp (-(((j:ℝ)+(A+1))^2*s))) ≤ (1/(S:ℝ))*(1/2)^j := by
  have ha' : (20:ℝ) ≤ A := by exact_mod_cast Precision.minA
  induction j with
  | zero =>
    rw [Nat.cast_zero, zero_add, pow_zero, mul_one, le_div_iff₀ S_pos]
    have he := pow_le_pow_left₀ (by norm_num) exp_eight exponent
    rw [← exp_nat_mul] at he
    have hex : 3*(exponent:ℝ) ≤ ((A:ℝ)+1)^2 := by exact_mod_cast Precision.small
    have hx : 1000*((A:ℝ)+1)^10*(S:ℝ) ≤ 2900^exponent := by exact_mod_cast Precision.tail
    have ht := hx.trans (he.trans (exp_le_exp.mpr
      (show (exponent:ℝ)*8 ≤ ((A:ℝ)+1)^2*s by
        linarith only [hex,mul_le_mul_of_nonneg_left hs (sq_nonneg ((A:ℝ)+1))])))
    rw [exp_neg]
    have hp := exp_pos (((A:ℝ)+1)^2*s)
    field_simp
    linarith only [ht]
  | succ j ih =>
    rw [Nat.cast_succ, show (j:ℝ)+1+(A+1) = j+(A+1)+1 by ring, pow_succ (1/2:ℝ), ← mul_assoc (1/(S:ℝ))]
    let a := (j:ℝ)+(A+1)
    have ha : 21 ≤ a := by unfold a; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hb : a+1 ≤ 5/4*a := by linarith
    have he : exp (-((a+1)^2*s)) ≤ exp (-(a^2*s))/2900 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<2900)]
      refine (mul_le_mul_of_nonneg_left exp_eight (exp_pos _).le).trans ?_
      rw [← exp_add, exp_le_exp]
      nlinarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ)≤1/2))
    change 1000*((a+1)^10 * _) ≤ 1000*(a^10 * _) * _
    calc
      _ ≤ 1000*((5/4*a)^10 * (exp (-(a^2*s))/2900)) := by gcongr
      _ ≤ _ := by linarith only [show 0 ≤ a^10*exp (-(a^2*s)) by positivity]

lemma far_fit {s v : ℝ} (hs : 8/3 ≤ s) (f : ℝ → ℝ) (g : ℕ → Box)
    (hf : HasSum (fun j : ℕ => f (j+1)) v)
    (hb : ∀ a : ℝ, ((A:ℝ)+1) ≤ a → |f a| ≤ 1000*(a^10 * exp (-(a^2*s))))
    (hg : ∀ a : ℕ, Fits (g a) (f a)) :
    Fits (firstBoxes g A + ⟨-2,2⟩) v := by
  have ht : HasSum (fun j : ℕ => f ((j:ℝ)+((A:ℝ)+1))) (v-∑ j ∈ range A, f ((j:ℝ)+1)) := by
    have he : HasSum (fun j : ℕ => f (((j+A : ℕ):ℝ)+1)) (v-∑ j ∈ range A, f ((j:ℝ)+1)) := by
      rw [hasSum_nat_add_iff (f := fun j : ℕ => f ((j:ℝ)+1))]
      convert! hf using 1
      ring
    apply he.congr_fun
    intro j
    push_cast
    congr 1
    ring
  have hgeo := (hasSum_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num)
    (by norm_num)).mul_left (1/(S:ℝ))
  have hx (j : ℕ) : |f ((j:ℝ)+((A:ℝ)+1))| ≤ 1/(S:ℝ)*(1/2)^j :=
    (hb _ (by simp)).trans (far_terms hs j)
  have hl := hasSum_le (fun j => (abs_le.mp (hx j)).1) hgeo.neg ht
  have hr := hasSum_le (fun j => (abs_le.mp (hx j)).2) ht hgeo
  have hh : Fits ⟨-2,2⟩ (v-∑ j ∈ range A, f ((j:ℝ)+1)) := by
    norm_num [Fits]
    constructor
    · rw [← div_le_iff₀ S_pos]
      norm_num [div_eq_mul_inv] at hl ⊢
      linarith only [hl]
    · rw [← le_div_iff₀ S_pos]
      norm_num [div_eq_mul_inv] at hr ⊢
      linarith only [hr]
  simpa only [add_sub_cancel] using (first_ok hg A).add hh

lemma base_eval {x : Box} {s : ℝ} (hx : Fits x s) (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    Fits (firstBoxes (baseB x) A + ⟨-2,2⟩) (-deriv heightDensity (√s)) := by
  have hp : 0 < s := by linarith
  have hh := base_general (sqrt_pos_of_pos hp)
  rw [sq_sqrt hp.le] at hh
  refine far_fit hs (baseTerm s) _ hh ?_ (baseB_ok hx (by linarith) (by linarith))
  intro a ha
  have hA : (20:ℝ) ≤ A := by exact_mod_cast Precision.minA
  have hA' : 21 ≤ a := by linarith
  have ha' : 1 ≤ a := by linarith
  have hu := pow_le_pow_right₀ ha' (by decide : 6 ≤ 10)
  have hv := pow_le_pow_right₀ ha' (by decide : 4 ≤ 10)
  have hw := pow_le_pow_right₀ ha' (by decide : 2 ≤ 10)
  rw [baseTerm, leading, mul_comm (exp _), ← mul_assoc, abs_mul, abs_of_pos (exp_pos _),
    ← mul_assoc 1000]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have h₁ : a^2*s ≤ 3*a^2 := by nlinarith
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  have h₃ : 0 ≤ a^2*s := by positivity
  rw [pol, abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg a),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg a), mul_nonneg (sq_nonneg a) h₃,
    mul_nonneg (sq_nonneg a) (sq_nonneg (a^2*s)), pow_nonneg (show 0 ≤ a by linarith) 4]

lemma test_eval {x y : Box} {s q : ℝ} (hx : Fits x s) (hy : Fits y q)
    (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) (hq : 3 ≤ q) (hq' : q ≤ 4) :
    Fits (firstBoxes (testB x y) A + ⟨-2,2⟩) ((-curvature s)*(shiftQ s-q)) := by
  have hp : 0 < s := by linarith
  have hc := (curvature_neg (show 2 ≤ s by linarith) (by linarith)).ne
  have hh : HasSum (fun j : ℕ => correctionTest s q ((j:ℝ)+1)) ((-curvature s)*(shiftQ s-q)) := by
    rw [show -curvature s*(shiftQ s-q) = (5*s/2-q)*(-curvature s) - bias s by
      unfold shiftQ; field_simp; ring]
    exact ((slope_sum hp).mul_left (5*s/2-q)).sub (bias_sum hp)
  refine far_fit hs _ _ hh ?_ (testB_ok hx hy (by linarith) (by linarith))
  intro a ha
  have hA : (20:ℝ) ≤ A := by exact_mod_cast Precision.minA
  have hA' : 21 ≤ a := by linarith
  rw [test_eq, abs_mul, abs_of_pos (exp_pos _), ← mul_assoc 1000]
  exact mul_le_mul_of_nonneg_right (poly_bound hs hs' hq hq' (by linarith : 3 ≤ a)) (exp_pos _).le

lemma neg_of_cert {x : Box} {s : ℝ} (h : Fits (x+⟨-2,2⟩) s)
    (hu : x.hi < -(10^15)) : s < 0 := by
  have hh : (x.hi:ℝ) < -(10^15) := by exact_mod_cast hu
  have he : s*S ≤ ((x.hi+2:ℤ):ℝ) := h.2
  push_cast at he
  exact neg_of_mul_neg_left (by linarith : s*S < 0) S_pos.le

lemma pos_of_cert {x : Box} {s : ℝ} (h : Fits (x+⟨-2,2⟩) s)
    (hu : 10^15 < x.lo) : 0 < s := by
  have hh : (10:ℝ)^15 < x.lo := by exact_mod_cast hu
  have he : ((x.lo + -2:ℤ):ℝ) ≤ s*S := h.1
  push_cast at he
  exact pos_of_mul_pos_left (by linarith : 0 < s*S) S_pos.le

def val (z : ℤ) : ℝ := z / (S:ℝ)

lemma val_ok (b : Box) (hb : b.lo = b.hi) : Fits b (val b.lo) := by
  rw [Fits,val,div_mul_cancel₀ _ S_pos.ne',hb]
  exact ⟨le_rfl,le_rfl⟩

lemma val_s {z : ℤ} (h : 8*S ≤ 3*z ∧ 4*z ≤ 11*S) :
    8/3 ≤ val z ∧ val z ≤ 11/4 := by
  have hl : 8*(S:ℝ) ≤ 3*(z:ℝ) := by exact_mod_cast h.1
  have hu : 4*(z:ℝ) ≤ 11*(S:ℝ) := by exact_mod_cast h.2
  rw [val, le_div_iff₀ S_pos,div_le_iff₀ S_pos]
  constructor <;> linarith

lemma val_q {z : ℤ} (h : 3*S ≤ z ∧ z ≤ 4*S) :
    3 ≤ val z ∧ val z ≤ 4 := by
  rw [val, le_div_iff₀ S_pos,div_le_iff₀ S_pos]
  exact_mod_cast h

theorem fine_bounds (hv : Valid) {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Fits betweenS (K^2) ∧ Fits ⟨leftQ.lo,rightQ.hi⟩ (shiftQ (K^2)) := by
  obtain ⟨hslo,hshi,hqlo,hqhi,h₁,h₂,h₃,h₄⟩ := hv
  have hd := (hm.isLocalMax (Ioi_mem_nhds hk)).deriv_eq_zero
  have hl := val_s (z := leftS.lo) hslo
  have hr := val_s (z := rightS.lo) hshi
  have ha : √(val leftS.lo) ∈ Set.Icc (√2) (√3) :=
    ⟨sqrt_le_sqrt (by linarith),sqrt_le_sqrt (by linarith)⟩
  have hb : √(val rightS.lo) ∈ Set.Icc (√2) (√3) :=
    ⟨sqrt_le_sqrt (by linarith),sqrt_le_sqrt (by linarith)⟩
  have hs : Fits betweenS (K^2) := by
    change (leftS.lo:ℝ) ≤ K^2*S ∧ K^2*S ≤ (rightS.lo:ℝ)
    rw [← div_le_iff₀ S_pos,← le_div_iff₀ S_pos]
    change val leftS.lo ≤ K^2 ∧ K^2 ≤ val rightS.lo
    constructor
    · rw [← show √(val leftS.lo) ≤ K ↔ val leftS.lo ≤ K^2 by
        rw [sqrt_le_iff,and_iff_right hk.le]]
      by_contra! h
      have he := slope_strict (scale_range hk hm) ha h
      rw [hd] at he
      linarith only [neg_of_cert (base_eval (val_ok leftS rfl) hl.1 hl.2) h₁,he]
    · rw [← le_sqrt hk.le (by linarith : 0 ≤ val rightS.lo)]
      by_contra! h
      have he := slope_strict hb (scale_range hk hm) h
      rw [hd] at he
      linarith only [pos_of_cert (base_eval (val_ok rightS rfl) hr.1 hr.2) h₂,he]
  refine ⟨hs,?_⟩
  have hq := val_q (z := leftQ.lo) hqlo
  have hq' := val_q (z := rightQ.lo) hqhi
  obtain ⟨hs₁,hs₂⟩ := scale_refined hk hm
  have hp := neg_pos.mpr (scale_curv hk hm)
  change (leftQ.lo:ℝ) ≤ shiftQ (K^2)*S ∧ shiftQ (K^2)*S ≤ (rightQ.lo:ℝ)
  rw [← div_le_iff₀ S_pos,← le_div_iff₀ S_pos]
  change val leftQ.lo ≤ shiftQ (K^2) ∧ shiftQ (K^2) ≤ val rightQ.lo
  constructor
  · have hl' := pos_of_cert (test_eval hs (val_ok leftQ rfl) hs₁ hs₂ hq.1 hq.2) h₃
    exact le_of_lt (sub_pos.mp (pos_of_mul_pos_right hl' hp.le))
  · have hr' := neg_of_cert (test_eval hs (val_ok rightQ rfl) hs₁ hs₂ hq'.1 hq'.2) h₄
    exact le_of_lt (sub_neg.mp (neg_of_mul_neg_right hr' hp.le))

end
end HeightSwitch.Extend
