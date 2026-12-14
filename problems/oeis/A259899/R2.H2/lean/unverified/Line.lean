import Close
namespace HeightSwitch.Discrete
open Real Endpoints OMA.S_oeis_a259899

lemma strip_det {A B C a b c : ℝ} (ha : 0 < A) (hab : A < B) (hbc : B < C)
    (hr : C ≤ 4*A)
    (h₁ : -0.14/A ≤ a ∧ a ≤ 0.18/A) (h₂ : -0.14/B ≤ b ∧ b ≤ 0.18/B)
    (h₃ : -0.14/C ≤ c ∧ c ≤ 0.18/C) :
    |(C-A)*b - (C-B)*a - (B-A)*c| < 1 := by
  have bounds {x y : ℝ} (hx : A ≤ x) (hy : -0.14/x ≤ y ∧ y ≤ 0.18/x) :
      -0.14/A ≤ y ∧ y ≤ 0.18/A := by
    refine ⟨le_trans ?_ hy.1,hy.2.trans (div_le_div_of_nonneg_left (by norm_num) ha hx)⟩
    rw [neg_div, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left (by norm_num) ha hx)
  have ht {x u : ℝ} (hx : -0.14/A ≤ x ∧ x ≤ 0.18/A) (hu : 0 ≤ u) :
      u*(-0.14/A) ≤ u*x ∧ u*x ≤ u*(0.18/A) :=
    ⟨mul_le_mul_of_nonneg_left hx.1 hu,mul_le_mul_of_nonneg_left hx.2 hu⟩
  have he := ht h₁ (sub_nonneg.mpr hbc.le)
  have hf := ht (bounds hab.le h₂) (sub_nonneg.mpr (hab.trans hbc).le)
  have hg := ht (bounds (hab.trans hbc).le h₃) (sub_nonneg.mpr hab.le)
  have h : C/A ≤ 4 := (div_le_iff₀ ha).mpr hr
  have h' := div_self ha.ne'
  simp only [div_eq_mul_inv] at he hf hg h h'
  rw [abs_lt]
  constructor <;> linarith only [he,hf,hg,h,h']

variable {K : ℝ} {i j k u v w : ℕ}

noncomputable def before (s : ℝ) (h n : ℕ) : ℝ := x s h - ((n:ℝ)+1)

lemma line (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hi : Close i u) (hj : Close j v) (hk' : Close k w)
    (hl : 1000 ≤ i) (hij : i < j) (hjk : j < k) (hu : k+2 ≤ 2*(i+2)) :
    (X k-X i)*before (K^2) j v =
      (X k-X j)*before (K^2) i u + (X j-X i)*before (K^2) k w := by
  have hX : X k ≤ 4*X i := by
    have he : (k:ℝ)+2 ≤ 2*(i+2) := by exact_mod_cast hu
    unfold X
    linarith only [pow_le_pow_left₀ (by positivity) he 2]
  have det := strip_det (Xpos _) (Xmono hij) (Xmono hjk) hX
    (close_range hk hm hl hi) (close_range hk hm (by omega) hj)
    (close_range hk hm (by omega) hk')
  let t (h : ℕ) := ((h:ℤ)+2)^2
  let d := (t k-t i)*(-(v:ℤ)) + (t k-t j)*u + (t j-t i)*w
  have heq :
      (X k-X i)*before (K^2) j v - (X k-X j)*before (K^2) i u -
        (X j-X i)*before (K^2) k w = (d:ℝ) := by
    unfold before x X d t
    push_cast
    ring
  have hd : |(d:ℝ)| < 1 := by rw [← heq]; exact det
  have hz : |d| < 1 := by exact_mod_cast hd
  have he : d = 0 := by rw [abs_lt] at hz; omega
  rw [he,Int.cast_zero] at heq
  linarith only [heq]

lemma line_safe (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hi : Close i u) (hj : Close j v) (hk' : Close k w)
    (hl : 1000 ≤ i) (hij : i < j) (hjk : j < k) (hu : k+2 ≤ 2*(i+2))
    (h₁ : before (K^2) i u ≤ 0) (h₂ : before (K^2) k w ≤ 0) :
    before (K^2) j v ≤ 0 := by
  have he := line hk hm hi hj hk' hl hij hjk hu
  apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr (Xmono (hij.trans hjk)))
  rw [he]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Xmono hjk).le) h₁)
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Xmono hij).le) h₂)

lemma unique_cross {h : ℕ} (hh : 1 ≤ h) (hu : Cross h u) (hv : Cross h v) : u = v := by
  have step {a b : ℕ} (ha : Cross h a) (hb : Cross h b) : b ≤ a := by
    by_contra! hlt
    have h₁ := ha.1
    have h₂ := (sign_exact (a+1) h hh (by omega)).mp ha.2.2
    have h₃ := higher_later (a+1) b h hh (by omega) hlt h₂
    exact hb.2.1.not_gt ((sign_exact b h hh hb.1).mpr h₃)
  exact le_antisymm (step hv hu) (step hu hv)

lemma cross_bound (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 100 < i) (hc : Cross i u) : u ≤ (i+2)^2 := by
  have hl := hc.1
  have ht := mt (column_bounds hk hm u i (by omega) hl).1
    (mt (sign_exact u i (by omega) hl).mpr hc.2.1.not_gt)
  rw [boundary_le (sq_pos_of_pos hk)] at ht
  have he : (u:ℝ) ≤ ((i:ℝ)+2)^2 := by
    linarith only [ht,mul_le_mul_of_nonneg_right (scale_bounds hk hm).1
      (Nat.cast_nonneg (α := ℝ) u), (shift_range hk hm).1,Nat.cast_nonneg (α := ℝ) u]
  exact_mod_cast he

lemma lift_test (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h n : ℕ} (hh : 100 < h)
    (H : ∀ t u v : ℕ, 1 ≤ t → Cross (stretch t h) u → Cross (stretch (t^2) h) v →
      Test h t n u v) : before (K^2) h n ≤ 0 := by
  rw [before,sub_nonpos]
  by_contra! hbad
  let d := x (K^2) h - ((n:ℝ)+1)
  have hd : 0 < d := sub_pos.mpr hbad
  obtain ⟨t,ht⟩ := exists_nat_gt (6/d)
  have ht' : 0 < (t:ℝ) := lt_trans (by positivity) ht
  have ht₁ : 1 ≤ t := by exact_mod_cast (show 0 < t by exact_mod_cast ht')
  obtain ⟨u,hu⟩ := cross_exists hk hm (hh.trans_le (stretch_ge ht₁ h))
  obtain ⟨v,hv⟩ := cross_exists hk hm
    (hh.trans_le (stretch_ge (one_le_pow₀ (n := 2) ht₁) h))
  have he := (abs_le.mp (samples hk hm hh ht₁ hu hv)).1
  have hf := test_real.mp (H t u v ht₁ hu hv)
  have hq : 6 < (t:ℝ)^2*d := by
    have ht₂ : (1:ℝ) ≤ t := by exact_mod_cast ht₁
    exact ((div_lt_iff₀ hd).mp ht).trans_le
      (mul_le_mul_of_nonneg_right (by nlinarith) hd.le)
  unfold d at hq
  linarith only [he,hf,hq]

instance (h n : ℕ) : Decidable (Cross h n) := by unfold Cross; infer_instance
instance (h n : ℕ) : Decidable (Close h n) := by unfold Close; infer_instance
instance (h t n u v : ℕ) : Decidable (Test h t n u v) := by unfold Test; infer_instance

def blockHeights (r : ℕ) : Finset ℕ :=
  (Finset.range (2^(r+1))).filter fun h =>
    1000 ≤ h ∧ (h+2).log2 = r ∧ ∃ n ∈ Finset.range ((h+2)^2+1), Close h n

def Target (r h : ℕ) : Prop :=
  h ∈ blockHeights r ∧
    ((∀ i ∈ blockHeights r, h ≤ i) ∨ (∀ i ∈ blockHeights r, i ≤ h))

lemma in_block (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 1000 ≤ i) (hc : Close i u) : i ∈ blockHeights (i+2).log2 := by
  have ht := cross_bound hk hm (by omega) hc.1
  have he := Nat.lt_log2_self (n := i+2)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hh,rfl,
    u,Finset.mem_range.mpr (by omega),hc⟩

lemma same_block {r : ℕ} (hi : i ∈ blockHeights r) (hj : j ∈ blockHeights r) :
    j+2 ≤ 2*(i+2) := by
  have he := ((Nat.log2_eq_iff (n := i+2) (by omega)).mp
    (Finset.mem_filter.mp hi).2.2.1).1
  have hf := ((Nat.log2_eq_iff (n := j+2) (by omega)).mp
    (Finset.mem_filter.mp hj).2.2.1).2
  rw [pow_succ] at hf
  omega

lemma two_targets {r : ℕ} (hi : Target r i) (hj : Target r j) (hk : Target r k)
    (hl : i < j) (hu : j < k) : False := by
  rcases hj.2 with ht|ht
  · exact hl.not_ge (ht i hi.1)
  · exact hu.not_ge (ht k hk.1)

def EndpointTests : Prop :=
  ∀ r h n : ℕ, Target r h → Cross h n → ∀ t u v : ℕ, 1 ≤ t →
    Cross (stretch t h) u → Cross (stretch (t^2) h) v → Test h t n u v

lemma block_safe (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (H : EndpointTests) (hh : 1000 ≤ j) (hc : Close j v) :
    before (K^2) j v ≤ 0 := by
  let r := (j+2).log2
  let T := blockHeights r
  have hj : j ∈ T := in_block hk hm hh hc
  have ht : T.Nonempty := ⟨j,hj⟩
  let i := T.min' ht
  let k := T.max' ht
  have hi : i ∈ T := T.min'_mem ht
  have hk' : k ∈ T := T.max'_mem ht
  have tm : Target r i := ⟨hi,.inl (fun b hb => T.min'_le b hb)⟩
  have tM : Target r k := ⟨hk',.inr (fun b hb => T.le_max' b hb)⟩
  obtain ⟨hl,_,u,_,hu⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨hr,_,w,_,hw⟩ := (Finset.mem_filter.mp hk').2
  rcases lt_or_eq_of_le (T.min'_le _ hj) with h₁|h₁
  · rcases lt_or_eq_of_le (T.le_max' _ hj) with h₂|h₂
    · exact line_safe hk hm hu hc hw hl h₁ h₂ (same_block hi hk')
        (lift_test hk hm (by omega) (H _ _ _ tm hu.1))
        (lift_test hk hm (by omega) (H _ _ _ tM hw.1))
    · exact lift_test hk hm (by omega) (H r j v (h₂.symm ▸ tM) hc.1)
  · exact lift_test hk hm (by omega) (H r j v (h₁ ▸ tm) hc.1)
