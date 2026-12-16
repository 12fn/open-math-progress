import DRational
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Finset Real Filter Topology
namespace HeightSwitch.RationalTest

def Test {F : Type} [Field F] [LinearOrder F]
    (l u r v : F) (m n k : ℕ) : Prop :=
  8/3 ≤ l ∧ l ≤ 11/4 ∧ 8/3 ≤ u ∧ u ≤ 11/4 ∧
  3 ≤ r ∧ r ≤ 4 ∧ 3 ≤ v ∧ v ≤ 4 ∧ 4 ≤ k ∧
  B l (upperE l k) (lowerE l k) m + errorAt F m < 0 ∧
  errorAt F m < B u (lowerE u k) (upperE u k) m ∧
  errorAt F n < C l u r (lowerE u k) (upperE l k) n ∧
  C u l v (upperE l k) (lowerE u k) n + errorAt F n < 0

instance (l u r v : ℚ) (m n k : ℕ) : Decidable (Test l u r v m n k) := by
  unfold Test
  infer_instance

noncomputable section

lemma cast_test (l u r v : ℚ) (m n k : ℕ) :
    Test l u r v m n k ↔ Test (l:ℝ) u r v m n k := by
  have b (x z w : ℚ) : ((B x z w m : ℚ) : ℝ) = B (x:ℝ) z w m := by
    unfold B
    push_cast
    rfl
  have c (x y t z w : ℚ) : ((C x y t z w n : ℚ) : ℝ) = C (x:ℝ) y t z w n := by
    unfold C
    push_cast
    rfl
  have h₁ (x : ℚ) : ((lowerE x k : ℚ) : ℝ) = lowerE (x:ℝ) k := by unfold lowerE; push_cast; rfl
  have h₂ (x : ℚ) : ((upperE x k : ℚ) : ℝ) = upperE (x:ℝ) k := by unfold upperE; push_cast; rfl
  have h₃ (j : ℕ) : (errorAt ℚ j:ℝ) = errorAt ℝ j := by unfold errorAt; push_cast; rfl
  unfold Test
  simp only [← h₁,← h₂,← h₃,← b,← c]
  rw [← show ((8/3:ℚ):ℝ) = 8/3 by norm_num,← show ((11/4:ℚ):ℝ) = 11/4 by norm_num]
  norm_cast

lemma Test.correct {K l u r v : ℝ} {m n k : ℕ}
    (h : Test l u r v m n k) (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    l < K^2 ∧ K^2 < u ∧ r < shiftQ (K^2) ∧ shiftQ (K^2) < v := by
  obtain ⟨hl,hl',hu,hu',hr,hr',hv,hv',hk',bl,bu,cr,cv⟩ := h
  obtain ⟨el,fl,gl⟩ := exp_pair hl hl' hk'
  obtain ⟨eu,fu,gu⟩ := exp_pair hu hu' hk'
  have ls : l < K^2 := by
    rw [← (base_sign hk hm hl hl').1]
    have h1 := bmono (show 0 ≤ l by linarith) (exp_pos _).le el gl fl m
    linarith only [bl,h1,(abs_le.mp (best hl hl' m)).2]
  have su : K^2 < u := by
    rw [← (base_sign hk hm hu hu').2]
    have h1 := bmono (show 0 ≤ u by linarith) eu (exp_pos _).le fu gu m
    linarith only [bu,h1,(abs_le.mp (best hu hu' m)).1]
  have e₁ := fu.trans (exp_le_exp.mpr (neg_le_neg su.le))
  have e₂ := (exp_le_exp.mpr (neg_le_neg ls.le)).trans gl
  have hs := scale_refined hk hm
  have hc := neg_pos.mpr (scale_curv hk hm)
  refine ⟨ls,su,?_,?_⟩
  · have h1 := cmono (show 0 ≤ l by linarith) (sq_nonneg K) (show 0 ≤ r by linarith)
      ls.le su.le eu (exp_pos _).le e₁ e₂ n
    apply sub_pos.mp
    apply pos_of_mul_pos_right _ hc.le
    change 0 < correction (K^2) r
    linarith only [cr,h1,(abs_le.mp (cest hs.1 hs.2 hr hr' n)).1]
  · have h1 := cmono (sq_nonneg K) (show 0 ≤ l by linarith) (show 0 ≤ v by linarith)
      su.le ls.le (exp_pos _).le eu e₂ e₁ n
    apply sub_neg.mp
    apply neg_of_mul_neg_right _ hc.le
    change correction (K^2) v < 0
    linarith only [cv,h1,(abs_le.mp (cest hs.1 hs.2 hv hv' n)).2]

lemma b_limit {z w : ℕ → ℝ} {a b : ℝ}
    (hz : Tendsto z atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 b)) (x : ℝ) (m : ℕ) :
    Tendsto (fun k => B x (z k) (w k) m) atTop (𝓝 (B x a b m)) :=
by
  have h : Continuous (fun p : ℝ × ℝ => B x p.1 p.2 m) :=
    bcont continuous_const continuous_fst continuous_snd m
  simpa only [Function.comp_def] using (h.tendsto (a,b)).comp (hz.prodMk_nhds hw)

lemma c_limit {z w : ℕ → ℝ} {a b : ℝ}
    (hz : Tendsto z atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 b)) (x y t : ℝ) (m : ℕ) :
    Tendsto (fun k => C x y t (z k) (w k) m) atTop (𝓝 (C x y t a b m)) :=
by
  have h : Continuous (fun p : ℝ × ℝ => C x y t p.1 p.2 m) :=
    ccont continuous_const continuous_const continuous_const continuous_fst continuous_snd m
  simpa only [Function.comp_def] using (h.tendsto (a,b)).comp (hz.prodMk_nhds hw)

lemma exp_stage {l u r v : ℝ} {m n : ℕ} (hl : 8/3 ≤ l) (hl' : l ≤ 11/4)
    (hu : 8/3 ≤ u) (hu' : u ≤ 11/4) (hr : 3 ≤ r) (hr' : r ≤ 4) (hv : 3 ≤ v) (hv' : v ≤ 4)
    (lb : B l (exp (-l)) (exp (-l)) m + errorAt ℝ m < 0)
    (ub : errorAt ℝ m < B u (exp (-u)) (exp (-u)) m)
    (lc : errorAt ℝ n < C l u r (exp (-u)) (exp (-l)) n)
    (uc : C u l v (exp (-l)) (exp (-u)) n + errorAt ℝ n < 0) :
    ∃ k : ℕ, Test l u r v m n k := by
  have h₁ := (((b_limit (upper_lim l) (lower_lim l) l m).add_const (errorAt ℝ m)).eventually
    (gt_mem_nhds lb))
  have h₂ := (b_limit (lower_lim u) (upper_lim u) u m).eventually (lt_mem_nhds ub)
  have h₃ := (c_limit (lower_lim u) (upper_lim l) l u r n).eventually (lt_mem_nhds lc)
  have h₄ := ((c_limit (upper_lim l) (lower_lim u) u l v n).add_const (errorAt ℝ n)).eventually
    (gt_mem_nhds uc)
  obtain ⟨k,hk,h₁',h₂',h₃',h₄'⟩ :=
    ((eventually_ge_atTop 4).and (h₁.and (h₂.and (h₃.and h₄)))).exists
  exact ⟨k,hl,hl',hu,hu',hr,hr',hv,hv',hk,h₁',h₂',h₃',h₄'⟩

lemma base_stage {l u : ℝ} (hl : 8/3 ≤ l) (hl' : l ≤ 11/4) (hu : 8/3 ≤ u) (hu' : u ≤ 11/4)
    (h₁ : base l < 0) (h₂ : 0 < base u) :
    ∃ m : ℕ, B l (exp (-l)) (exp (-l)) m + errorAt ℝ m < 0 ∧
      errorAt ℝ m < B u (exp (-u)) (exp (-u)) m := by
  have he : 0 < min (-base l/2) (base u/2) := lt_min (by linarith) (by linarith)
  obtain ⟨m,hm⟩ := (error_lim.eventually (gt_mem_nhds he)).exists
  have h := lt_min_iff.mp hm
  exact ⟨m,by linarith only [h.1,(abs_le.mp (best hl hl' m)).1],
    by linarith only [h.2,(abs_le.mp (best hu hu' m)).2]⟩

lemma nearby_rat {x a b : ℝ} (ha : a < x) (hb : x < b) (P : ℝ × ℝ → Prop)
    (h : ∀ᶠ y in 𝓝 (x,x), P y) :
    ∃ l u : ℚ, a < l ∧ (l:ℝ) < x ∧ x < u ∧ (u:ℝ) < b ∧ P (l,u) := by
  rw [nhds_prod_eq,eventually_prod_iff] at h
  obtain ⟨L,hL,U,hU,hp⟩ := h
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp (hL.and (lt_mem_nhds ha))
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp (hU.and (gt_mem_nhds hb))
  obtain ⟨l,hl,hl'⟩ := exists_rat_btwn (show x-δ < x by linarith)
  obtain ⟨u,hu,hu'⟩ := exists_rat_btwn (show x < x+ε by linarith)
  have h₁ := @hδ (l:ℝ) (by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith)
  have h₂ := @hε (u:ℝ) (by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith)
  exact ⟨l,u,h₁.2,hl',hu,h₂.2,hp h₁.1 h₂.1⟩

lemma open_shift {x r v : ℝ} {n : ℕ}
    (h₁ : errorAt ℝ n < C x x r (exp (-x)) (exp (-x)) n)
    (h₂ : C x x v (exp (-x)) (exp (-x)) n + errorAt ℝ n < 0) :
    ∀ᶠ y : ℝ × ℝ in 𝓝 (x,x),
      errorAt ℝ n < C y.1 y.2 r (exp (-y.2)) (exp (-y.1)) n ∧
      C y.2 y.1 v (exp (-y.1)) (exp (-y.2)) n + errorAt ℝ n < 0 := by
  have ha : Continuous (fun y : ℝ × ℝ => C y.1 y.2 r (exp (-y.2)) (exp (-y.1)) n) :=
    ccont continuous_fst continuous_snd continuous_const (by fun_prop) (by fun_prop) n
  have hb : Continuous (fun y : ℝ × ℝ => C y.2 y.1 v (exp (-y.1)) (exp (-y.2)) n) :=
    ccont continuous_snd continuous_fst continuous_const (by fun_prop) (by fun_prop) n
  exact ((ha.tendsto (x,x)).eventually (lt_mem_nhds h₁)).and
    (((hb.tendsto (x,x)).add_const (errorAt ℝ n)).eventually (gt_mem_nhds h₂))

lemma shift_stage {x r v : ℝ} (hl : 8/3 ≤ x) (hu : x ≤ 11/4)
    (hr : 3 ≤ r) (hr' : r < shiftQ x) (hv : shiftQ x < v) (hv' : v ≤ 4) :
    ∃ n : ℕ, errorAt ℝ n < C x x r (exp (-x)) (exp (-x)) n ∧
      C x x v (exp (-x)) (exp (-x)) n + errorAt ℝ n < 0 := by
  have hc := neg_pos.mpr (curvature_neg (show 2 ≤ x by linarith) (by linarith))
  have hc₁ : 0 < correction x r := mul_pos hc (sub_pos.mpr hr')
  have hc₂ : correction x v < 0 := mul_neg_of_pos_of_neg hc (sub_neg.mpr hv)
  have he : 0 < min (correction x r/2) (-correction x v/2) := lt_min (by linarith) (by linarith)
  obtain ⟨m,hm⟩ := (error_lim.eventually (gt_mem_nhds he)).exists
  have h := lt_min_iff.mp hm
  refine ⟨m,?_,?_⟩
  · linarith only [h.1,(abs_le.mp (cest hl hu hr (by linarith) m)).2]
  · linarith only [h.2,(abs_le.mp (cest hl hu (by linarith) hv' m)).1]

theorem arbitrary_precision {K ε : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (he : 0 < ε) :
    ∃ l u r v : ℚ, ∃ m n k : ℕ, Test l u r v m n k ∧
      K^2-ε < l ∧ (u:ℝ) < K^2+ε ∧ shiftQ (K^2)-ε < r ∧ (v:ℝ) < shiftQ (K^2)+ε := by
  obtain ⟨h₁,h₂⟩ := precise_scale hk hm
  obtain ⟨h₃,h₄⟩ := precise_shift hk hm
  unfold sLo at h₁
  unfold sHi at h₂
  unfold qLo at h₃
  unfold qHi at h₄
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show max 3 (shiftQ (K^2)-ε) < shiftQ (K^2)
    from max_lt (by linarith) (by linarith))
  obtain ⟨v,hv,hv'⟩ := exists_rat_btwn (show shiftQ (K^2) < min 4 (shiftQ (K^2)+ε)
    from lt_min (by linarith) (by linarith))
  obtain ⟨hr₁,hr₂⟩ := max_lt_iff.mp hr
  obtain ⟨hv₁,hv₂⟩ := lt_min_iff.mp hv'
  have hs : 8/3 < K^2 := by linarith
  have ht : K^2 < 11/4 := by linarith
  obtain ⟨n,hc,hc'⟩ := shift_stage hs.le ht.le hr₁.le hr' hv hv₁.le
  obtain ⟨l,u,hl,hl',hu,hu',ha,hb⟩ :=
    nearby_rat (max_lt hs (show K^2-ε < K^2 by linarith))
      (lt_min ht (show K^2 < K^2+ε by linarith)) _ (open_shift hc hc')
  obtain ⟨hl₁,hl₂⟩ := max_lt_iff.mp hl
  obtain ⟨hu₁,hu₂⟩ := lt_min_iff.mp hu'
  have bl := (base_sign hk hm hl₁.le (hl'.trans ht).le).1.mpr hl'
  have bu := (base_sign hk hm (hs.trans hu).le hu₁.le).2.mpr hu
  obtain ⟨m,h₅,h₆⟩ := base_stage hl₁.le (hl'.trans ht).le (hs.trans hu).le hu₁.le bl bu
  obtain ⟨k,hk'⟩ := exp_stage hl₁.le (hl'.trans ht).le (hs.trans hu).le hu₁.le
    hr₁.le (by linarith) (by linarith) hv₁.le h₅ h₆ ha hb
  exact ⟨l,u,r,v,m,n,k,(cast_test ..).mpr hk',hl₂,hu₂,hr₂,hv₂⟩
end
end HeightSwitch.RationalTest
