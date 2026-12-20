import Check
namespace Pent
noncomputable section
variable {q z w t x y : ℝ}

theorem mix_le (hw : unit w) {a b c d : ℝ} (hx : a ≤ c) (hy : b ≤ d) :
    mix w a b ≤ mix w c d := by
  exact add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hw.2))
    (mul_le_mul_of_nonneg_left hy hw.1)

theorem mix_const (w x : ℝ) : mix w x x = x := by unfold mix; ring

theorem mix_ex (l : x ≤ z) (u : z ≤ y) : ∃ v, unit v ∧ z = mix v x y := by
  rcases (l.trans u).eq_or_lt with h|h
  · exact ⟨0, ⟨le_rfl,zero_le_one⟩, by rw [h,mix_const]; exact u.antisymm (h ▸ l)⟩
  have h' := sub_pos.mpr h
  refine ⟨(z-x)/(y-x), ⟨div_nonneg (sub_nonneg.mpr l) h'.le,
    (div_le_one h').mpr (by linarith)⟩, ?_⟩
  unfold mix
  field_simp
  ring

theorem Root.chord (h : Root q) (r : Row)
    (hl : ok (cap r.l) = true) (hu : ok (cap r.u) = true)
    (el : ok (high r.l) = true) (eu : ok (high r.u) = true)
    (sl : ok (slope r) = true) (hw : unit w) :
    d q (mix w (Z r.l) (Z r.u)) ≤ mix w (H q r.l) (H q r.u) := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · have le : 0 ≤ H q r.l := div_nonneg (h.sound _ hl) (by norm_num)
    have ue : 0 ≤ H q r.u := div_nonneg (h.sound _ hu) (by norm_num)
    simpa [mix_const] using mix_le hw le ue
  · have H1 := mix_le hw (h.high_ok _ el) (h.high_ok _ eu)
    have H2 := mul_le_mul_of_nonneg_left (h.slope_ok _ sl)
      (mul_nonneg hw.1 (sub_nonneg.mpr hw.2))
    unfold mix sq at *
    linarith only [H1,H2]

def time (q : ℝ) (e : Zone) (v : ℝ) := mix v (ev q (left e)) (ev q (right e))
def line (q : ℝ) (e : Zone) (v : ℝ) :=
  mix v (ev q (floorL e)/100) (ev q (floorR e)/100)

theorem Root.line_pos (h : Root q) (e : Zone) (hv : unit w) : 0 < line q e w := by
  have hr := h.params.2.2.1
  have h1 := hv.1
  have h2 := sub_nonneg.mpr hv.2
  have l : 0 < ev q (floorL e)/100 := by
    cases e <;> norm_num [floorL]; linarith
  have r : 0 < ev q (floorR e)/100 := by
    cases e <;> norm_num [floorR]; linarith
  rcases h1.eq_or_lt with root|root
  · simp [line,mix,← root,l]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg h2 l.le) (mul_pos root r)

theorem avg_z (p : Role) (s : Sector) (r : Row) (w x y t : ℝ) :
    avg q p s r (mix w x y) t =
      mix w (avg q p s r x t) (avg q p s r y t) := by
  unfold avg score mix; ring
theorem avg_t (p : Role) (s : Sector) (r : Row) (w x y z : ℝ) :
    avg q p s r z (mix w x y) =
      mix w (avg q p s r z x) (avg q p s r z y) := by
  cases p <;> simp only [avg,score,proj,mix] <;> ring

theorem edge (p : Role) (s : Sector) (r : Row) (e : Zone) (n : ℤ)
    (hv : unit w)
    (hl : bound p (K q) (H q n) (ev q (floorL e)/100) ≤ avg q p s r (Z n) (ev q (left e)))
    (hu : bound p (K q) (H q n) (ev q (floorR e)/100) ≤ avg q p s r (Z n) (ev q (right e))) :
    bound p (K q) (H q n) (line q e w) ≤ avg q p s r (Z n) (time q e w) := by
  unfold time line
  rw [avg_t]
  apply le_trans _ (mix_le hv hl hu)
  apply le_of_eq
  cases p <;> simp only [bound,mix] <;> ring

theorem Root.rect (h : Root q) (p : Role) (s : Sector) (e : Zone) (r : Row)
    (hr : test p s e r = true) (hv : unit w) (l : Z r.l ≤ z) (u : z ≤ Z r.u)
    (m : ℝ) (hm : Costs q p s z (time q e w) m) :
    bound p (K q) (d q z) (line q e w) ≤ m := by
  simp only [test,Bool.and_eq_true,decide_eq_true_iff] at hr
  rcases hr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨m0,m1⟩,hl⟩,hu⟩,el⟩,eu⟩,sl⟩,aa⟩,ab⟩,ba⟩,bb⟩
  have hm' : unit ((r.m:ℝ)/100) := by
    have l0 : 0 ≤ (r.m:ℝ) := by exact_mod_cast m0
    have l1 : (r.m:ℝ) ≤ 100 := by exact_mod_cast m1
    constructor <;> linarith
  have ha : avg q p s r z (time q e w) ≤ m := by
    simpa only [avg,mix_const] using mix_le hm' (hm r.j) (hm r.i)
  apply le_trans _ ha
  obtain ⟨v,hv',rfl⟩ := mix_ex l u
  rw [avg_z]
  have E1 := edge p s r e r.l hv (h.corner_ok _ _ _ _ _ _ aa) (h.corner_ok _ _ _ _ _ _ ab)
  have E2 := edge p s r e r.u hv (h.corner_ok _ _ _ _ _ _ ba) (h.corner_ok _ _ _ _ _ _ bb)
  apply le_trans _ (mix_le hv' E1 E2)
  have hc := mul_le_mul_of_nonneg_right (h.chord r hl hu el eu sl hv') (h.line_pos e hv).le
  cases p <;> simp only [bound,mix] at hc ⊢ <;> linarith only [hc]

end
end Pent
