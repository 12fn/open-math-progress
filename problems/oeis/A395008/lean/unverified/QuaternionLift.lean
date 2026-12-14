import QuaternionBase
namespace QuaternionBalance

def NormalizedProperty : Prop :=
  ∀ a b c d B C x y z : ℝ,
    0 ≤ b → c=b*B → d=b*C → a^2+b^2+c^2+d^2=1 →
    ((23/25:ℝ) ≤ a ∧ a ≤ (116/125:ℝ)) →
    (0 ≤ B ∧ B ≤ 1) → (0 ≤ C ∧ C ≤ 1) → C ≤ B →
    0 ≤ z → z ≤ y → y ≤ x →
    ∃ i : Fin 144, 11*(span (transform i a b c d x y z).1
      (transform i a b c d x y z).2.1 (transform i a b c d x y z).2.2)^2 ≤
      6*(x^2+y^2+z^2)

theorem span_scale (t x y z : ℝ) (ht : 0 ≤ t) :
    span (t*x) (t*y) (t*z)=t*span x y z := by
  simp only [span,abs_mul,abs_of_nonneg ht]
  simp only [← mul_max_of_nonneg,← mul_min_of_nonneg,mul_sub,ht]

theorem unscaled_balancing (hcover : NormalizedProperty)
    (L a b c d x y z : ℝ) (hL : 0<L)
    (hd : 0 ≤ d) (hdc : d ≤ c) (hcb : c ≤ b)
    (hn : a^2+b^2+c^2+d^2=L)
    (hal : (23/25:ℝ)*Real.sqrt L ≤ a) (hau : a ≤ (116/125:ℝ)*Real.sqrt L)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) :
    ∃ i : Fin 144, 11*(span (transform i a b c d x y z).1
      (transform i a b c d x y z).2.1 (transform i a b c d x y z).2.2)^2 ≤
      6*L^2*(x^2+y^2+z^2) := by
  have hs : 0<Real.sqrt L := Real.sqrt_pos.2 hL
  have hs2 := Real.sq_sqrt hL.le
  have hc0 : 0 ≤ c := hd.trans hdc
  have hb0 : 0 ≤ b := hc0.trans hcb
  have hb : 0<b := by
    by_contra! hh
    have hb' : b=0 := by linarith
    have hc' : c=0 := by linarith
    have hd' : d=0 := by linarith
    have ha0 : 0 ≤ a := by linarith
    have halt : a<Real.sqrt L := by linarith
    rw [hb',hc',hd'] at hn
    nlinarith
  let r : ℝ := 1/Real.sqrt L
  have hr : 0<r := by dsimp [r]; positivity
  have hrs : r*Real.sqrt L=1 := by dsimp [r]; field_simp [ne_of_gt hs]
  have hr2 : r^2*L=1 := by rw [←hs2,←mul_pow,hrs]; norm_num
  have ha' : (23/25:ℝ) ≤ r*a ∧ r*a ≤ (116/125:ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hal hr.le
    have h2 := mul_le_mul_of_nonneg_left hau hr.le
    constructor <;> nlinarith only [h1,h2,hrs]
  have hB : 0 ≤ c/b ∧ c/b ≤ 1 := ⟨div_nonneg hc0 hb.le,(div_le_one hb).mpr hcb⟩
  have hC : 0 ≤ d/b ∧ d/b ≤ 1 := ⟨div_nonneg hd hb.le,(div_le_one hb).mpr (hdc.trans hcb)⟩
  have hCB : d/b ≤ c/b := div_le_div_of_nonneg_right hdc hb.le
  have hc' : r*c=(r*b)*(c/b) := by field_simp [ne_of_gt hb]
  have hd' : r*d=(r*b)*(d/b) := by field_simp [ne_of_gt hb]
  have hn' : (r*a)^2+(r*b)^2+(r*c)^2+(r*d)^2=1 := by
    calc
      _=r^2*(a^2+b^2+c^2+d^2) := by ring
      _=1 := by rw [hn,hr2]
  obtain ⟨i,hi⟩ := hcover (r*a) (r*b) (r*c) (r*d) (c/b) (d/b) x y z
    (by positivity) hc' hd' hn' ha' hB hC hCB hz hzy hyx
  rw [transform_scale_quaternion] at hi
  simp only [span_scale _ _ _ _ (sq_nonneg r)] at hi
  refine ⟨i,?_⟩
  let S := span (transform i a b c d x y z).1
    (transform i a b c d x y z).2.1 (transform i a b c d x y z).2.2
  change 11*(r^2*S)^2 ≤ 6*(x^2+y^2+z^2) at hi
  change 11*S^2 ≤ 6*L^2*(x^2+y^2+z^2)
  calc
    11*S^2 = L^2*(11*(r^2*S)^2) := by
      calc
        _=11*(r^2*L)^2*S^2 := by rw [hr2]; ring
        _=_ := by ring
    _ ≤ L^2*(6*(x^2+y^2+z^2)) := mul_le_mul_of_nonneg_left hi (sq_nonneg L)
    _ = _ := by ring

end QuaternionBalance
