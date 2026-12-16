import Mathlib
namespace A270706.Smooth
noncomputable section

def sqp (u : ℝ) := max 0 u ^ 2
def inc (u s : ℝ) := sqp (u+s) - sqp u

lemma inc_range {u s M : ℝ} (hs : 0 ≤ s) (hm : 0 ≤ M) (hu : u+s ≤ M) :
    0 ≤ inc u s ∧ inc u s ≤ 2*M*s := by
  unfold inc sqp
  rcases le_total (u+s) 0 with h|h
  · rw [max_eq_left h,max_eq_left (show u ≤ 0 by linarith)]
    exact ⟨by ring_nf; norm_num,by nlinarith⟩
  rw [max_eq_right h]
  rcases le_total u 0 with g|g
  · rw [max_eq_left g]
    constructor
    · nlinarith
    · nlinarith [mul_le_mul hu (show u+s ≤ s by linarith) h hm]
  rw [max_eq_right g]
  constructor <;> nlinarith

lemma inc_mono {u v s : ℝ} (hs : 0 ≤ s) (hu : u ≤ v) :
    inc u s ≤ inc v s ∧ inc v s - inc u s ≤ 2*(v-u)*s := by
  unfold inc sqp
  rcases le_total (v+s) 0 with h|h
  · rw [max_eq_left h, max_eq_left (show v ≤ 0 by linarith),
        max_eq_left (show u ≤ 0 by linarith),max_eq_left (show u+s ≤ 0 by linarith)]
    constructor <;> nlinarith
  rw [max_eq_right h]
  rcases le_total 0 u with g|g
  · rw [max_eq_right g, max_eq_right (show 0 ≤ v by linarith),
      max_eq_right (show 0 ≤ u+s by linarith)]
    constructor <;> nlinarith
  rw [max_eq_left g]
  rcases le_total v 0 with e|e <;> rcases le_total (u+s) 0 with f|f
  · rw [max_eq_left e,max_eq_left f]
    constructor <;> nlinarith [
      mul_le_mul (show v+s ≤ v-u by linarith) (show v+s ≤ s by linarith) h (by linarith : 0 ≤ v-u)]
  · rw [max_eq_left e,max_eq_right f]
    constructor <;> nlinarith [mul_nonpos_of_nonpos_of_nonneg (add_nonpos g e) (sub_nonneg.mpr hu)]
  · rw [max_eq_right e,max_eq_left f]
    constructor <;> nlinarith
  · rw [max_eq_right e,max_eq_right f]
    constructor <;> nlinarith [sq_le_sq' (by linarith : -s ≤ u) (by linarith : u ≤ s)]

lemma inc_lip {u v s : ℝ} (hs : 0 ≤ s) :
    |inc u s - inc v s| ≤ 2*|u-v| *s := by
  rcases le_total u v with h|h
  · rw [abs_sub_comm, abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (inc_mono hs h).1)]
    exact (inc_mono hs h).2
  rw [abs_of_nonneg (sub_nonneg.mpr h),
    abs_of_nonneg (sub_nonneg.mpr (inc_mono hs h).1)]
  exact (inc_mono hs h).2

def F (t : ℝ) := (sqp (3-t) - 2*sqp (2-t) + sqp (1-t))/4

lemma F_left {t : ℝ} (ht : t ≤ 1) : F t = 1/2 := by
  unfold F sqp
  rw [max_eq_right (by linarith : 0 ≤ 3-t),max_eq_right (by linarith : 0 ≤ 2-t),
    max_eq_right (by linarith : 0 ≤ 1-t)]
  ring

lemma F_right {t : ℝ} (ht : 3 ≤ t) : F t = 0 := by
  unfold F sqp
  rw [max_eq_left (by linarith : 3-t ≤ 0),max_eq_left (by linarith : 2-t ≤ 0),
    max_eq_left (by linarith : 1-t ≤ 0)]
  norm_num

lemma F_lip {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    |F u - F v| ≤ 6*(v-u) := by
  have H (c : ℝ) (hc : c ≤ 3) : 0 ≤ sqp (c-u) - sqp (c-v) ∧
      sqp (c-u) - sqp (c-v) ≤ 2*3*(v-u) := by
    have h := inc_range (u := c-v) (sub_nonneg.mpr hv) (by norm_num : (0:ℝ) ≤ 3) (by linarith)
    rwa [inc,show c-v+(v-u)=c-u by ring] at h
  rw [abs_le]
  unfold F
  constructor <;> linarith [H 1 (by norm_num),H 2 (by norm_num),H 3 le_rfl]

lemma mixed_sqp {a b u v c : ℝ} (hb : 0 ≤ b) (ha : b ≤ a)
    (hu : 0 ≤ u) (hv : u ≤ v) (hc : c ≤ 3) :
    |(sqp (c-a*u) - sqp (c-b*u)) - (sqp (c-a*v) - sqp (c-b*v))| ≤
      (6+2*v*b)*(a-b)*(v-u) := by
  have h := inc_lip (u := c-a*v) (v := c-b*v) (mul_nonneg hb (sub_nonneg.mpr hv))
  have h' := inc_range (u := c-a*v+b*(v-u)) (mul_nonneg (sub_nonneg.mpr ha)
    (sub_nonneg.mpr hv)) (by norm_num : (0:ℝ) ≤ 3) (by nlinarith)
  rw [inc, show c-a*v+b*(v-u)+(a-b)*(v-u)=c-a*u by ring] at h'
  rw [inc,inc,show c-b*v+b*(v-u)=c-b*u by ring,
    show c-a*v-(c-b*v) = -((a-b)*v) by ring, abs_neg,
    abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ha) (hu.trans hv)),abs_le] at h
  rw [abs_le]
  constructor <;> linarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hv)]

lemma mixed {a b u v : ℝ} (hb : 0 ≤ b) (ha : b ≤ a)
    (hu : 0 ≤ u) (hv : u ≤ v) (h : v*b ≤ 6) :
    |(F (a*u) - F (b*u)) - (F (a*v) - F (b*v))| ≤ 18*(a-b)*(v-u) := by
  have H := fun c (hc : c ≤ 3) => abs_le.mp (mixed_sqp hb ha hu hv hc)
  have he : (6+2*v*b)*(a-b)*(v-u) ≤ 18*(a-b)*(v-u) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (sub_nonneg.mpr ha)) (sub_nonneg.mpr hv)
  rw [abs_le]
  unfold F
  constructor <;> linarith only [he,H 1 (by norm_num),H 2 (by norm_num),H 3 le_rfl]

def W (D d m : ℝ) := 1/2 + F (d/D) - F (1/(d*D)*m)
def wt (D d m : ℝ) := W D d m - W D (d+1) m

lemma W_left {D d m : ℝ} (hD : 0 < D) (hd : 0 < d) (hl : d ≤ D) (hm : 3*D^2 ≤ m) :
    W D d m = 1 := by
  have h : 3 ≤ 1/(d*D)*m := by field_simp; nlinarith
  rw [W,F_left ((div_le_one hD).mpr hl),F_right h]
  norm_num

lemma W_right {D d m : ℝ} (hD : 0 < D) (hl : 6*D ≤ d) (hm : m ≤ 6*D^2) :
    W D d m = 0 := by
  have hd : 0 < d := by linarith
  have h : 1/(d*D)*m ≤ 1 := by field_simp; nlinarith
  rw [W,F_left h,F_right ((le_div_iff₀ hD).mpr (by linarith))]
  ring

lemma W_flip {D d e : ℝ} (hD : 0 < D) (hd : 0 < d) (he : 0 < e) :
    W D d (d*e) + W D e (d*e) = 1 := by
  rw [W,W,show 1/(d*D)*(d*e)=e/D by field_simp,show 1/(e*D)*(d*e)=d/D by field_simp]
  ring

lemma slopes {D d : ℝ} (hD : 0 < D) (hd : D ≤ d) :
    0 ≤ 1/((d+1)*D) ∧ 1/((d+1)*D) ≤ 1/(d*D) ∧
    1/(d*D) ≤ 1/D^2 ∧ 1/(d*D) - 1/((d+1)*D) ≤ 1/D^3 := by
  have hd' := hD.trans_le hd
  refine ⟨by positivity,by gcongr; linarith,?_,?_⟩
  · rw [sq]; gcongr
  · rw [show 1/(d*D) - 1/((d+1)*D) = 1/(d*(d+1)*D) by field_simp; ring,
      pow_succ,sq]
    gcongr
    linarith

lemma wt_diff {D d u v : ℝ} (hD : 0 < D) (hd : D ≤ d)
    (hu : 0 ≤ u) (hv : u ≤ v) (h : v ≤ 6*D^2) :
    |wt D d v - wt D d u| ≤ 18*(1/D^3)*(v-u) := by
  obtain ⟨hb,ha,hc,he⟩ := slopes hD hd
  have hj : v*(1/((d+1)*D)) ≤ 6 := by
    apply (mul_le_mul h (ha.trans hc) hb (by positivity)).trans
    field_simp; exact le_rfl
  have hi := mixed hb ha hu hv hj
  simp only [wt,W]
  convert hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 18)) (sub_nonneg.mpr hv)) using 1
  all_goals first | rfl | (congr 1 <;> ring)

lemma wt_abs {D d m : ℝ} (hD : 0 < D) (hd : D ≤ d)
    (hm : 0 ≤ m) (h : m ≤ 6*D^2) : |wt D d m| ≤ 42/D := by
  obtain ⟨hb,ha,_,he⟩ := slopes hD hd
  have hd' := hD.trans_le hd
  have h₁ := abs_le.mp (F_lip (by positivity : 0 ≤ d/D)
    (by gcongr;linarith : d/D ≤ (d+1)/D))
  have h₂ := abs_le.mp (F_lip (mul_nonneg hb hm) (mul_le_mul_of_nonneg_right ha hm))
  have h₃ := mul_le_mul he h hm (by positivity)
  rw [show 1/D^3*(6*D^2)=6/D by field_simp] at h₃
  rw [wt,W,W,abs_le]
  simp only [div_eq_mul_inv] at *
  constructor <;> linarith
end
end A270706.Smooth
