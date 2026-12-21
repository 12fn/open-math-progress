import Core
noncomputable section
namespace Plasma
open Set

def q (u : ℝ) := u^4-150*u^3+4980*u^2-48384*u+73440
def g (u : ℝ) := u^2+78*u-1404

structure Brackets where
  w : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  e : ℝ
  hw : w ∈ Ioo 1 2
  ha : a ∈ Ioo 14 15
  hb : b ∈ Ioo 26 27
  hc : c ∈ Ioo 107 108
  he : e ∈ Ioo 15 16
  qw : q w = 0
  qa : q a = 0
  qb : q b = 0
  qc : q c = 0
  ge : g e = 0

theorem brackets : Nonempty Brackets := by
  have h : Continuous q := by unfold q; fun_prop
  have i : Continuous g := by unfold g; fun_prop
  obtain ⟨w,hw,qw⟩ := intermediate_value_Ioo' (a:=1) (b:=2) (by norm_num)
    h.continuousOn (show 0 ∈ Ioo (q 2) (q 1) by norm_num [q])
  obtain ⟨a,ha,qa⟩ := intermediate_value_Ioo (a:=14) (b:=15) (by norm_num)
    h.continuousOn (show 0 ∈ Ioo (q 14) (q 15) by norm_num [q])
  obtain ⟨b,hb,qb⟩ := intermediate_value_Ioo' (a:=26) (b:=27) (by norm_num)
    h.continuousOn (show 0 ∈ Ioo (q 27) (q 26) by norm_num [q])
  obtain ⟨c,hc,qc⟩ := intermediate_value_Ioo (a:=107) (b:=108) (by norm_num)
    h.continuousOn (show 0 ∈ Ioo (q 107) (q 108) by norm_num [q])
  obtain ⟨e,he,ge⟩ := intermediate_value_Ioo (a:=15) (b:=16) (by norm_num)
    i.continuousOn (show 0 ∈ Ioo (g 15) (g 16) by norm_num [g])
  exact ⟨w,a,b,c,e,hw,ha,hb,hc,he,qw,qa,qb,qc,ge⟩

lemma factor (B : Brackets) (z : ℝ) : q z = (z-B.w)*(z-B.a)*(z-B.b)*(z-B.c) := by
  obtain ⟨w,a,b,c,e,hw,ha,hb,hc,_,qw,qa,qb,qc,_⟩ := B
  simp only [mem_Ioo] at hw ha hb hc
  let f (t : ℝ) := t^3+(w-150)*t^2+(w^2-150*w+4980)*t+(w^3-150*w^2+4980*w-48384)
  have f1 (t : ℝ) : q t = (t-w)*f t := by
    unfold f q; unfold q at qw; linear_combination qw
  rw [f1] at qa qb qc
  have fa := (mul_eq_zero.mp qa).resolve_left (by linarith)
  have fb := (mul_eq_zero.mp qb).resolve_left (by linarith)
  have fc := (mul_eq_zero.mp qc).resolve_left (by linarith)
  let j (t : ℝ) := t^2+(a+w-150)*t+(a^2+(w-150)*a+w^2-150*w+4980)
  have f2 (t : ℝ) : f t = (t-a)*j t := by
    unfold f j; unfold f at fa; linear_combination fa
  rw [f2] at fb fc
  have jb := (mul_eq_zero.mp fb).resolve_left (by linarith)
  have jc := (mul_eq_zero.mp fc).resolve_left (by linarith)
  have f3 (t : ℝ) : j t = (t-b)*(t+b+a+w-150) := by
    unfold j; unfold j at jb; linear_combination jb
  rw [f3] at jc
  have d := (mul_eq_zero.mp jc).resolve_left (by linarith)
  rw [f1, f2, f3, show z+b+a+w-150=z-c by linarith]
  dsimp; ring

lemma axisY (u : ℝ) : K u (u^2) = u^2*((u-39)^2+39)*g u := by unfold K g; ring
lemma axisX (u : ℝ) : K u (L u) = (u+12)*(u+30)*q u := by unfold K L q; ring

lemma sep (u : ℝ) (hu : 10 ≤ u) : K u (10*u) < 0 := by
  have h : K u (10*u) = -u*(93224*u^2-2661360*u+21902400) := by unfold K; ring
  rw [h]
  apply mul_neg_of_neg_of_pos (by linarith)
  nlinarith [sq_nonneg (93224*u-1330680)]

lemma ytest (B : Brackets) {u : ℝ} (hu : 10 ≤ u) : 0 ≤ K u (u^2) ↔ B.e ≤ u := by
  have he := B.ge
  have ee := B.he.1
  have h : g u = (u+B.e+78)*(u-B.e) := by unfold g at *; linear_combination he
  have up : 0 < u := by linarith
  rw [axisY, h, mul_nonneg_iff_of_pos_left (by positivity),
    mul_nonneg_iff_of_pos_left (by linarith : 0 < u+B.e+78), sub_nonneg]

lemma xtest1 (B : Brackets) {u : ℝ} (hu : 10 ≤ u) (hh : u ≤ 36) :
    0 ≤ K u (L u) ↔ u ∈ Icc B.a B.b := by
  have hw := B.hw.2
  have ha := B.ha.2
  have hb := B.hb.1
  have hc := B.hc.1
  have up : 0 < u := by linarith
  rw [axisX, factor, mul_nonneg_iff_of_pos_left (by positivity)]
  rw [show (u-B.w)*(u-B.a)*(u-B.b)*(u-B.c) =
      ((u-B.w)*(B.c-u))*((u-B.a)*(B.b-u)) by ring,
      mul_nonneg_iff_of_pos_left (mul_pos (by linarith : 0 < u-B.w) (by linarith : 0 < B.c-u))]
  constructor
  · intro h
    rcases mul_nonneg_iff.mp h with h|h
    · exact ⟨by linarith,by linarith⟩
    · exfalso; linarith
  · rintro ⟨l,r⟩; exact mul_nonneg (by linarith) (by linarith)

lemma xtest2 (B : Brackets) {u : ℝ} (hu : 36 ≤ u) :
    K u (L u) ≤ 0 ↔ u ≤ B.c := by
  have hw := B.hw.2
  have ha := B.ha.2
  have hb := B.hb.2
  have up : 0 < u := by linarith
  rw [← neg_nonneg, axisX, factor B, ← mul_neg, mul_nonneg_iff_of_pos_left (by positivity),
    ← mul_neg, mul_nonneg_iff_of_pos_left (show 0 < (u-B.w)*(u-B.a)*(u-B.b) from
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)), neg_nonneg, sub_nonpos]

-- Sign relative to a known root on the same side of the separator.
def H (u z t : ℝ) := t^2+t*z+z^2+5928*(t+z)-11856*u^2+206856*u-2190240
lemma slope {u z : ℝ} (hz : K u z=0) (t : ℝ) : K u t = (t-z)*H u z t := by
  unfold K H; unfold K at hz; linear_combination hz

lemma monoH {u z t r : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t) (h : t ≤ r) :
    H u z t ≤ H u z r := by
  unfold H
  nlinarith [mul_le_mul_of_nonneg_right h hz]

lemma lowSign {u z t : ℝ} (hu : 10 ≤ u) (hz : K u z=0) (hp : 0 ≤ z)
    (hs : z ≤ 10*u) (ht : 0 ≤ t) (hd : t ≤ 10*u) : H u z t < 0 := by
  have h := sep u hu
  rw [slope hz] at h
  exact lt_of_le_of_lt (monoH hp ht hd)
    (lt_of_not_ge fun he => h.not_ge (mul_nonneg (by linarith) he))

lemma highSign {u z t : ℝ} (hu : 10 ≤ u) (hz : K u z=0) (hp : 0 ≤ z)
    (hs : 10*u ≤ z) (hd : 10*u ≤ t) : 0 < H u z t := by
  have h := sep u hu
  rw [slope hz] at h
  exact lt_of_lt_of_le (lt_of_not_ge fun he => h.not_ge (mul_nonneg_of_nonpos_of_nonpos
    (by linarith) he)) (monoH hp (by linarith) hd)

lemma sameRoot {u z t k : ℝ} (hu : 10 ≤ u) (hk : k^2=1)
    (hz : K u z=0) (ht : K u t=0) (hp : 0 ≤ z) (hq : 0 ≤ t)
    (hs : 0 ≤ k*(10*u-z)) (hd : 0 ≤ k*(10*u-t)) : t=z := by
  rw [slope hz] at ht
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp ht).resolve_right
  rcases sq_eq_one_iff.mp hk with rfl|rfl
  · exact (lowSign hu hz hp (by linarith) hq (by linarith)).ne
  · exact (highSign hu hz hp (by linarith) (by linarith)).ne'

end Plasma
