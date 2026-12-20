import Geometry

namespace Packing
noncomputable section

def span3 (x y : ℝ) := (|x|+|y|+|x+y|)/2

lemma span_aux (x y : ℝ) :
    |x| ≤ span3 x y ∧ |y| ≤ span3 x y ∧ |x+y| ≤ span3 x y := by
  have hx := abs_sub (x+y) y
  have hy := abs_sub (x+y) x
  rw [add_sub_cancel_right] at hx
  rw [add_sub_cancel_left] at hy
  unfold span3
  exact ⟨by linarith, by linarith, by linarith [abs_add_le x y]⟩

-- The three ordinates 0,y,-t fit into an interval of length Y.
lemma center_aux (y t : ℝ) :
    ∃ m : ℝ, |m| ≤ span3 y t/2 ∧ |y-m| ≤ span3 y t/2 ∧ |t+m| ≤ span3 y t/2 := by
  obtain ⟨hy, ht, hyt⟩ := span_aux y t
  rw [abs_le] at hy ht hyt
  refine ⟨max 0 (max y (-t)) - span3 y t/2, ?_⟩
  simp only [abs_le]
  rcases max_choice 0 (max y (-t)) with h|h
  · have hy' := le_trans (le_max_left y (-t)) (le_max_right 0 _)
    have ht' := le_trans (le_max_right y (-t)) (le_max_right 0 _)
    rw [h] at *
    (repeat' apply And.intro) <;> linarith
  · have hp := le_max_left (0:ℝ) (max y (-t))
    have hy' := le_max_left y (-t)
    have ht' := le_max_right y (-t)
    rw [h] at *
    rcases max_choice y (-t) with e|e <;> simp only [e] at hp hy' ht' ⊢ <;> (repeat' apply And.intro) <;> linarith

lemma box_area (x y z t : ℝ) :
    |x*t-y*z| ≤ span3 x z * span3 y t := by
  obtain ⟨m,hm,hy,ht⟩ := center_aux y t
  have aux (u v : ℝ) (hv : |v| ≤ span3 y t/2) : |u*v| ≤ |u| *(span3 y t/2) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
  rw [show x*t-y*z = x*(t+m)-z*(y-m)-(x+z)*m by ring]
  apply (abs_sub _ _).trans
  have he : span3 x z * span3 y t = (|x|+|z|+|x+z|)*(span3 y t/2) := by
    unfold span3; ring
  rw [he]
  linarith [abs_sub (x*(t+m)) (z*(y-m)), aux x _ ht, aux z _ hy, aux (x+z) _ hm]

lemma box_sq (a b : Pt) :
    4*(N a + 2*|det a b|) ≤ (L a + L b + L (a+b))^2 := by
  let X := span3 a.1 b.1
  let Y := span3 a.2 b.2
  have hx : a.1^2 ≤ X^2 := sq_le_sq.mpr ((span_aux a.1 b.1).1.trans (le_abs_self _))
  have hy : a.2^2 ≤ Y^2 := sq_le_sq.mpr ((span_aux a.2 b.2).1.trans (le_abs_self _))
  have hbox : |det a b| ≤ X*Y := box_area _ _ _ _
  have he : L a + L b + L (a+b) = 2*(X+Y) := by
    simp only [L,Prod.fst_add,Prod.snd_add,X,Y,span3]
    ring
  rw [he]
  unfold N
  linarith

lemma Lsmul (a : Pt) {x : ℝ} (hx : 0 ≤ x) : L (x • a) = x*L a := by
  simp only [L,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_nonneg hx]
  ring

lemma Lneg (a : Pt) : L (-a) = L a := by simp [L]

lemma Ladd (a b : Pt) : L (a+b) ≤ L a + L b := by
  simp only [L,Prod.fst_add,Prod.snd_add]
  linarith [abs_add_le a.1 b.1, abs_add_le a.2 b.2]

lemma Lpos (a : Pt) : 0 ≤ L a := add_nonneg (abs_nonneg _) (abs_nonneg _)

lemma Lbound {a : Pt} (h : N a = 1) : L a ≤ 3/2 := by
  apply le_of_sq_le_sq _ (by norm_num)
  unfold L
  unfold N at h
  have ht := sq_nonneg (|a.1|-|a.2|)
  have ha := sq_abs a.1
  have hb := sq_abs a.2
  linarith

def fee (a b : Pt) (x : ℝ) := L a + x*L b + L (a + x • b)

variable {a b c : Pt} {x y : ℝ}

lemma fee_near (h : Triple a b c) (hx : 0 ≤ x) (hx' : x ≤ 1/2) (hy : x ≤ y) :
    2+7/5*x ≤ fee a b y := by
  have hy' := hx.trans hy
  have hsq := box_sq a (y • b)
  have hd : det a (y • b) = y * det a b := by
    simp only [det,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [hd, abs_mul, abs_of_nonneg hy', h.area, h.ha, Lsmul _ hy'] at hsq
  unfold fee
  apply le_of_sq_le_sq _ (add_nonneg (add_nonneg (Lpos _) (mul_nonneg hy' (Lpos _))) (Lpos _))
  linarith [mul_nonneg hx (sub_nonneg.mpr hx'), mul_nonneg hx (sub_nonneg.mpr rlo.le),
    mul_nonneg (sub_nonneg.mpr hy) rpos.le]

lemma fee_far (h : Triple a b c) (hx : 0 ≤ x) : 2+r-3*x ≤ fee a b (1-x) := by
  have hh := Ladd (a+(1-x) • b) (x • b)
  rw [add_assoc, ← add_smul, sub_add_cancel, one_smul, eq_neg_of_add_eq_zero_left h.zero,
    Lneg,Lsmul _ hx] at hh
  unfold fee
  linarith [cap h, mul_le_mul_of_nonneg_left (Lbound h.hb) hx]

/-- The two lengths must be q and q² if the candidate is reached. -/
lemma sharp {s t A B : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hsq : s ≤ q)
    (hx : 0 ≤ x) (ha : 2+7/5*x ≤ A) (hb : 2+7/5*x ≤ B) (hc : 2+r-3*x ≤ B)
    (h : s*A + t*B ≤ r) (hbig : q + q^2 ≤ s+t) :
    x = 0 ∧ s = q ∧ t = q^2 := by
  have htq : q^2 ≤ t := by linarith
  have hp : 0 ≤ (t-q^2)*(B-(2+7/5*x)) :=
    mul_nonneg (sub_nonneg.mpr htq) (sub_nonneg.mpr hb)
  have hp' : 0 ≤ (s+t-q^2-q)*(2+7/5*x) :=
    mul_nonneg (by linarith) (by linarith)
  have hq : 2*q + q^2*(2+r) = r := by
    linear_combination (q+1)*qr
  have he : (7/5-3*q)*q*x ≤ 0 := by
    linarith [mul_le_mul_of_nonneg_left ha hs, mul_le_mul_of_nonneg_left hc (sq_nonneg q)]
  have hx0 : x = 0 := by
    by_contra hne
    exact (not_lt.mpr he) (mul_pos (mul_pos (by linarith [qsmall]) qpos)
      (lt_of_le_of_ne hx (Ne.symm hne)))
  subst x
  have hcost : 2*s + (2+r)*t ≤ r := by
    linarith [mul_le_mul_of_nonneg_left ha hs, mul_le_mul_of_nonneg_left hc ht]
  have et : t = q^2 := by
    by_contra hn
    have ht' := lt_of_le_of_ne htq (Ne.symm hn)
    linarith [mul_lt_mul_of_pos_left ht' rpos]
  exact ⟨rfl, by linarith, et⟩
