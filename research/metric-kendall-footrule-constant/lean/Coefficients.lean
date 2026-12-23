import Bound
import Mathlib.Analysis.Real.Sqrt
noncomputable section
namespace InversionBound

def p : ℝ := (Real.sqrt 2-1)/2
def limit : ℝ := (1-p)/p
def coef (a q : ℝ) := 1+(1+p)*a+(1-p)*q-p*q^2

lemma root : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma pp : 0 < p := by unfold p; nlinarith [root,Real.sqrt_nonneg 2]
lemma small : p ≤ 1/2 := by unfold p; nlinarith [root]
lemma limpos : 0 ≤ limit := div_nonneg (by linarith [small]) pp.le
lemma limval : p*limit = 1-p := by
  unfold limit
  field_simp [pp.ne']

lemma scalarOne (a w Q D F : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1)
    (w0 : 0 ≤ w) (wa : w ≤ a) (Q0 : 0 ≤ Q)
    (hD : D ≤ max (1+p*a-p*Q) 0)
    (hF : F ≤ w*(1+p*(a-w)-p*Q)) :
    (1+Q)*D+F ≤ coef a (min Q limit) := by
  let q := min Q limit
  have q0 : 0 ≤ q := le_min Q0 limpos
  have qm : p*q ≤ 1-p := (mul_le_mul_of_nonneg_left (min_le_right _ _) pp.le).trans_eq limval
  have hq : q ≤ Q := min_le_left _ _
  have pa := mul_le_mul_of_nonneg_left a1 pp.le
  change _ ≤ coef a q
  unfold coef
  by_cases hs : 1+p*a-p*Q ≤ 0
  · rw [max_eq_right hs] at hD
    linarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1+Q by linarith) hD,
      hF, mul_nonpos_of_nonneg_of_nonpos w0 hs, mul_nonneg pp.le (sq_nonneg w),
      mul_nonneg q0 (sub_nonneg.mpr qm),mul_nonneg pp.le a0,a0]
  rw [max_eq_left (le_of_not_ge hs)] at hD
  have hr : (1+Q+w)*(1+p*a-p*Q) ≤ (1+q+w)*(1+p*a-p*q) := by
    rcases le_total Q limit with hi|hi
    · dsimp [q]
      rw [min_eq_left hi]
    · have eq : p*q = 1-p := by dsimp [q]; rw [min_eq_right hi,limval]
      have hh := mul_le_mul_of_nonneg_left hq pp.le
      linarith only [mul_nonneg (sub_nonneg.2 hq)
        (show 0 ≤ p*(Q+q)+p*w-1+p-p*a by linarith [mul_nonneg pp.le w0,small])]
  have hw := mul_nonneg (sub_nonneg.2 wa)
    (show 0 ≤ 1-p*q-p*w by linarith [mul_le_mul_of_nonneg_left wa pp.le])
  linarith only [hr,hw,hF,mul_le_mul_of_nonneg_left hD
    (show 0 ≤ 1+Q by linarith)]


lemma opt (q : ℝ) (qn : 0 ≤ q) :
    (1+p)*(1/(1+q)) + (1-p)*q - p*q^2 ≤ 1+p := by
  apply le_of_mul_le_mul_right _ (show 0 < 1+q by positivity)
  rw [sub_mul,add_mul,mul_assoc,one_div_mul_cancel (by positivity)]
  have id : 1-2*p = 2*p*Real.sqrt 2 := by unfold p; nlinarith [root]
  have sq := sq_nonneg (q-Real.sqrt 2)
  rw [sub_sq,root] at sq
  linarith only [mul_nonneg (mul_nonneg pp.le qn) sq,congrArg (fun x : ℝ => x*q^2) id]

lemma scalarTwo (a b q r : ℝ) (qn : 0 ≤ q) (rn : 0 ≤ r)
    (hh : a+b ≤ 1/(1+q)+1/(1+r)) :
    coef a q + coef b r ≤ 4+2*p := by
  unfold coef
  linarith only [opt q qn,opt r rn, mul_le_mul_of_nonneg_left hh (show 0 ≤ 1+p by linarith [pp])]

lemma incidence (a b X Z Y W q r : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ba : b ≤ a) (ax : a ≤ X)
    (x0 : 0 < X) (_z0 : 0 < Z) (y0 : 0 ≤ Y) (q0 : 0 ≤ q) (r0 : 0 ≤ r)
    (ay : a + Y ≤ Z) (bw : b + W ≤ X)
    (qi : a*q ≤ Y) (ri : a*(a+Y)*r ≤ a*W + (X-a)*Y) :
    a/X + b/Z ≤ 1/(1+q)+1/(1+r) := by
  rcases ha.eq_or_lt with he|hp
  · have he' : b = 0 := by linarith
    rw [← he,he',zero_div,zero_div,zero_add]
    positivity
  have hs : 0 < a+Y := by positivity
  have h1 : a/(a+Y) ≤ 1/(1+q) := (div_le_div_iff₀ hs (by positivity)).2 (by linarith)
  have h2 : b/Z ≤ b/(a+Y) := div_le_div_of_nonneg_left hb hs ay
  have h3 : a/X ≤ 1/(1+r) + (a-b)/(a+Y) := by
    rw [div_add_div _ _ (by positivity) hs.ne',div_le_div_iff₀ x0 (by positivity)]
    linarith only [ri,mul_le_mul_of_nonneg_left bw ha,
      mul_nonneg (sub_nonneg.2 ba) (show 0 ≤ X*(1+r)-a by
        linarith [mul_nonneg x0.le r0])]
  rw [sub_div] at h3
  linarith only [h1,h2,h3]

end InversionBound
