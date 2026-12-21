import Local
open Finset
noncomputable section
namespace Moran
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
def changeH (h : Mat V) (x : State V) (v : V) :=
  ∑ j, h v j * (1 - 2 * bit x j)

lemma changeH_eq (h : Mat V) (diag : ∀ i, h i i = 0) (sym : ∀ i j, h i j = h j i)
    (x : State V) (v u : V) :
    H h (move x v u) - H h x = changeH h x v * (bit x u - bit x v) := by
  rw [dH h diag, ← sum_add_distrib, changeH, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [sym j v]
  unfold X
  ring

lemma change_bound (h : Mat V) (nn : ∀ i j, 0 ≤ h i j) (x : State V) (v : V) :
    |changeH h x v| ≤ ∑ j, h v j := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul,abs_of_nonneg (nn _ _)]
  cases e : x j <;> norm_num [bit,e]

namespace Net
variable {g : Net V} {bd : Bool} {S : ℝ} {h : Mat V} {z : ℝ}

lemma bias_bounds (g : Net V) (bd : Bool) (x : State V) (v : V) :
    0 ≤ g.bias bd x v ∧ g.bias bd x v ≤ 1 := by
  unfold bias
  split
  · simp
  · constructor
    · exact div_nonneg (sum_nonneg fun i _ =>
        mul_nonneg (by positivity) (by unfold bit; split <;> simp)) (by positivity)
    · apply div_le_one_of_le₀ _ (by positivity)
      rw [deg,Nat.cast_sum]
      refine sum_le_sum fun i _ => ?_
      cases e : x i <;> simp [bit,e]

lemma extra_nn (g : Net V) (bd : Bool) (x : State V) (v u : V) :
    0 ≤ g.extra bd 0 x v u * (bit x u - bit x v) := by
  have bp := g.bias_bounds bd x v
  simp only [extra,zero_mul,add_zero,div_one,mul_assoc]
  apply mul_nonneg (by unfold q; positivity)
  cases e : x u <;> cases t : x v <;> simp [bit,e,t] <;> linarith

-- One ordered event, after subtracting the stationary and first-order terms.
lemma event_eq (s L p w y a b q z : ℝ) (dd : 1+s*L ≠ 0) (dp : 1+s*p ≠ 0) :
    z * ((1+s*L) * (q * (1+s*a) / (1+s*p) *
      (w*(a-b)+s/(1+s*L)*(y*(a-b)))) -
      ((1+s*L)*(q*(w*(a-b))) + s*(q*(a-p)*(w*(a-b)) + q*(y*(a-b))))) =
    s^2 * (q*(a-p)*(a-b)) * (z*((L-p)*w+y)) / (1+s*p) := by
  field_simp
  ring

def Robust (g : Net V) (bd : Bool) (S : ℝ) (h : Mat V) (z L : ℝ) :=
  ∀ x v, 0 ≤ z * ((L - g.bias bd x v) * g.w bd S v + changeH h x v)

namespace Cert
variable (c : g.Cert bd S h z)
include c
lemma robust_of_cap {B L : ℝ} (nn : ∀ i j, 0 ≤ h i j)
    (bound : ∀ i, (∑ j, h i j) ≤ B * g.w bd S i)
    (sign : (z = 1 ∧ L = B+1) ∨ (z = -1 ∧ L = -B)) :
    g.Robust bd S h z L := by
  intro x v
  have a := abs_le.mp ((change_bound h nn x v).trans (bound v))
  have p := g.bias_bounds bd x v
  have wn : 0 ≤ g.w bd S v := mul_nonneg c.pos.le (by positivity)
  rcases sign with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · linarith [mul_le_mul_of_nonneg_right p.2 wn]
  · linarith [mul_nonneg p.1 wn]

lemma drift_bound {s L : ℝ} (hs : 0 < s) (hd : 0 < 1+s*L)
    (rob : g.Robust bd S h z L) (x : State V) (m : mixed x) :
    0 < z * drift (g.rate bd s) (g.candidate bd S h (s/(1+s*L))) x := by
  let R₀ : Rates V := fun _ => g.q bd
  let D := 1+s*L
  let W := ∑ i, g.w bd S i
  let P := g.candidate bd S h (s/D)
  have gap :
      0 ≤ z * (D * (W * drift (g.rate bd s) P x) -
        (D * drift R₀ (F (g.w bd S)) x + s * g.slopeDrift bd S h 0 x)) := by
    simp only [slopeDrift,drift,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_nonneg fun v _ => sum_nonneg fun u _ => ?_
    have t : W * (g.rate bd s x v u * (P (move x v u) - P x)) =
        g.rate bd s x v u * (g.w bd S v * (bit x u - bit x v) +
          s/D*(changeH h x v * (bit x u - bit x v))) := by
      rw [mul_left_comm W]
      congr 1
      unfold P candidate
      rw [← sub_div, mul_div_cancel₀ _ c.Wpos.ne']
      rw [← dF, ← changeH_eq h c.diag c.sym]
      ring
    have dp : 0 < 1 + s * g.bias bd x v :=
      add_pos_of_pos_of_nonneg one_pos (mul_nonneg hs.le (g.bias_bounds bd x v).1)
    have pos := g.extra_nn bd x v u
    simp only [extra,zero_mul,add_zero,div_one] at pos
    rw [t,dF,changeH_eq h c.diag c.sym]
    simp only [D,rate,R₀,extra,zero_mul,add_zero,div_one,mul_one]
    rw [event_eq _ _ _ _ _ _ _ _ _ hd.ne' dp.ne']
    exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) pos) (rob x v)) dp.le
  rw [show drift R₀ (F (g.w bd S)) x = 0 from stationary _ _ (balance bd c.valid S) x,
    mul_zero,zero_add,mul_sub,mul_left_comm z D,mul_left_comm z s,
    mul_left_comm z W] at gap
  have pp := lt_of_lt_of_le (mul_pos hs (c.atZero x m)) (sub_nonneg.mp gap)
  exact pos_of_mul_pos_right (pos_of_mul_pos_right pp hd.le) c.Wpos.le

lemma quantitative {s L : ℝ} (hs : 0 < s) (hd : 0 < 1+s*L)
    (rob : g.Robust bd S h z L) :
    z * ((1+s/(1+s*L)*((∑ i, ∑ j, h i j)/(∑ i, g.w bd S i))) / Fintype.card V) ≤
      z * g.rho bd (1+s) := by
  let t := s/(1+s*L)
  have lim (x : State V) : z * g.candidate bd S h t x ≤
      z * fixProb (g.rate bd s) x := by
    apply compareDrift (good bd c.valid hs)
    · intro b
      cases b
      · simp [candidate,F,H,X,bit]
      · simp [candidate,F,H,X,bit,c.Wpos.ne']
    · exact c.drift_bound hs hd rob
  have ev : Avg (g.candidate bd S h t) =
      (1+t*((∑ i, ∑ j, h i j)/(∑ i, g.w bd S i))) / Fintype.card V := by
    unfold Avg candidate
    rw [← sum_div,seeds _ h c.diag,add_div,div_self c.Wpos.ne',mul_div_assoc]
  change z * ((1+t*_)/_) ≤ _
  rw [← ev,rho,add_sub_cancel_left]
  simp only [Avg, ← mul_div_assoc, mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => lim (seed i)) (by positivity)
end Cert
end Net
end Moran
