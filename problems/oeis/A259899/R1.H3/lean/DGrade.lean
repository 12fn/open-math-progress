import DReturn
open Real
namespace HeightSwitch.Uniform
noncomputable section
open _root_.HeightSwitch.Bounds

structure Grade (B x : ℝ) (p : ℕ) (u v : ℝ) : Prop where
  base : 32 ≤ B
  pos : 0 ≤ x
  left : 2*|u| ≤ B^p
  right : 2*|v| ≤ B^p
  gap : |u-v| ≤ x*B^p

namespace Grade
variable {B x a b c d : ℝ} {p q : ℕ}

lemma fixed (hb : 32 ≤ B) (hx : 0 ≤ x) (ha : 2*|a| ≤ B^p) : Grade B x p a a := by
  have : 0 ≤ B := by linarith
  exact ⟨hb,hx,ha,ha,by simp only [sub_self,abs_zero]; positivity⟩

lemma whole (hb : 32 ≤ B) (hx : 0 ≤ x) (n : ℕ) (hn : n ≤ 14) :
    Grade B x 1 (n:ℝ) n := by
  refine fixed hb hx ?_
  rw [pow_one,abs_of_nonneg (by positivity : (0:ℝ) ≤ n)]
  linarith only [hb,show (n:ℝ) ≤ 14 by exact_mod_cast hn]

lemma neg (h : Grade B x p a b) : Grade B x p (-a) (-b) := by
  refine ⟨h.base,h.pos,by simpa using h.left, by simpa using h.right,?_⟩
  rw [neg_sub_neg,abs_sub_comm]
  exact h.gap

lemma div (h : Grade B x p a b) (n : ℕ) (hn : 0 < n) : Grade B x p (fdiv a n) (fdiv b n) := by
  have ht : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h' (u : ℝ) : |u/n| ≤ |u| := by
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    exact div_le_self (abs_nonneg _) ht
  unfold fdiv
  exact ⟨h.base,h.pos,by linarith only [h.left,h' a],by linarith only [h.right,h' b],
    by rw [← sub_div]; exact (h' _).trans h.gap⟩

lemma add (h : Grade B x p a b) (g : Grade B x q c d) : Grade B x (max p q+1) (a+c) (b+d) := by
  have hb : 1 ≤ B := by linarith only [h.base]
  have hs : B^p + B^q ≤ B^(max p q+1) := by
    rw [pow_succ]
    linarith only [pow_le_pow_right₀ hb (le_max_left p q),pow_le_pow_right₀ hb (le_max_right p q),
      mul_le_mul_of_nonneg_left (show 2 ≤ B by linarith only [h.base]) (one_le_pow₀ (n := max p q) hb |>.trans' zero_le_one)]
  refine ⟨h.base,h.pos,?_,?_,?_⟩
  · linarith only [h.left,g.left,hs,abs_add_le a c]
  · linarith only [h.right,g.right,hs,abs_add_le b d]
  · rw [show a+c-(b+d)=(a-b)+(c-d) by ring]
    linarith only [h.gap,g.gap,abs_add_le (a-b) (c-d),mul_le_mul_of_nonneg_left hs h.pos]

lemma sub (h : Grade B x p a b) (g : Grade B x q c d) : Grade B x (max p q+1) (a-c) (b-d) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

lemma mul (h : Grade B x p a b) (g : Grade B x q c d) : Grade B x (p+q) (a*c) (b*d) := by
  have hb : 0 ≤ B := by linarith only [h.base]
  have hx := h.pos
  refine ⟨h.base,h.pos,?_,?_,?_⟩
  · rw [pow_add,abs_mul]
    linarith only [mul_le_mul h.left g.left (by positivity) (by positivity),
      mul_nonneg (abs_nonneg a) (abs_nonneg c)]
  · rw [pow_add,abs_mul]
    linarith only [mul_le_mul h.right g.right (by positivity) (by positivity),
      mul_nonneg (abs_nonneg b) (abs_nonneg d)]
  · rw [pow_add,show a*c-b*d=a*(c-d)+(a-b)*d by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul h.left g.gap (abs_nonneg _) (by positivity),
      mul_le_mul h.gap g.right (by positivity) (by positivity)]

end Grade

end
end HeightSwitch.Uniform
