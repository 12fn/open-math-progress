import R2
open Real
namespace HeightSwitch.Endpoints
noncomputable section

/-- Bounds for two evaluations at distance of order x. -/
structure Cap (a x : ℝ) (c e d : ℕ) (u v : ℝ) : Prop where
  ha : 1 ≤ a
  hx : 0 ≤ x
  left : |u| ≤ c*a^d
  right : |v| ≤ c*a^d
  diff : |u-v| ≤ e*a^d*x

namespace Cap
variable {a x u v w y : ℝ} {c e d p q r : ℕ}

lemma same (ha : 1 ≤ a) (hx : 0 ≤ x) (h : |u| ≤ c*a^d) : Cap a x c c d u u := by
  have : 0 < a := by linarith
  exact ⟨ha,hx,h,h,by rw [sub_self, abs_zero]; positivity⟩

lemma whole (ha : 1 ≤ a) (hx : 0 ≤ x) (n : ℕ) : Cap a x n n 0 n n :=
  same ha hx (by simp)

lemma enlarge (h : Cap a x c e d u v) (hc : c ≤ p) (he : e ≤ q) (hd : d ≤ r) :
    Cap a x p q r u v := by
  have ha := h.ha
  have hx := h.hx
  have : 0 < a := by linarith
  have hp := pow_le_pow_right₀ ha hd
  exact ⟨ha,hx,h.left.trans (by gcongr),h.right.trans (by gcongr),h.diff.trans (by gcongr)⟩

lemma neg (h : Cap a x c e d u v) : Cap a x c e d (-u) (-v) := by
  refine ⟨h.ha,h.hx,by rw [abs_neg]; exact h.left,by rw [abs_neg]; exact h.right,?_⟩
  rw [show -u - -v = -(u-v) by ring, abs_neg]
  exact h.diff

lemma add (h : Cap a x c e d u v) (g : Cap a x p q r w y) :
    Cap a x (c+p) (e+q) (max d r) (u+w) (v+y) := by
  have H := h.enlarge le_rfl le_rfl (le_max_left d r)
  have G := g.enlarge le_rfl le_rfl (le_max_right d r)
  refine ⟨h.ha,h.hx,?_,?_,?_⟩
  · rw [Nat.cast_add,add_mul]
    exact (abs_add_le _ _).trans (add_le_add H.left G.left)
  · rw [Nat.cast_add,add_mul]
    exact (abs_add_le _ _).trans (add_le_add H.right G.right)
  · rw [Nat.cast_add,add_mul,add_mul,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add H.diff G.diff)

lemma sub (h : Cap a x c e d u v) (g : Cap a x p q r w y) :
    Cap a x (c+p) (e+q) (max d r) (u-w) (v-y) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

lemma mul (h : Cap a x c e d u v) (g : Cap a x p q r w y) :
    Cap a x (c*p) (e*p+c*q) (d+r) (u*w) (v*y) := by
  have ha : 0 < a := by linarith [h.ha]
  have hx := h.hx
  refine ⟨h.ha,h.hx,?_,?_,?_⟩
  · rw [abs_mul,Nat.cast_mul,pow_add,mul_mul_mul_comm]
    exact mul_le_mul h.left g.left (abs_nonneg _) (by positivity)
  · rw [abs_mul,Nat.cast_mul,pow_add,mul_mul_mul_comm]
    exact mul_le_mul h.right g.right (abs_nonneg _) (by positivity)
  · rw [show u*w-v*y = (u-v)*w+v*(w-y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul h.diff g.left (abs_nonneg _) (by positivity))
      (mul_le_mul h.right g.diff (abs_nonneg _) (by positivity))).trans ?_
    push_cast
    rw [pow_add]
    exact le_of_eq (by ring)

lemma div (h : Cap a x c e d u v) (n : ℕ) (hn : 1 ≤ n) :
    Cap a x c e d (u/n) (v/n) := by
  have he (t : ℝ) : |t/n| ≤ |t| := by
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    exact div_le_self (abs_nonneg _) (by exact_mod_cast hn)
  exact ⟨h.ha,h.hx,(he _).trans h.left,(he _).trans h.right,
    by rw [← sub_div]; exact (he _).trans h.diff⟩
end Cap
end
end HeightSwitch.Endpoints
