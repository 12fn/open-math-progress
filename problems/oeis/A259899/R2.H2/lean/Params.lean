import PT
namespace HeightSwitch.Endpoints
open Real Bounds
noncomputable section

def limitR (s w a r : ℝ) :=
  (compute Nat.cast fdiv (a^2*s) (a^2*w+r^2) (4*(a^2*s)*r^2) (4*(a^2*w)*r^2)
    0 0 0 0 0).2.2

lemma parameters {s a r w w' x e i j k : ℝ}
    (hs : 2 ≤ s) (hs' : s ≤ 3) (ha : 1 ≤ a) (hr : |r| ≤ a)
    (hw : |w| ≤ 8) (hw' : |w-w'| ≤ x) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (he : |e| ≤ 100*a^8) (hi : |i| ≤ 3) (hj : |j| ≤ 3) (hk : |k| ≤ 3) :
    let t := compute Nat.cast fdiv (a^2*s) (a^2*w+r^2) (4*(a^2*s)*r^2)
      (4*(a^2*w)*r^2) x e i j k
    |t.1| ≤ 10^9*a^12*x ∧ |t.2.1| ≤ 10^9*a^12*x ∧
    |limitR s w' a r| ≤ 10^37*a^64 ∧ |t.2.2 - limitR s w' a r| ≤ 10^39*a^64*x := by
  have ha' : 0 < a := by linarith
  have hr' : r^2 ≤ a^2 := by simpa using pow_le_pow_left₀ (abs_nonneg r) hr 2
  have hw₁ : |w'| ≤ 9 := by
    rw [abs_le] at hw hw' ⊢
    constructor <;> linarith
  have bnd {u : ℝ} (hu : |u| ≤ 9) : |a^2*u+r^2| ≤ 10*a^2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (sq_nonneg a),abs_of_nonneg (sq_nonneg r)]
    linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg a)]
  have bndT {u v : ℝ} (hu : |u| ≤ v) :
      |4*(a^2*u)*r^2| ≤ 4*v*a^4 := by
    simp only [abs_mul,abs_of_nonneg (sq_nonneg a),abs_of_nonneg (sq_nonneg r),
      abs_of_pos (by norm_num : (0:ℝ)<4)]
    have hv := (abs_nonneg _).trans hu
    calc
      _ ≤ 4*(a^2*v)*a^2 := by gcongr
      _ = _ := by ring
  have hw₂ : |w| ≤ 9 := by linarith
  have hs₂ : |s| ≤ 3 := by rw [abs_le]; constructor <;> linarith
  apply computation
  · apply Cap.same ha hx
    rw [abs_mul,abs_of_nonneg (sq_nonneg a)]
    push_cast
    linarith [mul_le_mul_of_nonneg_left hs₂ (sq_nonneg a)]
  · refine ⟨ha,hx,by simpa using bnd hw₂,by simpa using bnd hw₁,?_⟩
    rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul,abs_of_nonneg (sq_nonneg a)]
    push_cast
    linarith [mul_le_mul_of_nonneg_left hw' (sq_nonneg a), mul_nonneg (sq_nonneg a) hx]
  · apply Cap.same ha hx
    push_cast
    linarith [bndT hs₂]
  · refine ⟨ha,hx,?_,?_,?_⟩
    · push_cast; linarith [bndT hw₂,show 0 ≤ a^4 by positivity]
    · push_cast; linarith [bndT hw₁,show 0 ≤ a^4 by positivity]
    · rw [← sub_mul,← mul_sub,← mul_sub]
      push_cast
      linarith [bndT hw',show 0 ≤ a^4*x by positivity]
  · exact ⟨ha,hx,by simpa [abs_of_nonneg hx] using hx',by simp,by simp [abs_of_nonneg hx]⟩
  · exact Cap.same ha hx (by simpa using he)
  · exact Cap.same ha hx (by simpa using hi)
  · exact Cap.same ha hx (by simpa using hj)
  · exact Cap.same ha hx (by simpa using hk)
