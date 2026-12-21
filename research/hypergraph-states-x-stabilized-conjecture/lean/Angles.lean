import Transform
noncomputable section
namespace Nine
open Real
set_option maxHeartbeats 900000

lemma mirror (j : ℝ) (a b : ℕ) :
    T (8-j) a b = T j b a := by
  unfold T w
  rw [show ang (8-j) = π/2-ang j by unfold ang; ring,
    show 2*(π/2-ang j)=π-2*ang j by ring, sin_pi_sub, cos_pi_div_two_sub, sin_pi_div_two_sub]
  ring

lemma alt_eq (a b : ℕ) :
    alt a b = (T 1 a b - T 1 b a) - (T 3 a b - T 3 b a) := by
  unfold alt
  rw [show (7:ℝ)=8-1 by norm_num,show (5:ℝ)=8-3 by norm_num,mirror,mirror]
  ring

private lemma facts (j : ℝ) (lo : 1 ≤ j) (hi : j ≤ 3) :
    0 < sin (ang j) ∧ sin (ang j) < cos (ang j) ∧ 0 < w j ∧ w j ≤ w 1 := by
  have hp := pi_pos
  have h1 : 0 < ang 1 := by unfold ang; positivity
  have hj : ang 1 ≤ ang j := by unfold ang; gcongr
  have hu : ang j < π/4 := by unfold ang; nlinarith
  have h := spos (j:=1) (by norm_num) (by norm_num)
  have hh := sin_le_sin_of_le_of_le_pi_div_two (x:=2*ang 1) (y:=2*ang j)
    (by linarith) (by linarith) (by linarith)
  refine ⟨sin_pos_of_pos_of_lt_pi (by linarith) (by linarith), ?_, ?_, ?_⟩
  · rw [← cos_pi_div_two_sub]
    exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  · have h2 := h.trans_le hh
    unfold w; positivity
  · exact one_div_le_one_div_of_le (by positivity) (by gcongr)

private lemma weight : w 1 ≤ 2/3 := by
  have h1 := sqrt_nonneg 2
  have h2 := sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h3 : √2 < 23/16 := by nlinarith
  have h4 := sq_sqrt (show 0 ≤ 2-√2 by linarith)
  have hs : 3/8 < sin (2*ang 1) := by
    rw [show 2*ang 1 = π/8 by unfold ang; ring, sin_pi_div_eight]
    nlinarith [sqrt_nonneg (2-√2)]
  unfold w
  rw [div_le_iff₀ (by linarith)]
  linarith

private lemma diff (j : ℝ) (lo : 1 ≤ j) (hi : j ≤ 3) (a b : ℕ) (h : b ≤ a) :
    T j b a ≤ T j a b := by
  obtain ⟨hs,he,hw,_⟩ := facts j lo hi
  have hc := hs.trans he
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le he.le c)
    (show 0 ≤ w j * cos (ang j)^b * sin (ang j)^b by positivity)
  unfold T
  rw [pow_add,pow_add]
  linarith only [ht]

private lemma term (j : ℝ) (lo : 1 ≤ j) (hi : j ≤ 3)
    (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    0 ≤ T j (2*a) (2*b) ∧
    P (2*(a+b)) * T j (2*a) (2*b) ≤ 1/2 * (P (2*a) * P (2*b)) := by
  obtain ⟨hs,he,hw,hj⟩ := facts j lo hi
  have hc := hs.trans he
  have ht := moment (cos (ang j)^2) (sin (ang j)^2) (by positivity) (by positivity)
    (by rw [add_comm, sin_sq_add_cos_sq]) a b ha hb
  have hp := P_even (a+b)
  unfold T
  constructor
  · positivity
  · rw [pow_mul, pow_mul]
    have hu := mul_le_mul (hj.trans weight) ht (by positivity) (by norm_num)
    linarith only [hu]

theorem interior_bound (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    P (2*(a+b)) * |alt (2*a) (2*b)| ≤ 1/2 * (P (2*a) * P (2*b)) := by
  have hp := P_even (a+b)
  have main (u v : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v) (h : v ≤ u) :
      |alt (2*u) (2*v)| * P (2*(u+v)) ≤ 1/2 * (P (2*u) * P (2*v)) := by
    have aux (j : ℝ) (hj : 1 ≤ j) (hk : j ≤ 3) :
        0 ≤ (T j (2*u) (2*v) - T j (2*v) (2*u)) * P (2*(u+v)) ∧
        (T j (2*u) (2*v) - T j (2*v) (2*u)) * P (2*(u+v)) ≤
          1/2 * (P (2*u) * P (2*v)) := by
      rw [mul_comm]
      exact ⟨mul_nonneg (P_even _).le (sub_nonneg.mpr (diff j hj hk _ _ (by omega))),
        (mul_le_mul_of_nonneg_left (sub_le_self _ (term j hj hk v u hv hu).1)
          (P_even _).le).trans (term j hj hk u v hu hv).2⟩
    obtain ⟨e,f⟩ := aux 1 (by norm_num) (by norm_num)
    obtain ⟨g,i⟩ := aux 3 (by norm_num) (by norm_num)
    rw [alt_eq, ← abs_of_pos (P_even (u+v)), ← abs_mul, sub_mul]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [mul_comm]
  rcases le_total b a with h|h
  · exact main a b ha hb h
  · have ee : alt (2*a) (2*b) = -alt (2*b) (2*a) := by rw [alt_eq,alt_eq]; ring
    rw [ee,abs_neg, Nat.add_comm a b, mul_comm (P (2*a))]
    exact main b a hb ha h

def delta (N : ℕ) := alt N 0
def lam (N : ℕ) := (T 1 N 0 - T 1 0 N) + (T 3 N 0 - T 3 0 N)

theorem delta_bounds (N : ℕ) (hn : N ≠ 0) : 0 < delta N ∧ delta N < lam N := by
  obtain ⟨hs1,he1,hw1,_⟩ := facts 1 (by norm_num) (by norm_num)
  obtain ⟨hs3,he3,hw3,hw⟩ := facts 3 (by norm_num) (by norm_num)
  have hp := pi_pos
  have ht : sin (ang 1) < sin (ang 3) :=
    sin_lt_sin_of_lt_of_le_pi_div_two (by unfold ang; linarith)
      (by unfold ang; linarith) (by unfold ang; linarith)
  have hu : cos (ang 3) < cos (ang 1) :=
    cos_lt_cos_of_nonneg_of_le_pi (by unfold ang; linarith)
      (by unfold ang; linarith) (by unfold ang; linarith)
  have hd := sub_pos.mpr (pow_lt_pow_left₀ he3 hs3.le hn)
  have hv := sub_lt_sub (pow_lt_pow_left₀ hu (hs3.trans he3).le hn)
    (pow_lt_pow_left₀ ht hs1.le hn)
  have hd' := mul_pos hw3 hd
  have hm := (mul_le_mul_of_nonneg_right hw hd.le).trans_lt (mul_lt_mul_of_pos_left hv hw1)
  unfold delta lam
  rw [alt_eq]
  simp only [T,pow_zero]
  constructor <;> linarith
end Nine
