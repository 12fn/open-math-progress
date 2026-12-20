import Threshold

noncomputable section
namespace Randic
open Limb Set Topology Filter
variable {n : ℕ} {t r x : ℝ}

lemma path (hn : 3 ≤ n) : ∃ a, edges a + 1 = n ∧ ¬ branched a := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨he,hb,_⟩ := pad_spec m (line tip) 0
  refine ⟨pad m (line tip), ?_, ?_⟩
  · rw [he, show edges (line tip) = 2 from rfl]; omega
  · simp [hb,branched]

lemma path_X (t : ℝ) (a : Limb) (h : ¬ branched a) (he : 3 ≤ edges a + 1) :
    X t a (U t) = 0 := by
  have aux (z : Limb) (hz : ¬ branched z) : X t z 1 = 0 := by
    induction z with
    | tip => simp [X_tip]
    | line a ia => exact (X_line ..).trans (ia hz)
    | fork | fan => exact (hz trivial).elim
  cases a with
  | tip => simp [edges] at he
  | line a => exact (X_line ..).trans (aux a h)
  | fork | fan => exact (h trivial).elim

lemma path_index (a : Limb) (h : ¬ branched a) (he : 3 ≤ edges a + 1) (x : ℝ) :
    index x a 1 = pathValue x (edges a + 1) := by
  have e := excess (-x) a
  rw [neg_neg, path_X _ _ h he] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by positivity))

/-- The open interval is the region of strict optimality. -/
theorem classification (hn : 10 ≤ n) (hx : x < 0) :
    ((∀ a ∈ rivals n, index x a 1 < pathValue x n) ↔ alpha n < x) ∧
    ((∀ a, edges a + 1 = n → index x a 1 ≤ pathValue x n) ↔ alpha n ≤ x) ∧
    (x = alpha n → ∃ a ∈ rivals n, index x a 1 = pathValue x n) := by
  have h0 : 0 < -x := neg_pos.mpr hx
  have h4 : 0 < (4:ℝ)^(-x) := by positivity
  have e (a : Limb) (ha : a ∈ rivals n) :
      (4:ℝ)^(-x) * (index x a 1 - pathValue x n) = X (-x) a (U (-x)) := by
    simpa only [neg_neg, ha.1] using excess (-x) a
  have late' (h : x < alpha n) : ∃ a ∈ rivals n, pathValue x n < index x a 1 := by
    unfold alpha at h
    obtain ⟨a,ha,hpos⟩ := late hn (show cut n < -x by linarith)
    rw [← e a ha] at hpos
    exact ⟨a,ha,sub_pos.mp (pos_of_mul_pos_right hpos h4.le)⟩
  have tie (h : x = alpha n) : ∃ a ∈ rivals n, index x a 1 = pathValue x n := by
    obtain ⟨a,ha,hz⟩ := (endpoint hn).2
    have he := e a ha
    rw [show -x = cut n by rw [h,alpha,neg_neg], hz] at he
    exact ⟨a,ha,sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by positivity))⟩
  have strict (h : alpha n < x) (a : Limb) (ha : a ∈ rivals n) : index x a 1 < pathValue x n := by
    unfold alpha at h
    have hneg := early h0 (show -x < cut n by linarith) a ha
    rw [← e a ha] at hneg
    exact sub_neg.mp (neg_of_mul_neg_right hneg h4.le)
  refine ⟨⟨?_,strict⟩,⟨?_,?_⟩,tie⟩
  · intro h
    rcases lt_trichotomy x (alpha n) with h'|h'|h'
    · obtain ⟨a,ha,hh⟩ := late' h'
      exact ((h a ha).not_ge hh.le).elim
    · obtain ⟨a,ha,hh⟩ := tie h'
      exact ((h a ha).ne hh).elim
    · exact h'
  · intro h
    by_contra! h'
    obtain ⟨a,ha,hh⟩ := late' h'
    exact hh.not_ge (h a ha.1)
  · intro h a he
    by_cases hb : branched a
    · have ha : a ∈ rivals n := ⟨he,hb⟩
      rcases h.eq_or_lt with h'|h'
      · have hh := (endpoint hn).1 a ha
        rw [← show -x = cut n by rw [← h',alpha,neg_neg], ← e a ha] at hh
        exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hh h4)
      · exact (strict h' a ha).le
    · rw [path_index a hb (by omega), he]

def poly (x : ℝ) := 4 * (2:ℝ)^x - 11 * (4:ℝ)^x + 4 * (6:ℝ)^x + 2 * (12:ℝ)^x + (16:ℝ)^x
def zheng (x : ℝ) := 3 * (4:ℝ)^x + (8:ℝ)^x - (2:ℝ)^x - 2 * (6:ℝ)^x - (12:ℝ)^x

lemma equations (t : ℝ) :
    (4:ℝ)^t * poly (-t) = F t ∧ (4:ℝ)^t * zheng (-t) = -A t := by
  have e (d : ℝ) (hd : 0 < d) : (4:ℝ)^t * d^(-t) = (4/d)^t := by
    rw [Real.rpow_neg hd.le, ← div_eq_mul_inv, Real.div_rpow (by norm_num) hd.le]
  have h2 := e 2 (by norm_num)
  have h4 := e 4 (by norm_num)
  have h6 := e 6 (by norm_num)
  have h8 := e 8 (by norm_num)
  have h12 := e 12 (by norm_num)
  have h16 := e 16 (by norm_num)
  norm_num at h2 h4 h6 h8 h12 h16
  simp only [poly, zheng, F, A, U, V, W]
  constructor <;> linarith

theorem solution : ∃ x : ℝ, -(4/5) < x ∧ x < -(3/4) ∧ poly x = 0 ∧
    (∀ y : ℝ, y < 0 → poly y = 0 → y = x) ∧ zheng x < 0 ∧
    (∀ n ≥ 10, alpha n < x) ∧ Tendsto alpha atTop (𝓝 x) := by
  obtain ⟨r,hr⟩ := root_exists
  have h4 : (0:ℝ) < 4^r := by positivity
  obtain ⟨hp,hz⟩ := equations r
  rw [hr.zero] at hp
  refine ⟨-r, neg_lt_neg hr.hi, neg_lt_neg hr.lo, (mul_eq_zero.mp hp).resolve_left h4.ne',
    ?_,neg_of_mul_neg_right (hz.trans_lt (neg_neg_of_pos hr.different)) h4.le,
    fun n hn => neg_lt_neg (cut_above hr hn),limit hr⟩
  intro y hy h
  have he := (equations (-y)).1
  rw [neg_neg,h,mul_zero] at he
  rw [← hr.unique (neg_pos.mpr hy) he.symm, neg_neg]

theorem refutation (hz : zheng x = 0) : ¬ Tendsto alpha atTop (𝓝 x) := by
  obtain ⟨y,_,_,_,_,h,_,ht⟩ := solution
  intro hx
  exact h.ne ((tendsto_nhds_unique ht hx) ▸ hz)

end Randic

namespace Randic
/-- A concrete member of the family wins at x = -4/5. -/
theorem example117 : edges (family 9 0) + 1 = 117 ∧ branched (family 9 0) ∧
    pathValue (-(4/5)) 117 < index (-(4/5)) (family 9 0) 1 := by
  obtain ⟨he,hb,hx⟩ := family_spec 9 0 (4/5)
  norm_num at he hx
  refine ⟨he,hb,?_⟩
  have h : 0 < X (4/5) (family 9 0) (U (4/5)) := by
    rw [hx]
    have hv : V (4/5) * V (4/5) = (1/4:ℝ)^((4:ℝ)/5) := by
      unfold V
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    simp only [F,A,U,W,V] at hv ⊢
    linarith only [hv,
      below (x:=2) (y:=1.7411) (m:=4) (n:=5) (by norm_num) (by decide +kernel) (by norm_num),
      below (x:=2/3) (y:=0.7229) (m:=4) (n:=5) (by norm_num) (by decide +kernel) (by norm_num),
      below (x:=1/2) (y:=0.5743) (m:=4) (n:=5) (by norm_num) (by decide +kernel) (by norm_num),
      below (x:=1/3) (y:=0.4152) (m:=4) (n:=5) (by norm_num) (by decide +kernel) (by norm_num),
      below (x:=1/4) (y:=0.3298) (m:=4) (n:=5) (by norm_num) (by decide +kernel) (by norm_num)]
  rw [← excess, he] at h
  exact sub_pos.mp (pos_of_mul_pos_right h (by positivity))
end Randic
