import FiniteBW
import LargeBW
namespace BW

lemma signs {l : ℕ} (hl : 2 ≤ l) :
    D (left l) l < 0 ∧ 0 < D (↑(left l)+1) l := by
  by_cases h : l < 28
  · exact small hl h
  · simpa [left, show ¬ l < 8 by omega] using large (show 28 ≤ l by omega)

def winner (m : ℕ) :=
  if m ≤ 4 then 1 else if m ≤ 15 then (m-1)/2 else m/2-1

def cutoff (m : ℕ) := idx (winner m)

lemma jump_idx {x : ℝ} (hx : 0 < x) {l : ℕ} (hl : 2 ≤ l) :
    F x (idx l) - F x (idx (l-1)) = 2 * Real.exp (-x) * D x l := by
  rw [show idx l = l by simp [idx,show l ≠ 1 by omega]]
  exact edge hx hl

lemma peak {x : ℝ} (hx : 0 < x) {w : ℕ} (hw : 1 ≤ w)
    (up : ∀ l, 2 ≤ l → l ≤ w → 0 < D x l)
    (down : ∀ l, w < l → D x l < 0)
    {r : ℕ} (hr : r ≠ idx w) : F x r < F x (idx w) := by
  have inc (i : ℕ) (hi : 1 ≤ i) (hiw : i ≤ w) (j : ℕ) (hj : 1 ≤ j) (hji : j < i) :
      F x (idx j) < F x (idx i) := by
    induction i with
    | zero => omega
    | succ n ih =>
      have he := jump_idx hx (show 2 ≤ n+1 by omega)
      rw [Nat.add_sub_cancel] at he
      have hu := up (n+1) (by omega) hiw
      have hi' : F x (idx n) < F x (idx (n+1)) := sub_pos.mp (he.symm ▸
        (show 0 < 2*Real.exp (-x)*D x (n+1) by positivity))
      by_cases h : n=j
      · subst n; exact hi'
      · exact lt_trans (ih (by omega) (by omega) (by omega)) hi'
  have dec (i : ℕ) (hi : w < i) : F x (idx i) < F x (idx w) := by
    induction i with
    | zero => omega
    | succ n ih =>
      have he := jump_idx hx (show 2 ≤ n+1 by omega)
      rw [Nat.add_sub_cancel] at he
      have hi' : F x (idx (n+1)) < F x (idx n) := by
        apply sub_neg.mp
        rw [he]
        exact mul_neg_of_pos_of_neg (by positivity) (down _ hi)
      by_cases h : w=n
      · subst n; exact hi'
      · exact hi'.trans (ih (by omega))
  have root : F x 0 ≤ F x (idx w) := by
    by_cases h : w=1
    · simp [h,idx]
    · exact (inc w hw le_rfl 1 le_rfl (by omega)).le
  by_cases h0 : r=0
  · subst r
    exact inc w hw le_rfl 1 le_rfl (by by_contra! h; simp [show w=1 by omega,idx] at hr)
  by_cases h1 : r=1
  · subst r
    have he : F x 0 = F x 1 + Real.exp (-x)*x := by norm_num [F]; ring
    exact lt_of_lt_of_le (by rw [he]; exact lt_add_of_pos_right _ (by positivity)) root
  have hj : idx r = r := by simp [idx,h1]
  rw [← hj]
  by_cases h : r < w
  · exact inc w hw le_rfl r (by omega) h
  · exact dec r (by by_contra! hi; exact hr (by rw [← show r=w by omega,hj]))

theorem unique_integer {m : ℕ} (hm : 1 ≤ m) (r : ℕ) (hr : r ≠ cutoff m) :
    F m r < F m (cutoff m) := by
  have hx : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  unfold cutoff at *
  apply peak hx (by unfold winner; split_ifs <;> omega) _ _ hr
  · intro l hl h
    apply lower (by positivity : 0 < (↑(left l):ℝ)+1) _ hl (signs hl).2
    exact_mod_cast (show left l+1 ≤ m by unfold left; unfold winner at h; split_ifs at * <;> omega)
  · intro l h
    have hl : 2 ≤ l := by unfold winner at h; split_ifs at h <;> omega
    apply upper hx _ hl (signs hl).1
    exact_mod_cast (show m ≤ left l by unfold left; unfold winner at h; split_ifs at * <;> omega)

theorem integer_rule (m : ℕ) : cutoff m =
    if m = 4 then 0
    else if m=5 ∨ m=7 ∨ m=9 ∨ m=11 ∨ m=13 ∨ m=15 then m/2
    else m/2-1 := by
  unfold cutoff idx winner
  split_ifs <;> omega

#print axioms unique_integer
#print axioms integer_rule
