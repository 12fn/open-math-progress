import RealBW
namespace BW
noncomputable section
variable {x : ℝ} {i j l : ℕ}

lemma ordered (hi : 2 ≤ i) (h : i < j) : tau i < tau j := by
  have hj : 2 ≤ j := by omega
  have hh : (left i:ℝ)+1 ≤ left j := by
    exact_mod_cast (show left i+1 ≤ left j by unfold left; split_ifs <;> omega)
  exact (strip hi).2.trans (hh.trans_lt (strip hj).1)

lemma rises (hx : 0 < x) (hl : 2 ≤ l) :
    F x (idx (l-1)) ≤ F x (idx l) ↔ tau l ≤ x := by
  rw [← sub_nonneg,jump_idx hx hl]
  have hp : 0 < 2 * Real.exp (-x) := by positivity
  constructor
  · intro h
    by_contra! hn
    exact (mul_neg_of_pos_of_neg hp (before hl (hit hl) hx hn)).not_ge h
  · intro h
    rcases h.eq_or_lt with he|he
    · subst x; rw [(hit hl).2,mul_zero]
    · exact (mul_pos hp (after hl (hit hl) he)).le

lemma falls (hx : 0 < x) (hl : 2 ≤ l) :
    F x (idx l) ≤ F x (idx (l-1)) ↔ x ≤ tau l := by
  rw [← sub_nonpos,jump_idx hx hl]
  have hp : 0 < 2 * Real.exp (-x) := by positivity
  constructor
  · intro h
    by_contra! hn
    exact (mul_pos hp (after hl (hit hl) hn)).not_ge h
  · intro h
    rcases h.eq_or_lt with he|he
    · subst x; rw [(hit hl).2,mul_zero]
    · exact (mul_neg_of_pos_of_neg hp (before hl (hit hl) hx he)).le

def Best (x : ℝ) (r : ℕ) := ∀ q, F x q ≤ F x r

lemma zero_one (hx : 0 < x) : F x 1 < F x 0 := by
  have h : F x 0 = F x 1 + Real.exp (-x)*x := by norm_num [F]; ring
  rw [h]
  exact lt_add_of_pos_right _ (by positivity)

theorem optimal (hx : 0 < x) (hi : 1 ≤ i) :
    Best x (idx i) ↔ (i = 1 ∨ tau i ≤ x) ∧ x ≤ tau (i+1) := by
  constructor
  · intro h
    constructor
    · by_cases he : i=1
      · exact Or.inl he
      · exact Or.inr ((rises hx (by omega : 2 ≤ i)).mp (h _))
    · apply (falls hx (by omega : 2 ≤ i+1)).mp
      rw [Nat.add_sub_cancel]
      exact h _
  rintro ⟨ha,hb⟩
  have aux (j : ℕ) (hj : 1 ≤ j) : F x (idx j) ≤ F x (idx i) := by
    rcases le_total j i with h|h
    · have hstep (n : ℕ) (hn : 1 ≤ n) (hn' : n+1 ≤ i) :
          F x (idx n) ≤ F x (idx (n+1)) := by
        have hr := rises hx (by omega : 2 ≤ n+1)
        rw [Nat.add_sub_cancel] at hr
        apply hr.mpr
        have hu := ha.resolve_left (by omega)
        rcases hn'.eq_or_lt with he|he
        · rwa [he]
        exact (ordered (by omega) he).le.trans hu
      suffices ∀ n, j ≤ n → n ≤ i → F x (idx j) ≤ F x (idx n) from this i h le_rfl
      intro n hn
      induction n,hn using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ n hn ih =>
        intro he
        exact (ih (by omega)).trans (hstep n (by omega) he)
    · induction j,h using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih =>
        have hr := falls hx (by omega : 2 ≤ n+1)
        rw [Nat.add_sub_cancel] at hr
        apply le_trans _ (ih (by omega))
        apply hr.mpr
        rcases hn.eq_or_lt with he|he
        · rwa [← he]
        exact hb.trans (ordered (by omega) (by omega : i+1 < n+1)).le
  intro q
  by_cases h0 : q=0
  · subst q; exact aux 1 le_rfl
  by_cases h1 : q=1
  · subst q; exact (zero_one hx).le.trans (aux 1 le_rfl)
  · simpa [idx,h1] using aux q (by omega)

theorem attained (hx : 0 < x) : ∃ r, Best x r := by
  classical
  have h : ∃ n : ℕ, 2 ≤ n ∧ x ≤ tau n := by
    obtain ⟨n,hn⟩ := exists_nat_gt x
    refine ⟨n+2, by omega, hn.le.trans (le_trans ?_ (strip (by omega : 2 ≤ n+2)).1.le)⟩
    exact_mod_cast (show n ≤ left (n+2) by unfold left; split <;> omega)
  let n := Nat.find h
  obtain ⟨hn,hx'⟩ := (show 2 ≤ n ∧ x ≤ tau n from Nat.find_spec h)
  refine ⟨idx (n-1), (optimal hx (by omega : 1 ≤ n-1)).mpr ⟨?_, by rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)]⟩⟩
  by_cases hh : n=2
  · exact Or.inl (by omega)
  right
  by_contra! hu
  exact Nat.find_min h (show n-1 < n by omega) ⟨by omega,hu.le⟩

theorem real_rule (hx : 0 < x) (r : ℕ) :
    Best x r ↔ (r=0 ∧ x ≤ tau 2) ∨ (2 ≤ r ∧ tau r ≤ x ∧ x ≤ tau (r+1)) := by
  by_cases h : r=0
  · subst r; simpa [idx] using optimal hx (i:=1) le_rfl
  by_cases h1 : r=1
  · subst r
    have hn : ¬Best x 1 := fun h => (zero_one hx).not_ge (h 0)
    simp [hn]
  have hr : 2 ≤ r := by omega
  simpa [idx,h,h1,hr] using optimal hx (i:=r) (by omega)

#print axioms root
#print axioms strip
#print axioms ordered
#print axioms real_rule
#print axioms attained
