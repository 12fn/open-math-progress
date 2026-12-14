import LocalReturn
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {H J : ℝ}
variable {b : ℕ} {δ : ℝ}

noncomputable def stretch (J : ℝ) (n : ℕ) := ((24:ℝ)/17)^n * J

lemma stretch_zero (J : ℝ) : stretch J 0 = J := by simp [stretch]

lemma stretch_step (J : ℝ) (n : ℕ) : stretch J (n+1) = 24 * stretch J n / 17 := by
  unfold stretch
  rw [pow_succ]
  ring

lemma stretch_lower (hj : 0 ≤ J) (n : ℕ) : J ≤ stretch J n := by
  induction n with
  | zero => rw [stretch_zero]
  | succ n ih => rw [stretch_step]; linarith

lemma stretch_next (hj : 0 ≤ J) (n : ℕ) : stretch J n ≤ stretch J (n+1) := by
  rw [stretch_step]
  linarith [stretch_lower hj n]

lemma window_step (hp : 0 < J) (h3 : lg (a 3) ≤ J) (hb : 10*lg B ≤ J) (n : ℕ) :
    LogWindow B (stretch J n) (stretch J (n+1)) := by
  have hh := stretch_lower hp.le n
  rw [stretch_step]
  constructor <;> linarith

lemma ShortBand.iterate_counts (s : ShortBand b A Y l) (hn : ¬Perm)
    (hy : 0 < Y) (hj : 0 < J) (h3 : lg (a 3) ≤ J) (hb : 10 * lg (A^l) ≤ J)
    (m : ℕ) (hu : stretch J m ≤ lg Y) :
    markCount (stretch J m) ≤ markCount J ∨
      ∃ H ≤ stretch J m, ∃ i, PairedUp H i ∧ J < lg (joint i) ∧ faults (joint i) = ∅ := by
  classical
  induction m with
  | zero => exact Or.inl (by rw [stretch_zero])
  | succ m ih =>
    have hle := stretch_next hj.le m
    rcases ih (hle.trans hu) with h|⟨H,hH,i,hi,hl,hf⟩
    · have w := window_step hj h3 hb m
      have hf := s.fast hy hu
      by_cases hc : ∀ i, PairedUp (stretch J (m+1)) i → (faults (joint i)).Nonempty
      · have hh := mark_cost_local hn w hf hc
        exact Or.inl (by omega)
      push Not at hc
      obtain ⟨i,hi,hc⟩ := hc
      exact Or.inr ⟨_,le_rfl,i,hi,(stretch_lower hj.le m).trans_lt
        (hi.1.high_local w hf).1,by simpa using hc⟩
    exact Or.inr ⟨H,hH.trans hle,i,hi,hl,hf⟩

lemma ShortBand.sparse_source (s : ShortBand b A Y l) (hn : ¬Perm)
    (hy : 0 < Y) (hj : 0 < J) (h3 : lg (a 3) ≤ J) (hb : 10 * lg (A^l) ≤ J)
    (hδ : 0 < δ) (hd : 41/17 < δ * ((24:ℝ)/17)^m) (hu : stretch J (m+1) ≤ lg Y) :
    ∃ H ≤ lg Y, ∃ i, PairedUp H i ∧ J < lg (joint i) ∧
      ((faults (joint i)).card : ℝ) < Real.exp (δ * lg (joint i)) := by
  have hm := (stretch_next hj.le m).trans hu
  rcases s.iterate_counts hn hy hj h3 hb m hm with h|⟨H,hH,i,hi,hl,hf⟩
  · have w := window_step hj h3 hb m
    have hf := s.fast hy hu
    obtain ⟨i,hi,_⟩ := final_paired hn w hf
    have hp := (hi.1.high_local w hf).1
    have hs : UpSource (stretch J (m+1)) (joint i) := ⟨i,hi.1,rfl⟩
    have hle := (hs.fault_cap hn w hf).trans h
    have ha : J ≤ lg Y := (stretch_lower hj.le m).trans hm
    have hcap := s.count_bound hn hy (by linarith : lg (A^l) ≤ J) ha
    refine ⟨_,hu,i,hi,(stretch_lower hj.le m).trans_lt hp,?_⟩
    apply (le_trans (Nat.cast_le.mpr hle) hcap).trans_lt
    apply Real.exp_lt_exp.mpr
    apply lt_trans _ (mul_lt_mul_of_pos_left hp hδ)
    unfold stretch
    linarith [mul_lt_mul_of_pos_right hd hj]
  refine ⟨H,hH.trans hm,i,hi,hl,?_⟩
  rw [hf,Finset.card_empty,Nat.cast_zero]
  exact Real.exp_pos _

#print axioms ShortBand.sparse_source

