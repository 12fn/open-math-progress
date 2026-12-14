import Sharp
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {H J : ℝ}

def FastAt (B i : ℕ) : Prop :=
  35 ≤ B ∧ ∀ t ≥ 2, t ∣ a i → 17 * lg (a (i+1)) ≤ 41 * max (lg B) (lg t)

def FastBelow (B Y : ℕ) : Prop :=
  35 ≤ B ∧ ∀ i ≥ 2, a (i+1) ≤ Y → FastAt B i

def ShortAt (b q : ℕ) : Prop :=
  ∃ t : ℕ, t.Prime ∧ q ∣ t+32 ∧ Small b (t+32) ∧ (t+32)^17 ≤ q^41

lemma fast_below_of_short {b M : ℕ} (hr : Regime l B) (hba : B ≤ A) (hma : M ≤ A)
    (hm : ∀ i ≥ 1, ∀ b' : ℕ, b'.Prime → b' ≤ b → b' ∣ a i → a i ≤ M)
    (hs : ∀ q > A, q ≤ Y → q.Prime → Odd q → ShortAt b q) :
    FastBelow (A^l) Y := by
  obtain ⟨ha,hc⟩ := hr.2.2.1 A hba
  have h35 := hr.2.1.trans (hba.trans ha)
  refine ⟨h35,fun i hi hy => ⟨h35,fun t ht htd => ?_⟩⟩
  have hpos := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  have hlog := lg_pos (by omega : 1 < a (i+1))
  have hp := Nat.minFac_prime (by omega : t ≠ 1)
  have hd := (Nat.minFac_dvd _).trans htd
  have hlt := Nat.minFac_le (by omega : 0 < t)
  rcases le_or_gt t.minFac A with h|h
  · have he := lg_le (by omega : 0 < a (i+1)) (hc i hi _ hp hd h)
    linarith [le_max_left (lg (A^l)) (lg t)]
  rcases le_or_gt t.minFac Y with hq|hq
  · obtain ⟨q,hq,hqd,hsm,hpow⟩ := hs t.minFac h hq hp
      ((a_odd_and_ge_35 hi).1.of_dvd_nat hd)
    have hcl := clear_departure hm hi hp hd (hma.trans_lt h)
    have hlt' := lt_of_not_ge (fun hle => hcl q hq hqd hle hsm)
    have hle := lg_pow_le (by omega : 0 < a (i+1))
      ((Nat.pow_le_pow_left hlt'.le _).trans hpow)
    norm_num at hle
    exact hle.trans (mul_le_mul_of_nonneg_left
      ((lg_le hp.pos hlt).trans (le_max_right _ _)) (by norm_num))
  have he := lg_le (by omega : 0 < a (i+1)) (hy.trans (hq.le.trans hlt))
  linarith [le_max_right (lg (A^l)) (lg t)]

lemma FastBelow.localize (hf : FastBelow (A^l) Y) (hr : Regime l B) (hba : B ≤ A)
    (hb : lg A ≤ H) (hh : l * H ≤ lg Y) (hy : 0 < Y)
    (hi : 2 ≤ i) (hp : p.Prime) (hd : p ∣ a i) (hl : lg p ≤ H) :
    FastAt (A^l) i := by
  apply hf.2 i hi
  have ha := hr.2.1.trans hba
  have hu := (hr.2.2.1 (max A p) (hba.trans (le_max_left _ _))).2 _ hi _ hp hd
    (le_max_right _ _)
  apply hu.trans
  apply le_of_lg hy
  rw [lg_pow]
  apply le_trans _ hh
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total A p with h|h
  · rwa [max_eq_right h]
  rwa [max_eq_left h]

#print axioms fast_below_of_short


def FastPair (B i : ℕ) : Prop := FastAt B (i-1) ∧ FastAt B i

def FastRange (B : ℕ) (H : ℝ) : Prop :=
  35 ≤ B ∧ ∀ i ≥ 2, ∀ p : ℕ, p.Prime → p ∣ a i → lg p ≤ H → FastAt B i

lemma FastBelow.restrict (hf : FastBelow (A^l) Y) (hr : Regime l B) (hba : B ≤ A)
    (hb : lg A ≤ H) (hh : l * H ≤ lg Y) (hy : 0 < Y) :
    FastRange (A^l) H :=
  ⟨hf.1,fun _ hi _ hp hd hl => hf.localize hr hba hb hh hy hi hp hd hl⟩

lemma FastRange.at_low (hf : FastRange B H) (hi : 3 ≤ i) (hx : ¬Mark H i) :
    FastPair B i := by
  have he := entering hi
  have hs := joint_spec (by omega : 2 ≤ i-1)
  have ht := joint_spec (by omega : 2 ≤ i)
  exact ⟨hf.2 _ hs.1 _ he.1 hs.2.2.1 (Mark.le hx he.1 he.2),
    hf.2 _ ht.1 _ ht.2.1 ht.2.2.1 (Mark.le hx ht.2.1 ht.2.2.1)⟩

lemma FastRange.at_largest (hf : FastRange B H) (hi : 3 ≤ i) (hp : LargestAt p i)
    (hl : lg p ≤ H) : FastPair B i := by
  apply hf.at_low hi
  rintro ⟨q,hq,hd,hlt⟩
  exact hlt.not_ge ((lg_le hq.pos (hp.2.2 q hq hd)).trans hl)

