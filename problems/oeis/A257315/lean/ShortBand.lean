import LocalCount
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {H J : ℝ}
variable {b : ℕ}

structure ShortBand (b A Y l : ℕ) : Prop where
  low : 35 ≤ A
  long : 2 ≤ l
  control : Control A (A^l)
  free : ∀ i ≥ 2, ∀ p > A, p.Prime → p ∣ a i → ClearTo b p (a (i+1))
  short : ∀ p > A, p ≤ Y → p.Prime → Odd p → ShortAt b p

lemma ShortBand.base (s : ShortBand b A Y l) : 35 ≤ A^l :=
  s.low.trans (Nat.le_self_pow (by have := s.long; omega) _)

lemma ShortBand.log_base (s : ShortBand b A Y l) : lg A ≤ lg (A^l) := by
  have := s.low
  exact lg_le (by omega) (Nat.le_self_pow (by have := s.long; omega) _)

lemma ShortBand.at_prime (s : ShortBand b A Y l) (hi : 2 ≤ i) (hp : p.Prime)
    (hd : p ∣ a i) (h : p ≤ Y) :
    17 * lg (a (i+1)) ≤ 41 * max (lg (A^l)) (lg p) := by
  have hx := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  rcases le_or_gt p A with hl|hl
  · have hh := lg_le (by omega : 0 < a (i+1)) (s.control i hi p hp hd hl)
    linarith [lg_pos (by omega : 1 < a (i+1)),le_max_left (lg (A^l)) (lg p)]
  obtain ⟨t,ht,hdt,hm,hpow⟩ := s.short p hl h hp ((a_odd_and_ge_35 hi).1.of_dvd_nat hd)
  have hc := s.free i hi p hl hp hd
  have hh := lt_of_not_ge (fun hle => hc t ht hdt hle hm)
  have hb := lg_pow_le (by omega : 0 < a (i+1)) ((Nat.pow_le_pow_left hh.le _).trans hpow)
  norm_num at hb
  linarith [le_max_right (lg (A^l)) (lg p)]

lemma ShortBand.fast (s : ShortBand b A Y l) (hy : 0 < Y)
    (hh : H ≤ lg Y) : FastRange (A^l) H := by
  refine ⟨s.base,fun i hi p hp hd hl => ⟨s.base,fun t ht htd => ?_⟩⟩
  have hmin := Nat.minFac_prime (by omega : t ≠ 1)
  have hle := lg_le hmin.pos (Nat.minFac_le (by omega : 0 < t))
  rcases le_total (lg t.minFac) H with h|h
  · have hc := s.at_prime hi hmin ((Nat.minFac_dvd _).trans htd) (le_of_lg hy (h.trans hh))
    exact hc.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl hle) (by norm_num))
  have hc := s.at_prime hi hp hd (le_of_lg hy (hl.trans hh))
  exact hc.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl (hl.trans (h.trans hle)))
    (by norm_num))

lemma ShortBand.count_bound (s : ShortBand b A Y l) (hn : ¬Perm) (hy : 0 < Y)
    (ha : lg (A^l) ≤ J) (hh : J ≤ lg Y) :
    (markCount J : ℝ) ≤ Real.exp (41*J/17) := by
  classical
  have hfin := marks_finite hn J
  let n := ⌊Real.exp (41*J/17)⌋₊
  have he : markCount J ≤ n := by
    rw [markCount,Set.ncard_eq_toFinset_card _ hfin]
    refine le_trans ?_ (Finset.card_range _).le
    apply Finset.card_le_card_of_injOn (fun i => a (i+2) - 1)
    · intro i hi
      have h : MarkDown J i := hfin.mem_toFinset.mp hi
      have h3 := h.1
      have hs := joint_spec (by omega : 2 ≤ i+1)
      have hl := Mark.le h.2.2 hs.2.1 hs.2.2.1
      have hc := s.at_prime hs.1 hs.2.1 hs.2.2.1 (le_of_lg hy (hl.trans hh))
      have hpos := (a_odd_and_ge_35 (by omega : 2 ≤ i+2)).2
      have hu := max_le ha hl
      have hv : a (i+2) ≤ n := le_floor_exp (by omega) (by
        change lg (a (i+1+1)) ≤ 41*J/17
        linarith)
      apply Finset.mem_range.mpr
      change a (i+2) - 1 < n
      omega
    intro i _ j _ he
    change a (i+2) - 1 = a (j+2) - 1 at he
    have hi := (a_odd_and_ge_35 (by omega : 2 ≤ i+2)).2
    have hj := (a_odd_and_ge_35 (by omega : 2 ≤ j+2)).2
    have h := a_injOn (Set.mem_Ici.mpr (by omega : 1 ≤ i+2))
      (Set.mem_Ici.mpr (by omega : 1 ≤ j+2)) (by omega)
    omega
  exact (Nat.cast_le.mpr he).trans (Nat.floor_le (Real.exp_pos _).le)

#print axioms ShortBand.count_bound

