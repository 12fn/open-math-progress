import Oppose
open Finset OMA.S_oeis_a268298
namespace A268298

lemma cutoff_bound {D l : ℕ} (hD : 3 ≤ D) : D ≤ 8*cutoff D l := by
  rw [cutoff];split_ifs <;> omega

lemma proper_divisor {M x y : ℕ} (he : x*y=M) (hy : 1 < y) :
    x ≤ M/M.minFac ∧ M.minFac ≤ y := by
  have hd : M.minFac ≤ y := Nat.minFac_le_of_dvd hy ⟨x,by rw [mul_comm];exact he.symm⟩
  exact ⟨(Nat.le_div_iff_mul_le (Nat.minFac_pos _)).mpr ((Nat.mul_le_mul_left _ hd).trans_eq he),hd⟩

theorem proper_required {M k : ℕ} (h3 : ¬3 ∣ M) (he : a (3^k*M)=1)
    (ht : 3*3^(k+1) ≤ 2*M) :
    cutoff (3^(k+1)) M < M/M.minFac := by
  have ht3 : 3 ≤ 3^(k+1) := by rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  obtain ⟨x,y,hx,hy,hxy,hneg,hb⟩ := opposition h3 he (by omega : 1 < M) (by decide : 0 < 1)
    (mul_one M) (by rw [mul_one];omega) rfl ht3 ht
  have hy' : 1 < y := by
    by_contra! hn
    rw [show y=1 by omega,mul_one] at hxy
    rw [show y=1 by omega,hxy] at hneg
    exact (not_lt_of_ge (mul_self_nonneg _)) hneg
  exact hb.trans_le ((min_le_right _ _).trans (proper_divisor hxy hy').1)

theorem reverse_required {M k : ℕ} (h3 : ¬3 ∣ M) (ho : Odd M)
    (he : a (3^k*M)=1) (hQ : 3 ≤ M/M.minFac)
    (ht : 3*(M/M.minFac) ≤ 2*(3^(k+1)*M.minFac)) :
    cutoff (M/M.minFac) (3^(k+1)*M.minFac) < 3^(k+1) := by
  let Q := M/M.minFac
  let d := M.minFac
  let t := 3^(k+1)
  have heq : Q*d=M := Nat.div_mul_cancel (Nat.minFac_dvd _)
  change 3*Q ≤ 2*(t*d) at ht
  change 3 ≤ Q at hQ
  have hd : 0 < d := Nat.minFac_pos _
  have ht' : Odd t := (show Odd 3 by decide).pow
  have hodd : Odd Q ∧ Odd d := Nat.odd_mul.mp (heq.symm ▸ ho)
  have hp : t*M = Q*(t*d) := by rw [← heq];ring
  obtain ⟨x,y,hx,hy,hxy,hneg,hb⟩ := opposition h3 he (by omega : 1 < Q) hd heq
    (min_eq_right (by change Q ≤ t*d;omega)) hp hQ ht
  have hpos := G_odd_pos (ht'.mul hodd.2) hodd.1 (by omega : 1 < Q) (by omega)
  have hy1 : y=1 := by
    by_contra hn
    obtain ⟨hxQ,hdy⟩ := proper_divisor hxy (by omega : 1 < y)
    have h1 : x < t*y := lt_of_lt_of_le (show x < t*d by change x ≤ Q at hxQ;omega)
      (Nat.mul_le_mul_left _ hdy)
    have hox : Odd x ∧ Odd y := Nat.odd_mul.mp (hxy.symm ▸ ho)
    have hp' := G_odd_pos (ht'.mul hox.2) hox.1 hx h1
    exact (not_lt_of_ge (mul_pos hp' hpos).le) hneg
  rw [hy1,mul_one] at hb
  exact hb.trans_le (min_le_left _ _)

theorem rough_high {M k : ℕ} (h3 : ¬3 ∣ M) (hd : 72 ≤ M.minFac)
    (hl : M/M.minFac ≤ 3^(k+1)) (hu : 3*3^(k+1) ≤ 2*M) :
    a (3^k*M) ≠ 1 := by
  intro he
  have hh := proper_required h3 he hu
  have hM := Nat.div_mul_le_self M M.minFac
  have hQ := Nat.mul_le_mul_left (M/M.minFac) hd
  by_cases h : 9*3^(k+1) ≤ M
  · rw [cutoff,if_pos h] at hh
    have heq : M/M.minFac = 3^(k+1) := by omega
    exact h3 (dvd_trans (show 3 ∣ M/M.minFac by rw [heq];exact dvd_pow_self _ (by omega))
      (Nat.div_dvd_of_dvd (Nat.minFac_dvd _)))
  have ht : 3 ≤ 3^(k+1) := by rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have := cutoff_bound (l := M) ht
  omega

lemma cutoff_separation {t Q d : ℕ} (ht : 3 ≤ t) (hd : 20 ≤ d) (h : t ≠ Q)
    (hc : cutoff t (Q*d) < Q) : t < Q := by
  have hh := Nat.mul_le_mul_left Q hd
  rw [cutoff] at hc
  split_ifs at hc <;> omega

lemma odd_of_large_minFac {M : ℕ} (hd : 20 ≤ M.minFac) : Odd M := by
  apply Nat.not_even_iff_odd.mp
  intro he
  have hh := Nat.minFac_le_of_dvd (by decide : 1 < 2) (even_iff_two_dvd.mp he)
  omega

theorem rough_window {M k : ℕ} (hM : 1 < M) (h3 : ¬3 ∣ M) (hd : 20 ≤ M.minFac)
    (he : a (3^k*M)=1) :
    (2*M < 3*3^(k+1) ∧ 3^(k+1) < M) ∨ 2*3^(k+1)*M.minFac^2 < 3*M := by
  let t := 3^(k+1)
  let Q := M/M.minFac
  let d := M.minFac
  have ht : 3 ≤ t := by dsimp [t];rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have ho := odd_of_large_minFac hd
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  have htM : t < M := by
    rcases lt_trichotomy t M with h|h|h
    · exact h
    · exact (h3 (h ▸ ht3)).elim
    · exact (high_odd hM h3 ho h he).elim
  have hQd : Q*d=M := Nat.div_mul_cancel (Nat.minFac_dvd _)
  have hn : t ≠ Q := fun hh => h3 (dvd_trans (hh ▸ ht3 : 3 ∣ Q) ⟨d,hQd.symm⟩)
  by_cases hh : 2*M < 3*t
  · exact Or.inl ⟨hh,htM⟩
  right
  have hQ : t < Q := by
    apply cutoff_separation ht hd hn
    rw [hQd]
    exact proper_required h3 he (by change 3*t ≤ 2*M;omega)
  have h1 : 2*(t*d) < 3*Q := by
    by_contra! h
    have h2 := reverse_required h3 ho he (by change 3 ≤ Q;omega) h
    have h3' := cutoff_separation (by omega : 3 ≤ Q) hd hn.symm h2
    omega
  change 2*t*d^2 < 3*M
  nlinarith [Nat.mul_lt_mul_of_pos_right h1 (by change 0 < M.minFac;omega : 0 < d)]
#print axioms rough_window
