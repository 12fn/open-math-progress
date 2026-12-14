import Repeat
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem x_coprime (t : ℕ) : (X t).Coprime 10 := by
  rw [X,add_comm,Nat.coprime_add_mul_left_left];decide

theorem x_time_mod {i j p : ℕ} (hij : i ≤ j) (hp : p.Coprime 10)
    (hx : X i ≡ X j [MOD p]) : p ∣ j-i := by
  have hd := (Nat.modEq_iff_dvd' (by unfold X;omega : X i ≤ X j)).mp hx
  rw [show X j-X i=10*(j-i) by unfold X;omega] at hd
  exact hp.dvd_of_dvd_mul_left hd

theorem drift_even (i j : ℕ) : 2 ∣ drift i j := by
  apply Finset.dvd_sum
  intro t _
  have hc : (g t).Coprime 10 := (x_coprime t).of_dvd_left (Nat.gcd_dvd_right _ _)
  have hn : ¬2 ∣ g t := by
    intro h
    exact absurd (hc.of_dvd_left h) (by decide)
  omega

theorem drift_card {i j p : ℕ} (hij : i ≤ j)
    (hf : ∀ t, i ≤ t → t < j → 1 < g t → g t ≤ p) :
    drift i j ≤ (J j-J i)*(p-1) := by
  induction j,hij using Nat.le_induction with
  | base => simp [drift]
  | succ j hij ih =>
    specialize ih (fun t h1 h2 => hf t h1 (by omega))
    unfold drift at *
    rw [sum_Ico_succ_top hij,J.eq_2 j]
    by_cases hg : 1 < g j
    · have := jmono hij
      have := hf j hij (by omega) hg
      rw [if_pos hg,show J j+1-J i=J j-J i+1 by omega,Nat.succ_mul]
      omega
    · rw [if_neg hg,add_zero]
      omega


theorem Cycle.return_pair {b n i j w q : ℕ} (h : Cycle b n)
    (hi : i ∈ events b n) (hj : j ∈ events b n) (hij : i < j) (he : g i = g j)
    (hf : ∀ t, i < t → t ≤ j → 1 < g t → closePrime b n w t ∧ g t ≤ g i)
    (hk : J (j+1)-J (i+1) ≤ w) (hw : w < g i)
    (hq : q.Coprime 10) (hq' : 0 < q) (hpq : (g i).Coprime q) (hx : X i % q = X j % q) :
    2*q < J (j+1)-J (i+1) := by
  have h0 := (h.return_max hi hj hij.le he hf hk hw).2.2
  obtain ⟨⟨hl,_⟩,hg⟩ := mem_events.mp hi
  have h1 := h.shift_candidate (by omega : b < i+1) (by omega : i+1 ≤ j+1)
    (mem_events.mp hj).1.2
  have hd : drift (i+1) (j+1) = j-i := by unfold C X at h1;omega
  have ha : 2 ∣ j-i := hd ▸ drift_even _ _
  have hp : (g i).Coprime 10 := (x_coprime i).of_dvd_left (Nat.gcd_dvd_right _ _)
  have h2 := x_time_mod hij.le hp (by
    change X i % g i = X j % g i
    rw [Nat.mod_eq_zero_of_dvd (show g i ∣ X i from Nat.gcd_dvd_right _ _),he,
      Nat.mod_eq_zero_of_dvd (show g j ∣ X j from Nat.gcd_dvd_right _ _)])
  have h3 := x_time_mod hij.le hq hx
  have hc : (2*q).Coprime (g i) :=
    (hp.symm.of_dvd_left (by decide : 2 ∣ 10)).mul_left hpq.symm
  have h4 := hc.mul_dvd_of_dvd_of_dvd
    ((hq.symm.of_dvd_left (by decide : 2 ∣ 10)).mul_dvd_of_dvd_of_dvd ha h3) h2
  have h5 := drift_card (p:=g i) (by omega : i+1 ≤ j+1)
    (fun t ht ht' hu => (hf t ht (by omega) hu).2)
  have h6 := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) h4
  rw [hd] at h5
  by_contra! hh
  have h7 := Nat.mul_le_mul_right (g i-1) hh
  have h8 := Nat.mul_lt_mul_of_pos_left (by omega : g i-1 < g i) (by positivity : 0 < 2*q)
  omega

end ZeroSpacing

