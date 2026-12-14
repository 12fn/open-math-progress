import SeventhSmall
open Finset OMA.S_oeis_a268298
namespace A268298

lemma ten_gap_remainder (h : ℕ) (hh : 100 ≤ h) :
    4^(6*h+3)*2^h*(10*(h+1))^3 < (25^3)^h := by
  induction h, hh using Nat.le_induction with
  | base => decide +kernel
  | succ h hh ih =>
    have he : (4^6*2)*(10*(h+1+1))^3 ≤ (25^3)*(10*(h+1))^3 := by
      obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hh
      ring_nf
      gcongr <;> omega
    rw [show 6*(h+1)+3=6*h+3+6 by omega,pow_add,pow_succ 2,pow_succ (25^3),
      mul_mul_mul_comm (4^(6*h+3)) (4^6) (2^h) 2, mul_assoc (4^(6*h+3)*2^h)]
    calc
      _ ≤ 4^(6*h+3)*2^h*((25^3)*(10*(h+1))^3) := Nat.mul_le_mul_left _ he
      _ = _ := by rw [mul_comm (25^3), ← mul_assoc]
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 25^3)
#print axioms ten_gap_remainder

lemma double_remainder {t q E : ℕ} (ht : 729 ≤ t) (hl : 9*t ≤ 2*q)
    (hu : 5*q ≤ 24*t) (hE : 0 < E) (hs : E^3 ≤ 2^(q/10))
    (he : V t q = U t q + E ∨ U t q = V t q + E) : False := by
  have hA : q.choose (q/10) ∣ (q/5).lcmUpto * U t q :=
    double_dvd (by omega : t-1 ≤ 2*q) le_rfl (fun _ h h' => (double_carry ht hl hu h h').1)
  have hB : q.choose (q/10) ∣ (q/5).lcmUpto * V t q :=
    double_dvd (by omega : 2*t-1 ≤ q) (by omega) (fun _ h h' => (double_carry ht hl hu h h').2)
  have h : q.choose (q/10) ∣ (q/5).lcmUpto * E := by
    rcases he with h|h
    · rw [h,mul_add] at hB;exact (Nat.dvd_add_iff_right hA).mpr hB
    rw [h,mul_add] at hA;exact (Nat.dvd_add_iff_right hB).mpr hA
  have hh := Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) hE) h
  let m := q/10
  have h1 := wt_lower (n := 10*m) (k := m) (by decide : 0 < 1) (by decide : 0 < 9)
    (by omega) (by omega) (by omega)
  rw [one_pow,mul_one, show 10*m-m = 9*m by omega,pow_mul, pow_mul] at h1
  have h' := Nat.pow_le_pow_left (by decide : 25*9^9 ≤ (1+9)^10) m
  rw [mul_pow] at h'
  rw [← mul_assoc] at h1
  have hm := (Nat.mul_le_mul_right_iff (by positivity : 0 < (9^9)^m)).mp (h'.trans h1)
  have hq := (Nat.choose_le_choose m (by omega : 10*m ≤ q)).trans hh
  have hv : 25^m ≤ 4^(2*m+1)*E*(10*(m+1)) := by
    apply (hm.trans (Nat.mul_le_mul_left _ hq)).trans
    rw [mul_comm (10*m+1)]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _
      ((lcm_four _).trans (Nat.pow_le_pow_right (by decide) (by omega)))) (by omega)
  have hw := Nat.pow_le_pow_left hv 3
  rw [pow_right_comm 25,mul_pow,mul_pow,← pow_mul 4,show (2*m+1)*3=6*m+3 by omega] at hw
  exact (ten_gap_remainder m (by omega)).not_ge (hw.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)))
#print axioms double_remainder

lemma double_mag_remainder {t q b E : ℕ} (ht : 729 ≤ t) (hl : 9*t ≤ 2*q)
    (hu : 5*q ≤ 24*t) (hb : b=t/192)
    (he : E ≤ 2*mag (2*t*q) b) : E^3 ≤ 2^(q/10) := by
  have hb3 : 3 ≤ b := by omega
  have ht' : t ≤ 256*b := by omega
  have hq' : q ≤ 5*(256*b) := by omega
  have hP : 2*t*q/b ≤ 655360*b := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < b)]
    nlinarith [Nat.mul_le_mul (Nat.mul_le_mul_left 2 ht') hq']
  have hc := bin_upper_nat (n:=2*t*q/b) (b:=1) (a:=2^22) (by omega : 0 < b-1) (by omega)
  rw [one_pow,one_mul] at hc
  have h := Nat.mul_le_mul (by decide : 2 ≤ 2^22) hc
  rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ b)] at h
  apply (Nat.pow_le_pow_left (he.trans h) 3).trans
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)
#print axioms double_mag_remainder

theorem double_window_with_tail {t q E : ℕ} (ht : 729 ≤ t) (hl : 9*t ≤ 2*q)
    (hu : 5*q ≤ 24*t) (hE : 0 < E) (hs : E ≤ 2*mag (2*t*q) (t/192)) :
    V t q ≠ U t q + E ∧ U t q ≠ V t q + E := by
  have h := double_remainder ht hl hu hE (double_mag_remainder ht hl hu rfl hs)
  exact ⟨fun he => h (Or.inl he),fun he => h (Or.inr he)⟩
#print axioms double_window_with_tail
