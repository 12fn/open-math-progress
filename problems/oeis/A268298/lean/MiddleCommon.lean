import StrongGap
open Finset OMA.S_oeis_a268298
namespace A268298

lemma small_middle_mag {p q b : ℕ} (hp : 1152 ≤ p) (hq : 5*q ≤ 28*p)
    (hb : b=p/384) : 2*mag (3*(p*q)) b ≤ (2^25)^b := by
  have hb3 : 3 ≤ b := by omega
  have hp' : p ≤ 512*b := by omega
  have hq' : q ≤ 6*(512*b) := by omega
  have hP : 3*(p*q)/b ≤ 4718592*b := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < b)]
    nlinarith [Nat.mul_le_mul hp' hq']
  have hc := bin_upper_nat (n:=3*(p*q)/b) (b:=1) (a:=2^25) (by omega : 0 < b-1) (by omega)
  rw [one_pow,one_mul] at hc
  have h := Nat.mul_le_mul (by decide : 2 ≤ 2^25) hc
  rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ b)] at h
  exact h
#print axioms small_middle_mag

lemma middle_divisor {p q R : ℕ} (hp : 100 ≤ p) (hl : 107*p ≤ 20*q) (hu : 5*q ≤ 28*p)
    (hR : 0 < R) (he : A p q = B' p q+R ∨ B' p q = A p q+R) :
    q.choose (q/17) ≤ 1728^((q+35)/36)*R := by
  have hA : q.choose (q/17) ∣ (q/6).lcmUpto * A p q :=
    common_dvd hp hl hu (3*q) (p-1) (by omega) le_rfl (fun _ h h' => (common_carry hp hl hu h h').1)
  have hB : q.choose (q/17) ∣ (q/6).lcmUpto * B' p q :=
    common_dvd hp hl hu q (3*p-1) (by omega) (by omega) (fun _ h h' => (common_carry hp hl hu h h').2)
  have h : q.choose (q/17) ∣ (q/6).lcmUpto * R := by
    rcases he with he|he
    · rw [he,mul_add] at hA;exact (Nat.dvd_add_iff_right hB).mpr hA
    rw [he,mul_add] at hB;exact (Nat.dvd_add_iff_right hA).mpr hB
  have h4 := (lcm_mono (by omega : q/6 ≤ 6*((q+35)/36))).trans (lcm_six _)
  exact (Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) hR) h).trans (Nat.mul_le_mul_right _ h4)
#print axioms middle_divisor

lemma middle_arith {p q R : ℕ} (hp : 1152 ≤ p) (hq : 3*p < q) (hR : 0 < R)
    (he : A p q = B' p q+R ∨ B' p q = A p q+R)
    (hr : 2*R ≤ A p q) (hr' : R ≤ 2*mag (3*(p*q)) (p/384)) : False := by
  obtain ⟨hl,hu⟩ := ratio_bounds (by omega) hq (by omega) (by omega)
  have hv := middle_divisor (by omega) hl hu hR he
  let h := q/17
  have h1 : q+1 ≤ 17*(h+1) := by omega
  have h2 : 120*(p/384) ≤ h := by omega
  have h3 : R^36 ≤ 256^h := by
    apply le_trans (Nat.pow_le_pow_left (hr'.trans (small_middle_mag hp hu rfl)) 36)
    rw [show 256=2^8 by decide,← pow_mul,← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h4 : 44^h ≤ 1728^((q+35)/36) * R * (17*(h+1)) :=
    (binom_seventeen q).trans ((Nat.mul_le_mul h1 hv).trans_eq (mul_comm _ _))
  have h5 := Nat.pow_le_pow_left h4 36
  rw [← pow_mul 44,mul_comm h,pow_mul 44,mul_pow,mul_pow,← pow_mul 1728] at h5
  exact (strong_exp_gap h (by omega)).not_ge (h5.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) h3)))
#print axioms middle_arith
