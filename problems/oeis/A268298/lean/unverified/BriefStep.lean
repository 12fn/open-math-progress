import BriefTop
open Finset OMA.S_oeis_a268298
namespace A268298

lemma brief_gcd {a h : ℕ} (hh : 0 < h) (hl : h < 3^a) :
    ∃ d : ℕ, 0 < d ∧ d ∣ 3^a+h ∧ (d*3^(a+1))/(d*3^(a+1)).gcd h=3^(a+1) := by
  let d := Nat.gcd (3^a) h
  have hd := Nat.gcd_dvd_left (3^a) h
  have hh' := Nat.gcd_dvd_right (3^a) h
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_right _ hh
  have hc : ¬ 3 ∣ h/d := by
    have hl' : d < 3^a := lt_of_le_of_lt (Nat.le_of_dvd hh hh') hl
    obtain ⟨m,hm⟩ := hd
    have hm' : 1 < m := by
      by_contra! h'
      have := Nat.mul_le_mul_left d h'
      rw [mul_one] at this
      exact hl'.not_ge (hm.trans_le this)
    have hm3 : 3 ∣ m := by
      have hmp := Nat.minFac_prime hm'.ne'
      have h1 : m ∣ 3^a := ⟨d,by rw [mul_comm];exact hm⟩
      rw [← (Nat.prime_dvd_prime_iff_eq hmp Nat.prime_three).mp
        (hmp.dvd_of_dvd_pow ((Nat.minFac_dvd m).trans h1))]
      exact Nat.minFac_dvd _
    intro hh3
    have h1 : d*3 ∣ 3^a := hm.symm ▸ mul_dvd_mul_left d hm3
    have h2 : d*3 ∣ h := (Nat.mul_div_cancel' hh') ▸ mul_dvd_mul_left d hh3
    have h3 := Nat.le_of_dvd hd0 (show d*3 ∣ d from Nat.dvd_gcd h1 h2)
    omega
  refine ⟨d,hd0,dvd_add hd hh',?_⟩
  have hg : Nat.gcd (d*3^(a+1)) h = d := by
    have h1 := Nat.gcd_mul_left d (3^(a+1)) (h/d)
    rw [Nat.mul_div_cancel' (show d ∣ h from hh'),
      ((Nat.prime_three.coprime_iff_not_dvd.mpr hc).pow_left _).gcd_eq_one,mul_one] at h1
    exact h1
  rw [hg,Nat.mul_div_cancel_left _ hd0]

lemma brief_step {t b a e : ℕ} (ht : t=3^(b+a)) (he : e<t) :
    (t+e).choose e ≡ (3^a+e/3^b).choose (e/3^b) [MOD 3^(a+1)] := by
  induction e with
  | zero => simp [Nat.ModEq]
  | succ i ih =>
    have hh := ih (by omega)
    by_cases hd : 3^b ∣ i+1
    · have hp := pow_pos (by decide : 0 < 3) b
      have heq := Nat.mul_div_cancel' hd
      rw [Nat.succ_div_of_dvd hd] at heq ⊢
      have hlt : (i+1)/3^b < 3^a := (Nat.div_lt_iff_lt_mul hp).mpr (by
        rw [ht,pow_add,mul_comm] at he;exact he)
      rw [Nat.succ_div_of_dvd hd] at hlt
      have hstep : (3^a+(i/3^b+1))*(t+i).choose i=(t+(i+1)).choose (i+1)*(i/3^b+1) := by
        apply Nat.mul_left_cancel hp
        have h := Nat.add_one_mul_choose_eq (t+i) i
        have h1 : 3^b*(3^a+(i/3^b+1))=t+i+1 := by
          rw [mul_add,heq,ht,pow_add 3 b];ring
        rw [← mul_assoc,h1,h,← add_assoc,mul_left_comm (3^b),heq]
      obtain ⟨d,hd0,hd1,hd2⟩ := brief_gcd (Nat.succ_pos _) hlt
      have h0 := (hh.mul_left' (3^a+(i/3^b+1))).of_dvd (mul_dvd_mul_right hd1 _)
      rw [hstep,← add_assoc (3^a),Nat.add_one_mul_choose_eq,mul_comm _ (i/3^b+1),
        mul_comm _ (i/3^b+1)] at h0
      have h := Nat.ModEq.cancel_left_div_gcd (by positivity) h0
      rw [hd2] at h
      rw [← add_assoc (3^a)]
      exact h
    rw [Nat.succ_div_of_not_dvd hd,← add_assoc,Nat.choose_succ_succ]
    have h := prime_split_aux Nat.prime_three b a (i+1) ((t+i).choose (i+1)) hd (by
      rw [mul_comm,Nat.choose_succ_right_eq,Nat.add_sub_cancel,← ht]
      exact dvd_mul_left _ _)
    exact (hh.add (Nat.modEq_zero_iff_dvd.mpr h)).trans (by rw [add_zero])
