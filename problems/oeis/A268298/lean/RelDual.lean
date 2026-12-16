import CountMain
open Finset OMA.S_oeis_a268298
namespace A268298

lemma sign_two_units (i j : ℕ) : RelUnit 2 1 ((-1:ℤ)^i) ((-1:ℤ)^j) := by
  have h (n : ℕ) : (-1:ℤ)^n ≡ 1 [ZMOD 2] := by
    simpa using (show (-1:ℤ) ≡ 1 [ZMOD 2] by decide).pow n
  have hh (n : ℕ) : ¬(↑(2:ℕ):ℤ) ∣ (-1:ℤ)^n := by
    change ¬(2:ℤ) ∣ (-1:ℤ)^n
    intro hd
    exact (by decide : ¬(2:ℤ) ∣ 1) ((h n).dvd_iff.mp hd)
  exact ⟨_,_,hh j,hh i,by norm_num;exact (h j).trans (h i).symm,mul_comm _ _⟩

lemma gen_rel_up_step {u p j : ℕ} (hp : p.Prime) (hd : p^j ∣ u) (n : ℕ) :
    RelUnit p (j+1) (F n (u*p+1)) (F (n/p) (u+1)) := by
  have hp0 := hp.pos
  rcases lt_or_ge n (u*p) with hl|hl
  · have h' : n/p<u := (Nat.div_lt_iff_lt_mul hp0).mpr hl
    rw [F,F,Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.choose_eq_zero_of_lt hl,
      Nat.choose_eq_zero_of_lt h',Nat.cast_zero,mul_zero,mul_zero]
    exact .refl hp _
  induction n,hl using Nat.le_induction with
  | base =>
    rw [Nat.mul_div_cancel _ hp0,F,F,Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.choose_self,Nat.choose_self,
      Nat.cast_one,mul_one,mul_one]
    by_cases hp2 : p=2
    · subst p
      by_cases hj : j=0
      · subst j
        exact sign_two_units _ _
      have hev : Even u := even_iff_two_dvd.mpr ((dvd_pow_self _ hj).trans hd)
      rw [(hev.mul_right _).neg_one_pow,hev.neg_one_pow]
      exact .refl hp _
    rw [mul_comm u p,pow_mul,(hp.odd_of_ne_two hp2).neg_one_pow]
    exact .refl hp _
  | succ n hn ih =>
    have h := F_up_step (show u*p ≤ n+1 by omega)
    rw [Nat.succ_div]
    by_cases h1 : p ∣ n+1
    · rw [if_pos h1]
      have he := Nat.div_mul_cancel h1
      rw [Nat.succ_div,if_pos h1] at he
      have h2 := F_up_step (show u ≤ n/p+1 by
        have := (Nat.le_div_iff_mul_le hp0).mpr hn
        omega)
      have h3 : (↑(n+1:ℕ):ℤ) = ↑(n/p+1:ℕ)*p := by exact_mod_cast he.symm
      apply RelUnit.cancel (z:=(↑(n+1:ℕ):ℤ)-↑(u*p:ℕ)) _ (by omega)
      rw [h,h3,Nat.cast_mul u,← sub_mul,← mul_assoc,← mul_assoc,h2]
      exact (ih.scale _).scale _
    rw [if_neg h1,add_zero]
    apply RelUnit.trans _ hp ih
    apply RelUnit.symm
    apply RelUnit.factor (by omega) (by exact_mod_cast h1 : ¬ (p:ℤ) ∣ ↑(n+1:ℕ))
      (d:=(↑(n+1:ℕ):ℤ)-↑(u*p:ℕ))
    · rw [Int.modEq_iff_dvd,sub_right_comm,sub_self,zero_sub,dvd_neg,pow_succ]
      exact_mod_cast mul_dvd_mul hd (dvd_refl p)
    rw [mul_comm,mul_comm _ (F _ _),h]


theorem gen_rel_up_pow {u p j : ℕ} (hp : p.Prime) (hd : p^j ∣ u) (n b : ℕ) :
    RelUnit p (j+1) (F n (u*p^b+1)) (F (n/p^b) (u+1)) := by
  induction b generalizing n with
  | zero => simp;exact .refl hp _
  | succ b ih =>
    rw [pow_succ,← mul_assoc]
    apply (gen_rel_up_step hp (dvd_mul_of_dvd_left hd _) n).trans hp
    simpa only [Nat.div_div_eq_div_mul,mul_comm p (p^b)] using ih (n/p)

lemma gen_rel_rear {u p j : ℕ} (hp : p.Prime) (hu : 0<u) (hd : p^j ∣ u) (e b : ℕ) :
    RelUnit p (j+1) (F e (u*p^b) * ((e:ℤ)+1))
      (F ((e+1)/p^b) (u+1)*(-↑(u*p^b:ℕ))) := by
  have hp0 := hp.pos
  have h := F_mul_upper (d:=e) (by positivity : 0 < u*p^b)
  rw [Nat.cast_add,Nat.cast_one] at h
  rw [h,← neg_mul,mul_comm]
  exact (gen_rel_up_pow hp hd (e+1) b).scale _


