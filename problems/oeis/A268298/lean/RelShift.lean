import RelUnits
open Finset OMA.S_oeis_a268298
namespace A268298

lemma F_down_step {u : ℕ} (hu : 0<u) (n : ℕ) :
    F (u-1) (n+1+1)*↑(n+1:ℕ) = F (u-1) (n+1)*(↑(n+1:ℕ)-(u:ℤ)) := by
  rw [F,F,Nat.add_sub_cancel,Nat.add_sub_cancel,pow_succ,mul_assoc,← Nat.cast_mul,
    Nat.choose_succ_right_eq]
  by_cases hn : n ≤ u-1
  · rw [Nat.cast_mul,Nat.cast_sub hn, Nat.cast_sub hu]
    push_cast
    ring
  rw [Nat.choose_eq_zero_of_lt (by omega : u-1<n)]
  simp

lemma F_up_step {u n : ℕ} (hu : u ≤ n+1) :
    F (n+1) (u+1)*(↑(n+1:ℕ)-(u:ℤ)) = F n (u+1)*↑(n+1:ℕ) := by
  rw [F,F,Nat.add_sub_cancel,← Nat.cast_sub hu,mul_assoc,mul_assoc,← Nat.cast_mul,
    ← Nat.cast_mul,Nat.choose_mul_succ_eq]

lemma rel_down_step {u p j : ℕ} (hp : p.Prime) (hu : 0<u) (hd : p^j ∣ u) (n : ℕ) :
    RelUnit p (j+1) (F (u*p-1) (n+1)) (F (u-1) (n/p+1)) := by
  have hp0 := hp.pos
  induction n with
  | zero => simp only [Nat.zero_div,F,Nat.add_sub_cancel,Nat.choose_zero_right];exact .refl hp _
  | succ n ih =>
    have h := F_down_step (Nat.mul_pos hu hp0) n
    rw [Nat.succ_div]
    by_cases h1 : p ∣ n+1
    · rw [if_pos h1]
      have he : n+1=(n/p+1)*p := by
        have he := Nat.div_mul_cancel h1
        rw [Nat.succ_div,if_pos h1] at he
        exact he.symm
      have h2 := F_down_step hu (n/p)
      have h3 : (↑(n+1:ℕ):ℤ) = ↑(n/p+1:ℕ)*p := by exact_mod_cast he
      apply RelUnit.cancel (z:=(↑(n+1:ℕ):ℤ)) _ (by positivity)
      rw [h,h3,Nat.cast_mul u,← sub_mul,← mul_assoc,← mul_assoc,h2]
      exact (ih.scale _).scale _
    rw [if_neg h1,add_zero]
    apply RelUnit.trans _ hp ih
    apply RelUnit.factor (by omega) (by exact_mod_cast h1 : ¬ (p:ℤ) ∣ ↑(n+1:ℕ))
      (d:=(↑(n+1:ℕ):ℤ)-↑(u*p:ℕ))
    · rw [Int.modEq_iff_dvd,sub_right_comm,sub_self,zero_sub,dvd_neg,pow_succ]
      exact_mod_cast mul_dvd_mul hd (dvd_refl p)
    rwa [mul_comm,mul_comm _ (F _ _)]

lemma rel_up_step {u p j : ℕ} (hp : p.Prime) (ho : Odd p) (hd : p^j ∣ u) (n : ℕ) :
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
      mul_comm u p,pow_mul,ho.neg_one_pow]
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
