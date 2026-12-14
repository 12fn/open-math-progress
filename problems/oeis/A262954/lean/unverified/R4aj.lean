import R4ai
open OMA.S_oeis_a262954
namespace A262954
namespace Uniform
open Finset SplitSieve
open scoped Classical
noncomputable section
variable {p q b X Y Z M n i H m j : ℕ} {S T d : Finset ℕ}
variable {A B f g r : ℕ → ℝ} {t u : ℝ}

def val (r : ℕ → ℝ) (S : Finset ℕ) (n p : ℕ) :=
  if p ∈ S then 1-r p else sign4 p ^ n.factorization p

def coeff (r : ℕ → ℝ) (S : Finset ℕ) (n : ℕ) :=
  ∏ p ∈ n.primeFactors, val r S n p

def rest (r : ℕ → ℝ) (S : Finset ℕ) (n p : ℕ) :=
  ∏ q ∈ n.primeFactors.erase p, val r S n q

theorem sign_pow (p k : ℕ) : sign4 (p^k) = sign4 p ^ k := by
  induction k with
  | zero => simp [sign4]
  | succ k ih => rw [pow_succ,sign4_mul,ih,pow_succ]

theorem sign_prod (S : Finset ℕ) (f : ℕ → ℕ) :
    sign4 (∏ p ∈ S, f p) = ∏ p ∈ S, sign4 (f p) := by
  induction S using Finset.induction_on with
  | empty => simp [sign4]
  | insert p s hp ih => rw [prod_insert hp,prod_insert hp,sign4_mul,ih]

theorem coeff_empty (r : ℕ → ℝ) (hn : 0 < n) : coeff r ∅ n = sign4 n := by
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn.ne',sign_prod]
  simp only [coeff,val,notMem_empty,if_false,sign_pow]

theorem coeff_eq (hp : p.Prime) (hn : 0 < n) (r : ℕ → ℝ) (S : Finset ℕ) :
    coeff r S n = (if p ∣ n then val r S n p else 1) * rest r S n p := by
  unfold coeff rest
  by_cases hd : p ∣ n
  · rw [if_pos hd,mul_prod_erase _ _ (Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩)]
  rw [if_neg hd,one_mul,erase_eq_of_notMem (by
    intro h; exact hd (Nat.mem_primeFactors.mp h).2.1)]

theorem rest_insert (r : ℕ → ℝ) (S : Finset ℕ) (n p : ℕ) :
    rest r (insert p S) n p = rest r S n p := by
  refine prod_congr rfl fun q hq => ?_
  simp [val,(mem_erase.mp hq).1]

theorem rest_mul (hp : p.Prime) (hn : 0 < n) (r : ℕ → ℝ) (S : Finset ℕ) :
    rest r S (p*n) p = rest r S n p := by
  rw [rest,rest,Nat.primeFactors_mul hp.ne_zero hn.ne',hp.primeFactors,singleton_union,
    erase_insert_eq_erase]
  refine prod_congr rfl fun q hq => ?_
  obtain ⟨he,ht⟩ := mem_erase.mp hq
  have hc := (Nat.coprime_primes (Nat.mem_primeFactors.mp ht).1 hp).mpr he
  simp [val,Nat.factorization_mul hp.ne_zero hn.ne',Nat.factorization_eq_zero_of_not_dvd
    ((Nat.mem_primeFactors.mp ht).1.coprime_iff_not_dvd.mp hc)]


theorem coeff_old (hp : p.Prime) (hn : 0 < n) (hs : p ∉ S) (r : ℕ → ℝ) :
    coeff r S (p*n) = sign4 p * coeff r S n := by
  rw [coeff_eq hp (Nat.mul_pos hp.pos hn),coeff_eq hp hn,if_pos (dvd_mul_right ..),
    rest_mul hp hn,val,if_neg hs,Nat.factorization_mul hp.ne_zero hn.ne',
    Finsupp.add_apply,hp.factorization_self,pow_add,pow_one]
  by_cases hd : p ∣ n
  · rw [if_pos hd,val,if_neg hs,mul_assoc]
  rw [if_neg hd,Nat.factorization_eq_zero_of_not_dvd hd,pow_zero,mul_assoc]

theorem coeff_new (hp : p.Prime) (hn : 0 < n) (r : ℕ → ℝ) (S : Finset ℕ) :
    coeff r (insert p S) (p*n) = (1-r p)*rest r S n p := by
  rw [coeff_eq hp (Nat.mul_pos hp.pos hn),if_pos (dvd_mul_right ..),
    rest_mul hp hn,rest_insert,val,if_pos (mem_insert_self ..)]

theorem coeff_new_again (hp : p.Prime) (hn : 0 < n) (hd : p ∣ n) (r : ℕ → ℝ) (S : Finset ℕ) :
    coeff r (insert p S) (p*n) = coeff r (insert p S) n := by
  rw [coeff_new hp hn,coeff_eq hp hn,rest_insert,if_pos hd,val,if_pos (mem_insert_self ..)]

theorem same_off (hp : p.Prime) (hn : 0 < n) (hd : ¬p ∣ n) (r : ℕ → ℝ) (S : Finset ℕ) :
    coeff r (insert p S) n = coeff r S n := by
  rw [coeff_eq hp hn,coeff_eq hp hn,rest_insert,if_neg hd,if_neg hd]

def diff (r : ℕ → ℝ) (S : Finset ℕ) (p n : ℕ) :=
  coeff r (insert p S) n - coeff r S n

theorem diff_off (hp : p.Prime) (hn : 0 < n) (hd : ¬p ∣ n) (r : ℕ → ℝ) (S : Finset ℕ) :
    diff r S p n = 0 := sub_eq_zero.mpr (same_off hp hn hd r S)

theorem sign_red (hr : p%4=3) : sign4 p = -1 := by simp [sign4,hr]

theorem bad_step (hp : p.Prime) (hn : 0 < n) (hs : p ∉ S) (hr : p%4=3)
    (hv : r p = 2) :
    diff r S p (p*n) = diff r S p n - 2*(if p ∣ n then coeff r S (n/p) else 0) := by
  by_cases hd : p ∣ n
  · obtain ⟨a,rfl⟩ := hd
    have ha : 0 < a := Nat.pos_of_mul_pos_left hn
    rw [if_pos (dvd_mul_right ..),Nat.mul_div_cancel_left _ hp.pos,diff,diff,
      coeff_new_again hp hn (dvd_mul_right ..),coeff_old hp hn hs,
      coeff_old hp ha hs,sign_red hr]
    ring
  rw [if_neg hd,diff_off hp hn hd,diff,coeff_old hp hn hs,sign_red hr,
    coeff_new hp hn,hv,coeff_eq hp hn,if_neg hd]
  ring


theorem zero_step (hp : p.Prime) (hn : 0 < n) (hs : p ∉ S) (hv : r p = 0) :
    diff r S p (p*n) = diff r S p n + (1-sign4 p)*coeff r S n := by
  have he : coeff r (insert p S) (p*n) = coeff r (insert p S) n := by
    by_cases hd : p ∣ n
    · exact coeff_new_again hp hn hd r S
    rw [same_off hp hn hd,coeff_new hp hn,hv,coeff_eq hp hn,if_neg hd,sub_zero]
  rw [diff,diff,he,coeff_old hp hn hs]
  ring

theorem one_step (hp : p.Prime) (hn : 0 < n) (hs : p ∉ S) (hr : p%4=3)
    (hv : r p = 1) : diff r S p (p*n) = coeff r S n := by
  rw [diff,coeff_new hp hn,hv,coeff_old hp hn hs,sign_red hr]
  ring

end
end Uniform


end A262954
