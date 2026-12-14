import Fourteenth
open Finset OMA.S_oeis_a268298
namespace A268298

lemma geom_three (x : ℤ) (n : ℕ) :
    (∑ i ∈ range (3*n), x^i) = (∑ i ∈ range n, x^i)*(1+x^n+x^(2*n)) := by
  by_cases hx : x=1
  · simp [hx];ring
  apply mul_right_cancel₀ (sub_ne_zero.mpr hx)
  rw [geom_sum_mul,mul_right_comm,geom_sum_mul,mul_comm 3 n,pow_mul,mul_comm 2 n,pow_mul]
  ring

lemma geom_tower {a b n : ℕ} {x : ℤ} (ha : 0 < a)
    (hx : (3:ℤ)^a ∣ x-1) (hn : 3^b ∣ n) :
    (∑ i ∈ range n, x^i) ≡ n [ZMOD (3:ℤ)^(a+b)] := by
  induction b generalizing n with
  | zero =>
    have h : x ≡ 1 [ZMOD (3:ℤ)^a] := (Int.modEq_iff_dvd.mpr hx).symm
    simpa using (Int.ModEq.sum (s:=range n) (fun i _ => h.pow i))
  | succ b ih =>
    obtain ⟨k,hk⟩ := hn
    rw [pow_succ',mul_assoc] at hk
    let m := 3^b*k
    have hm : 3^b ∣ m := dvd_mul_right _ _
    have hi := ih hm
    have hdiv : (3:ℤ)^b ∣ ∑ i ∈ range m, x^i :=
      (hi.of_dvd (pow_dvd_pow _ (by omega : b ≤ a+b))).dvd_iff.mpr (by exact_mod_cast hm)
    have he := mul_dvd_mul hdiv hx
    rw [geom_sum_mul,← pow_add,add_comm b] at he
    have h3 : (3:ℤ) ∣ x^m-1 := (dvd_pow_self _ (by omega : a+b ≠ 0)).trans he
    have h4 : (3:ℤ) ∣ x^m+2 := by omega
    have hh : 1+x^m+x^(2*m) ≡ 3 [ZMOD (3:ℤ)^(a+(b+1))] := by
      apply Int.ModEq.symm
      rw [Int.modEq_iff_dvd,← add_assoc,pow_succ,
        show 1+x^m+x^(2*m)-3=(x^m-1)*(x^m+2) by ring]
      exact mul_dvd_mul he h4
    rw [hk,geom_three]
    apply (hh.mul_left (∑ i ∈ range m, x^i)).trans
    rw [← add_assoc,pow_succ,Nat.cast_mul,Nat.cast_ofNat,mul_comm 3]
    exact hi.mul_right'
