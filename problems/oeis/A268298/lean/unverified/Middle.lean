import InteriorEven
open Finset OMA.S_oeis_a268298
namespace A268298

lemma middle_odd_gap {k M D R : ℕ} (hk : 1 ≤ k) (ho : Odd M) (h3 : ¬3 ∣ M)
    (hM : D*R=M) (hd : 3 ≤ D) (hr : D ≤ R) (hr' : R < 3^(k+1)*D)
    (he : a (3^k*M)=1) : ∃ y : ℕ, y ∣ M ∧ y<D ∧ D ≤ 3^(k+1)*y := by
  have ht : 9 ≤ 3^(k+1) := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ k+1)
  have ht3 : 3 ∣ 3^(k+1) := dvd_pow_self _ (by omega)
  have h9 := Nat.mul_le_mul ht hr
  obtain ⟨x,y,hx,hy,hxy,hn,hb⟩ := opposition h3 he (by omega : 1 < D) (by omega : 0 < R)
    hM (min_eq_right (by omega)) (show 3^(k+1)*M = D*(3^(k+1)*R) by rw [← hM];ring) hd (by omega)
  have hh := cross_sign ho ((show Odd 3 by decide).pow) ht3 h3 hx (by omega : 1 < D) hxy hM hn
  rw [cutoff,if_pos h9] at hb
  refine ⟨y,⟨x,by rw [← hxy,mul_comm]⟩,?_,by omega⟩
  by_contra! h
  have := Nat.mul_le_mul_left (3^(k+1)) h
  have h1 : R < x := by omega
  exact (Nat.mul_lt_mul_of_lt_of_le h1 h hy).ne ((mul_comm R D).trans (hM.trans hxy.symm))
#print axioms middle_odd_gap

lemma large_odd_coprime {p L : ℕ} (hp : p.Prime) (hL : 1 < L)
    (ho : Odd L) (h3 : ¬3 ∣ L) (hl : L < p) (r : ℕ) :
    Odd (L*p^r) ∧ ¬3 ∣ L*p^r := by
  have hL5 : 5 ≤ L := by obtain ⟨v,hv⟩ := ho;omega
  have hcp : ¬3 ∣ p := fun hd =>
    (hp.eq_one_or_self_of_dvd 3 hd).elim (by decide) (by omega)
  exact ⟨ho.mul (hp.odd_of_ne_two (by omega)).pow,
    fun hd => (Nat.prime_three.dvd_or_dvd hd).elim h3
      (fun h' => hcp (Nat.prime_three.dvd_of_dvd_pow h'))⟩

lemma middle_odd_factor {p L k s : ℕ} (hp : p.Prime) (hL : 1 < L)
    (ho : Odd L) (h3 : ¬3 ∣ L) (hl : L < p) (hu : p < 3^(k+1)*L)
    (he : a (3^k*(L*p^(2*s+1)))=1) : L.minFac ≤ 3^(k+1) := by
  by_cases hk : k=0
  · subst k
    rw [pow_zero,one_mul] at he
    exact (odd_factor_close hp hL ho h3 hl hu _ he).elim
  obtain ⟨ho',hc⟩ := large_odd_coprime hp hL ho h3 hl (2*s+1)
  have hp0 := hp.pos
  have hL5 : 5 ≤ L := by obtain ⟨v,hv⟩ := ho;omega
  have hd : 3 ≤ L*p^s := le_trans (by omega : 3 ≤ L) (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨y,hy,hy',hh⟩ := middle_odd_gap (by omega) ho' hc
    (show L*p^s*p^(s+1)=L*p^(2*s+1) by rw [mul_assoc,← pow_add,show s+(s+1)=2*s+1 by omega])
    hd (by rw [pow_succ'];exact Nat.mul_le_mul_right _ hl.le)
    (by rw [pow_succ' p,← mul_assoc];exact Nat.mul_lt_mul_of_pos_right hu (by positivity)) he
  have hb := before_general hp hL hl hy hy'
  have hv := Nat.mul_le_mul_left L.minFac hb
  rw [← mul_assoc,Nat.mul_div_cancel' (Nat.minFac_dvd L)] at hv
  exact (Nat.mul_le_mul_right_iff (Nat.pos_of_dvd_of_pos hy (by positivity))).mp (hv.trans hh)
#print axioms middle_odd_factor
