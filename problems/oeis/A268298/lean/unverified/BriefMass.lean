import BriefBins
open Finset OMA.S_oeis_a268298
namespace A268298

lemma brief_mass {p k r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 7 ≤ r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    let Q := p^(r-1)
    let t := 3^(k+1)
    t < p*Q ∧ 2*(p*Q)<3*t ∧
    (t*p).choose (Q-1) ≤ (p*Q).choose (p*Q+1-t) ∧ (p*Q).choose (p*Q+1-t) ≤ (t*p).choose Q := by
  let M := p^r
  let Q := p^(r-1)
  let t := 3^(k+1)
  have hp0 := hp.pos
  have h3p : ¬3 ∣ p := fun h => (by omega : p ≠ 3)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have h3 : ¬3 ∣ M := fun h => h3p (Nat.prime_three.dvd_of_dvd_pow h)
  have hM : 1 < M := one_lt_pow₀ hp.one_lt (by omega : r ≠ 0)
  have hmin : M.minFac=p := by
    have h := Nat.minFac_prime hM.ne'
    exact (Nat.prime_dvd_prime_iff_eq h hp).mp (h.dvd_of_dvd_pow (Nat.minFac_dvd _))
  have hQ : p*Q=M := by dsimp [M,Q];rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ r)]
  have hQ1 : 5 ≤ Q := hp5.trans (Nat.le_self_pow (by omega : r-1 ≠ 0) p)
  have hQ2 : M/M.minFac=Q := by rw [hmin,hQ.symm,Nat.mul_div_cancel_left _ hp0]
  have hem := inner_endpoint (r:=r-2) hp (by omega) (by omega) (k:=k)
    (by rwa [Nat.sub_add_cancel (by omega : 2 ≤ r)])
  rw [Nat.sub_add_cancel (by omega : 2 ≤ r)] at hem
  have ht : t<M := hem.1
  have ho := hp.odd_of_ne_two (by omega)
  have hto : Odd t := (by decide : Odd 3).pow
  have hto' := odd_step hto ho.pow ht
  have hm := Nat.mul_le_mul_right Q hp5
  rw [hQ] at hm
  change 2*M<3*t at hl
  change t<p*Q ∧ 2*(p*Q)<3*t ∧ (t*p).choose (Q-1) ≤ (p*Q).choose (p*Q+1-t) ∧
    (p*Q).choose (p*Q+1-t) ≤ (t*p).choose Q
  rw [hQ]
  refine ⟨ht,hl,?_,?_⟩
  · have hi := hem.2
    rw [stride_inner (by omega),F_odd _ hto] at hi
    have hpos (j : ℕ) (hj : j ∈ range (r-1)) :
        0 ≤ G (t*p^(r-(j+1))) (p^(j+1)) := by
      have h := Nat.pow_le_pow_right hp0 (show j+1 ≤ r-1 from mem_range.mp hj)
      exact (G_odd_pos (hto.mul ho.pow) ho.pow (one_lt_pow₀ hp.one_lt (by omega))
        (lt_of_lt_of_le (show p^(j+1)<t by change p^(j+1) ≤ Q at h;omega)
          (Nat.le_mul_of_pos_right _ (by positivity)))).le
    have hs := single_le_sum (f:=fun j => G (t*p^(r-(j+1))) (p^(j+1))) hpos
      (mem_range.mpr (by omega : r-2<r-1))
    rw [show r-2+1=r-1 by omega,show r-(r-1)=1 by omega,pow_one] at hs
    change G (t*p) Q ≤ ∑ j ∈ range (r-1), G (t*p^(r-(j+1))) (p^(j+1)) at hs
    have hlt : Q+1 < t*p := lt_of_lt_of_le (by omega : Q+1<t) (Nat.le_mul_of_pos_right _ hp0)
    rw [G_F (by omega : 1<Q) hlt,F_odd _ ho.pow,hi] at hs
    rw [← show M-(t-1)=M+1-t by omega,Nat.choose_symm (by omega : t-1 ≤ M)]
    exact Nat.cast_le.mp hs
  have hb : 9*(Q+1)^2 ≤ t*M := by
    rw [show 9*(Q+1)^2=3*(Q+1)*(3*(Q+1)) by ring]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hab := above_bound (b:=Q) h3 (le_trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.le_succ Q) 2)) hb) he
  have hall : (∑ z ∈ M.divisorsAntidiagonal, above t Q z.1 z.2) = G t M := by
    rw [sum_eq_single (M,1)]
    · simp only [above,mul_one,if_neg (by omega : ¬min t M ≤ Q)]
    · rintro ⟨x,y⟩ hxy hne
      have hx := (Nat.mem_divisorsAntidiagonal.mp hxy).1
      simp only at hx ⊢
      have hy : 1 < y := by
        by_contra! h
        interval_cases y
        · rw [mul_zero] at hx;omega
        rw [mul_one] at hx
        exact hne (by rw [hx])
      exact if_pos ((min_le_right _ _).trans ((proper_divisor hx hy).1.trans_eq hQ2))
    · exact fun h => (h (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _,by omega⟩)).elim
  have hg := hab.trans_lt (mass_lt hb (Nat.lt_succ_self Q))
  rw [hall,G_swap,abs_neg,G_F (by omega : 1 < t) (by omega : t+1<M),
    F_odd _ (show Odd t from (by decide : Odd 3).pow),Nat.abs_cast,mag,Nat.add_sub_cancel] at hg
  have hd : t*M/(Q+1) ≤ t*M.minFac := by
    apply Nat.div_le_of_le_mul
    calc
      _ = Q*(t*M.minFac) := by rw [hmin,← mul_assoc Q,mul_comm Q t,mul_assoc,mul_comm Q p,hQ]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hbin := (Nat.cast_lt.mp hg).le.trans (Nat.choose_le_choose Q hd)
  rw [← Nat.choose_symm (by omega : t-1 ≤ M),show M-(t-1)=M+1-t by omega] at hbin
  rwa [hmin] at hbin
