import FortySize
open Finset OMA.S_oeis_a268298
namespace A268298

lemma forty_gap {M k : ℕ} (hM : 2900 ≤ M) (hp : 41 ≤ M.minFac)
    (h3 : ¬3 ∣ M) (hl : 2*M<3*3^(k+1)) (ht : 3^(k+1)<M)
    (he : a (3^k*M)=1) : 81*(M+1-3^(k+1)) < 6*3^(k+1) := by
  by_contra! hn
  let Q := M/M.minFac
  let t := 3^(k+1)
  change 2*M<3*t at hl
  change t<M at ht
  change 6*t ≤ 81*(M+1-t) at hn
  have hq : 0 < Q := Nat.div_pos (Nat.minFac_le (by omega : 0 < M)) (by omega)
  have hQ : Q*M.minFac=M := Nat.div_mul_cancel (Nat.minFac_dvd M)
  have hm := Nat.mul_le_mul_left Q hp
  rw [hQ] at hm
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
      exact if_pos ((min_le_right _ _).trans (proper_divisor hx hy).1)
    · exact fun h => (h (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _,by omega⟩)).elim
  have hg := hab.trans_lt (mass_lt hb (Nat.lt_succ_self Q))
  rw [hall,G_swap,abs_neg,G_F (by omega : 1 < t) (by omega : t+1<M),
    F_odd _ (show Odd t from (by decide : Odd 3).pow),Nat.abs_cast,mag,Nat.add_sub_cancel] at hg
  have hd : t*M/(Q+1) ≤ t*M.minFac := by
    apply Nat.div_le_of_le_mul
    calc
      _ = Q*(t*M.minFac) := by rw [← mul_assoc Q,mul_comm Q t,mul_assoc,hQ]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hbin := (Nat.cast_lt.mp hg).le.trans (Nat.choose_le_choose Q hd)
  rw [← Nat.choose_symm (by omega : t-1 ≤ M),show M-(t-1)=M+1-t by omega] at hbin
  have h1 := forty_lower (e:=M+1-t) hM (by omega) (by omega)
  have h2 := forty_upper hp hq (show t < Q*M.minFac by omega)
  rw [hQ] at h2
  exact (h1.trans_le (Nat.pow_le_pow_left hbin 3)).asymm h2
#print axioms forty_gap
